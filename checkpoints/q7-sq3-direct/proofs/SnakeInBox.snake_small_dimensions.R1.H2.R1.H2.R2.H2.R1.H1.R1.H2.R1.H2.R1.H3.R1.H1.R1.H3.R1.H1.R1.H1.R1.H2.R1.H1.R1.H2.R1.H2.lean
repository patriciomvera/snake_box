import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 469803011))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (leaf 2348965891)))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9866109059) (leaf 13087432835))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 20342374440963)) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 40133852209157))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 110511187370119)) (.fork (leaf 110512261111943) (leaf 92919001391241))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109704489460334379140) (leaf 118482109776551452418818180))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221748859011) (leaf 1155085)))) (.fork (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 95118293082253) (leaf 119691183188128672001376388))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 25840603750407) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 113810124955783))) (.fork (.fork (leaf 113811198828687) (leaf 120295719893927177397289094)) (.fork (leaf 79724190736521) (leaf 114910844559503))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357)))))) (.fork (.fork (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 99516339658901)) (.fork (leaf 117110136316053) (leaf 117110136348821)))) (.fork (.fork (.fork (leaf 122109330011298504329281668) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (leaf 47832447000599))))) (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 118208171548823)) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (.fork (leaf 118209782161559) (leaf 118208171532423)) (.fork (leaf 118209782210711) (leaf 118209782145159)))) (.fork (.fork (.fork (leaf 122712686017380005652349062) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (leaf 101715094446217)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 3959660571) (leaf 6107144219))) (.fork (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))) (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (leaf 121506572230805)))))) (.fork (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342732825) (leaf 123708011454623))) (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (leaf 1351717))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (leaf 55528894308389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528357404677))) (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 99517413531813) (leaf 126945623549545180858433668)))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))))) (.fork (.fork (.fork (leaf 56627600613383) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462))) (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127004935774343) (leaf 127550160291368085293949090)))) (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 1384489)) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))))) (.fork (.fork (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 59926403964965) (leaf 59926672416805)))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596))) (.fork (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)) (.fork (leaf 103915460010125) (leaf 130303739076749))))) (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 1433647) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (leaf 91277957943850287122169870)))) (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 105015105872015) (leaf 131404458745999))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (leaf 35737416622125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737416622121) (.fork (leaf 35737416605737) (leaf 106114751783057))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 132504104607913)))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593222676) (leaf 99517816152213))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (leaf 132386453901671256282251414)))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 132386453901670706190794902) (leaf 1515577))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 35737953542169) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 132990990575935767857922200)))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 35738221977645) (leaf 35738221912093))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (.fork (leaf 106115557073053) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (leaf 106115691372719))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (leaf 140200686117023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))) (.fork (.fork (leaf 4362592313) (leaf 4362575929)) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362477601) (leaf 12953575613))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (leaf 17248559293))))) (.fork (.fork (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (leaf 56630687899719)))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)) (.fork (leaf 118210990497927) (leaf 127008023109831))) (.fork (.fork (leaf 118211393151111) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (leaf 1646665))))) (.fork (.fork (.fork (.fork (leaf 57729259987013) (leaf 40136939708425)) (.fork (leaf 57729259986953) (leaf 57729796874309))) (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576)))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (.fork (leaf 51132458688525) (leaf 59928820162629))) (.fork (.fork (leaf 44535388872717) (leaf 59928551661581)) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))) (.fork (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (.fork (leaf 100949364644899552838074382) (leaf 131405532684431)) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803861134) (leaf 44535523156041))) (.fork (.fork (leaf 123709085573265) (leaf 123709085524113)) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730)))))) (.fork (.fork (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 1744981) (leaf 64327672045589))) (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)) (.fork (leaf 102762974708232082422267924) (leaf 141453323896930263275028676)))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (.fork (leaf 122610110881991) (leaf 135804653084887)) (.fork (leaf 122610110881943) (leaf 119311441649815))))) (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)) (.fork (leaf 1777753) (leaf 48933972287513)))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (leaf 123709622509721))) (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 123709622395033) (leaf 67626206978075))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (leaf 51132995575837)))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 123710025162959) (leaf 140202833862871))))) (.fork (.fork (.fork (.fork (leaf 123710025162911) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 140202699579551))) (.fork (.fork (leaf 123709890961617) (leaf 141302345441489)) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (leaf 226))) (.fork (.fork (leaf 6913040483) (leaf 6913024035)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))))) (.fork (.fork (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 16309346531))) (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 59930162520101) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 125909316706469))) (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (leaf 65427854876711))) (.fork (.fork (leaf 56631493189671) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 1908841)) (.fork (leaf 57731273269289) (leaf 57731139051561)))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (leaf 132506789404873)) (.fork (leaf 132506789404841) (leaf 128108608430249))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 132506789159081) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (leaf 59930162339885))) (.fork (.fork (leaf 68726792233005) (leaf 139104396091621)) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 61029808201775))) (.fork (.fork (leaf 69826438094895) (leaf 140203907735783)) (.fork (leaf 132507192058063) (leaf 132507192058031)))) (.fork (.fork (.fork (leaf 140203907735759) (leaf 140203907735727)) (.fork (leaf 132507191861423) (leaf 149311710749391465442230446))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192074449) (leaf 141303419347177))))) (.fork (.fork (.fork (.fork (leaf 132507057856721) (leaf 149916247450678124873580720)) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (.fork (leaf 149916247450677025093320880) (leaf 138005152948451)) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (leaf 139104664330421))) (.fork (.fork (leaf 151125025727869210456785108) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (leaf 69826975162423))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113039213253971786519593046) (.fork (leaf 140204310192311) (leaf 135805189939383))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 122)) (.fork (leaf 250) (leaf 8389615723)))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16980599027) (leaf 16980599019)) (.fork (leaf 16980598971) (leaf 17114816755))))) (.fork (.fork (.fork (leaf 17114816731) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084829) (leaf 139105067245805)))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578824415))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (leaf 141304358904001)))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (leaf 141303419248833))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (leaf 4334095))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227349)) (.fork (leaf 4243733) (leaf 4260119))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4325657) (leaf 4210971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4309289) (leaf 4358441))))) (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4309293) (leaf 4358445)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4325683) (leaf 4227381))) (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4211015) (leaf 4260167)))))) (.fork (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (leaf 4227405)))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (leaf 4260175))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (leaf 4227413))))) (.fork (.fork (.fork (.fork (leaf 4243797) (leaf 4227421)) (.fork (leaf 4243805) (leaf 4325725))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499)))) (.fork (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4227433) (leaf 4227445))) (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4292987) (leaf 4211071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (leaf 4563499))) (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (leaf 4456847))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (.fork (leaf 4538769) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (leaf 4473241)))))) (.fork (.fork (.fork (.fork (leaf 4522393) (.fork (leaf 4407707) (leaf 4440475))) (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4522399) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (.fork (leaf 4456879) (leaf 4407731)) (.fork (leaf 4440501) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4473273)) (.fork (leaf 4440509) (leaf 4407743))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (.fork (leaf 4440517) (leaf 4407751)) (.fork (leaf 4456903) (leaf 4473287))) (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825))))) (.fork (.fork (.fork (leaf 4407755) (.fork (leaf 4440523) (leaf 4489675))) (.fork (.fork (leaf 4506059) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4506063)))) (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (leaf 4424149))) (.fork (.fork (leaf 4440533) (leaf 4407767)) (.fork (leaf 4456919) (leaf 4473303)))))) (.fork (.fork (.fork (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4424161))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4555235))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (.fork (leaf 4489709) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4424177))) (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (.fork (leaf 4424181) (leaf 4473333)) (.fork (leaf 4407799) (leaf 4407803))) (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))) (.fork (.fork (leaf 4456959) (leaf 11543085067)) (.fork (leaf 11677319179) (leaf 1531915)))) (.fork (.fork (.fork (leaf 13422362635) (leaf 13825064971)) (.fork (leaf 14227767307) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 16643981323)) (.fork (leaf 16644137080) (leaf 9866182672))))) (.fork (.fork (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 100065222246416)))) (.fork (.fork (.fork (leaf 12550537232) (leaf 13087408144)) (.fork (leaf 113259361976336) (leaf 14698020880))) (.fork (.fork (leaf 123154966773776) (leaf 15771762704)) (.fork (leaf 131951059927056) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 136349106503696) (.fork (leaf 10201751576) (leaf 1335443))) (.fork (.fork (leaf 11275493416) (leaf 12080799796)) (.fork (leaf 12215017526) (leaf 1532051)))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13825064979)) (.fork (leaf 14228283476) (leaf 1794195))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925267) (leaf 16107331696))))) (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10939990040) (leaf 92369177608216))) (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 13087473688)))) (.fork (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (leaf 10201292824))) (.fork (.fork (leaf 14698086424) (leaf 10201423896)) (.fork (leaf 131951596797976) (leaf 136349643374616)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (.fork (leaf 11543085091) (leaf 11677319203))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1532067) (leaf 13825064995)))) (.fork (.fork (.fork (leaf 745507) (leaf 1335387)) (.fork (leaf 1794211) (leaf 15033720928))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 12550733864) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 131952670539816) (leaf 136350717116456)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (leaf 109962706092076))) (.fork (.fork (leaf 113261241024556) (leaf 116559775957036)) (.fork (leaf 11543470124) (leaf 11543601196)))))) (.fork (.fork (.fork (.fork (leaf 15771992108) (.fork (leaf 136350985551916) (leaf 11677425710))) (.fork (.fork (leaf 12550783022) (leaf 13087653934)) (.fork (leaf 113261375242286) (leaf 116559910174766)))) (.fork (.fork (.fork (leaf 11677687854) (leaf 11677818926)) (.fork (leaf 131953073193006) (leaf 16308879406))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12550832180) (leaf 123157382692916))))) (.fork (.fork (.fork (.fork (leaf 15772057652) (leaf 136351522422836)) (.fork (leaf 12550848566) (leaf 13087719478))) (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 14698332214) (leaf 131953610063926)))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (leaf 13825957966))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531995) (.fork (leaf 15033917536) (leaf 876603))) (.fork (.fork (leaf 1532011) (leaf 16107659376)) (.fork (leaf 942139) (leaf 1532019)))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 14228676692) (leaf 745539))))) (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (.fork (leaf 16107724912) (leaf 16643981379)) (.fork (leaf 16644595832) (leaf 13422518344)))) (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (.fork (leaf 136352864600136) (leaf 116562057658446)) (.fork (leaf 13825171534) (leaf 13825302606)))))) (.fork (.fork (.fork (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 16309141582))) (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (leaf 15772319828)))) (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15034179680) (leaf 876635))) (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (leaf 942171))))) (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15772418144) (leaf 131956428636256))) (.fork (.fork (leaf 16309289056) (leaf 136354475212896)) (.fork (leaf 16108052592) (leaf 16643981419)))) (.fork (.fork (.fork (leaf 16644923512) (leaf 16309420144)) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (.fork (leaf 16644989048) (leaf 113)) (.fork (leaf 97) (leaf 17)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1d8a87fd062ba1fe90a10059e03fc0a8614f203b1654280ec543c681f593efc1f580e9c2a0d0762a315d0ff829fc1a8f07fe03ff8154c1026a94d039da1cf50d8606c7036a01bbc0d8c072a0a3e81db00f16293f0eb929a842b781f240faa077003c681d3453c627de03ca00f000790079203c701d9053caa9ea428d95ed94f3816ec4fb63852112485bb4ecf077f4daba93c826c81e3053a8877114eb0a7610a4c042b06d50859c225a29f20eec077c3e8507f103e5292883f88a72d0ece03e003e3836a80eeca962428da9b583f801dc43de429ba447aa80f40e5086c3036a01fdc0ff629af428d814900a4405ab14381f4294dba146c52c81dfe3922224953611c91149a089240fee29af02d5a9a78302823d50c1a14e10889045802ee2449a47ea1f720804848842eda73055272296110b3872444318061a0319aa59952fc1f2005a68115108aa9f2854082a011486204ae0128012640b9a05cf02d6816b00b5c06c305a7290810dfe0731029b813ec083827cd4150217d00bbe7f6e1d8e8427036121b110d8c86ca529e81b0c0d8a06c7036581c080720072e036980e000e140732039e81cac49f60b7d0768848d8ffac94194ece3b1e096a059e03fba95f836a2897c531c1ff40ffc293d42a9815501026873b439ea1b0c0d8e06d4037781b180e54294d14a4a1f4d0cd61f520ffa07fe03fca19ac3fa41ff80ffe0d47433581d300ed8078b03ae2a4fc4f2c1e4e1d8e106612e90d4753ee213640a0ea4de0dc89be112f707f103fe01f29498c37390e048b58449507f803eb01d380ee2078d14940a4790ffe2813076107fe03ff816d80b6e07f541d821fa54ee0279b047aa84b83a70a3500ff807f802edaa4450c1a060a0762a1f580f1a07e953c385e683ff01ffc520c8524029101dc40fac07f543c681fec50fe0ec20fac07710762aa3680c68878d147f2107d1264a3e50d8606ef117ba9e1c3f4c911c0ff607e443d1289150b360ed44108019b10cdc86704339219d10cda066f0338819cc0cea067c034200d400d4e06af034381a740d5606bc034101a680d5c06b73daf07ff039aa1b1c0de21c7e0e4883b083ff816884fe003b043b8812210ffc07fc03fc01f580fea878d03fd81f910b36289943028538411ea97710a2081ca10e52872a4395a1b0c0d8a06c7036581b500da606e403650115108aa8498518481135086e043a01040751d0f448ed44336219b90ce086724336819bc0ce2067301a801a1c0d3a06bc034101a680d5c7b1e5066242903d12a0c11da882100336219b90ce086724336819bc0ce20673033e01a1006a006a7035781a1c0d3a06ab035e01a080d3406ae3daf05ab141701fc450e086d4436ba1b0c0d920728039d81c9811ea224303fb8a1083f4c1fdc0910a84d43028538411ea9771022a211550e508729439521cad087a0437036181b140d8e06cb039181b4c0dc806ca118481261089a84990251010e8041005d74ea3a17341da8a77f0f73284303f4a16e04ece254447638950808a884554fb59e0b82d101574090e87e443d8a1ee50b3604631419890a450608ed44f9da19c1284e846b2357041f0763a94f43b7a856643350488432321738502685c5024a80ca0225a919c0391a1c990d8606c9036101b6c0e3a073a036b81cd81d8e0633422a216540c4c04470322011e02dac80f445a022dc44bb2806436181b084fca05d742012122108a8845542512772839189fd82ebc1009091086d4037781c0808a884554271212b80838049847d8a094010401556091086d409c9a226908a884ad107b06b4435b21add0cda0671033a819f00d0406740f7283b512c0c1c950e4c86c7036481bc40dae25d20f2ea79613e5877f93cb079793ea21b750dbe86c3036381cec0e4a65c2091089e1424321c99093c06c9036b845582cb013ec31641ff00e9c07fd03ff89edd0aa60813433581ced0e7e876f03e281fb80ebc86c303658573c137806e504d98db182a121ff40ffe27ab13d221d9c0f8a875842dd8392c1d88851d0f5d07ff03b581d6d225a85bb0b68a146c719c315d0ffa05bb13cfa95fc3b7c9d9c11240d4747258e54836a21b5d0d8606c90393250f82a121ff808f2051f13c7a1fd5096a315e0e9c074d0762a1fc40fac07ca03c681dc53c0c1ca10e5486c3036381c8c0e7a890e18ae8ff04ee7048742a1219b90ce0866f033881a1c0d041ee50246a14e408d612a628fa9dc6129412624ea69d920e50872a436181b1c0e4605d842eca173c0ba02242091086c252db06c686a3a14200fb887fc13ae83b30480c9d5a0d8486ca436181b2c0e66072b0452275593aa020e12c4c16e88acc15bc084a274f42840d4783c60351d0faa07fb03fb81dc04e8a860503fc01ff12c241f240fe0272342db01ff0091085db4323289904e5e8616030c822910e668734436181b140dc406f7024c289810a683dfe0400848742a1217694ceaa2c642018157c0b3613eb42bca3bc50a0410090bb686465345a9a7c4e0885d002ec21c8d0e488726436181b140d9206c2038c01c740e50073b03a101b5c08188445023a81151083405b442d8a18d805a0a5af4b13259c03fe015094b12a6ef115e2861d27d6859b025884ab11de203504351a19b40ce6067f033f03d0c08fc823032d7040242442176d0c8c85b703f221fa50b362544512a01c8d0e488725439321b0c0d8a06c7036481b080dc406f9037d81c600e3a0728039d81c200e8406fd039681b5c0e6c040c424c235f4093205ca135ea173c0ca89998135780c210f7285fe0180011dc3382854c014824088201212214d6a1ecf422aa26f4083a049e151b04024244210680832041812248a8d83ff019540a6a1998067000c210f4485f40cfa23cd50870061a0346a318d0cde06b20b9104024244222910e668736439ba1b0c0d9206cb036101b880e4c06d80206217650bb088a0420c0114d0944315a4c32851303fc010094cb42589533aa16dc4ce887e952a221c8d0e4886c3036281b080e30071d039401cec0e8425af081925fa458d048842db81fa5497a8723439221b0c0d8a06e2037381261093225920100210250cd886704336819c40cf2067c034601a081e6a247752ce87a28201212210bb68646431a818d80c6e05e2130ea16dc0fd0a628131a017650bb085ca02e7012610dc486e3436181b140da80733036e01c280e3c2639531da106c083a770e16fa04783b870402422a227490832041a3b87048842bf81c8d0e4886c3036281b880e10071c024c217280560169e0910848e02e8017610e4686c3038e816c9174884ab025514d992fd04ca00fc6a5970f5705db4323297dc4bf407f81163218d80c6e064c03dc21f8d0b9c05d84391a1c910e4c86c3036281b240d8406e2038e81cbc0dae073602d9216c108ec2595516581654af6408010b3621291e2b05b712e101ff0040084024244296250fd287b952a221c8d0e488726436181b140d9206c2037101ba00e12071d039401cc40dee073612e78126133e6840c4cb5a08200812866c433681a301db807a2421d03c781dcc18ca091085db42470174008ec053c0686a112008920f0e42ff048d81330179a091088a443f3a1ccd0e6c86c3036481b880e4c05d942ec2172862b41b0c0d8e0723037201cf40bb0997018ad040242442176d0c8c848e02e80111408ea1ecf4a6ca10680a960f1407d8219510bfc05c9098305e692c884648201217380bb0a5954fec97778225017380bb087234aaf977781040c31824421170463684a5024c217280a68043a094907d503c601d340ff60c57425a81d380ee295f608fc845f4921054252b70e0382a127c144ada85b612b9a147c0fe0077003fb81f2529dc1dfd1c960ec442a1214743d8c1474762495840ee025660af681dd40efa077b4a770542428e81dfd0f62962f1c9702004243a15090bb4851f12a4a10944914254b422b0115c0eda0769423e2166c0cf8867e4336819cc0d6806a311110eea83fb81f252a2c1ef00ed007d703eca53b83f8253b82ec2174125ec1c8d0e4c86c3036481cd9223c1b09458894164a148733439b21cdd0d8606c9036581b080dc40726036c0944108f2248a1287a16d84a2e841f0766094954a1aa4a60fb90487424421f71494c16085111212610d6c9f0e424c819c40d04048d42351dbc921487c140804840c410401f71084a76f22c5e05d842e8226882442126108745b4a0c6886334af6893f83bfc589527fc1b190d9486c7036581cf40e5690f24610191a4900841f0f82a4f68244219190afe048e1219a43a925ca16d80fb8848842db8934d091c24ec516a817442ec415fc0ba005d84391a1c910e4c86c3036281b240e120718038e81ca00e62073b122381b440dae0ed1091b0571908048488420c012a9225410090910a49203f4a77dc44a824bd4391a1c910d8606c5037101c200e5e04984ae9817281862841806be8114d093c16aa091085d95121a1728784c1f71494c248a0243a92482c10a222435a21ad90d6e866d0338819d40cf80682033a09220091a96f63b7f04a51132288890d6886b5435b21add45e01f0e4336819bc0ce20675033e019ec0d04067407a1811c1041090d63e5c2445490902004243a7b94091a847e4b7b19f5916808b71171c08010932196c1240a4348201212214890126204101026485224370f82891ed084a1f7248ba85b608ac891cc3ee4121d3dca048d4235847a82db812210fd29ecf4b12a1c8d0e4c86c3036481c240e30071d039881cec0dae0ed1022aa48d83c168445025702e9122541f712c10a222435a21ad90d6e866d0338819d40cf80682033a07b941e86047e5226065ad122c0801404a8c1616fa3ec2093c114e08747f6a0e50073b487906e2437221b950d8606c7036581ccc0e54073f031a28c10319c15fc0da006d42b8d22d0116e08398fec040287840488825708c902ebc176d0c8c95d3432b817c00e60863c436387398f970115508a89f32021d018d10c66a4204222a3a68201212210afe040c436121b110d8c86ca516e01b0c0d8a06c7036581b400da806d3039e81cac08aa8454518203b440878848e089b05274285851a832321ff80ca4065303b701fc9114884b50399a1cd90e6e86c3036481b2c0dc40726036c196982012176d0c8c87fe03ff813640c1c23d342f2818580c2e076e017801fc90eba88a4425a810b40e668735439ba7f350d8606c70365814300d8406e2037881b6020b80270422a210711d3c12210ffc07ff11d808ea10ece078603e1209200eb084b50216810090afe05ba11ca010310ad4057b4386a1c390e1e86c5036381b2c0da206d6039a81bcc08aa8454431a210f1083804ef04e107fe03ff81e280fd4875b425a810b4460444b6471a3b1645c418ce0910857f024c21b890dc886e5436181b1c0d9606d0036a01ccc0e54073f022aa18d10c66a304087906c2436521b0c0d96070c039981cad185c10090bb687ff11bda12e40974076303a9a12d4085a02704377a1bc50d8606c7037101b580e4a65a60804848843ff88d190814048f024981d3d096a042d1181016e846d6a243439da8c4039ec176d0c8c857f02dd02d8c449c05d942ec2173c11508659032d818d10e668734439aa1cdd0d8606c5036381b2c0da406d1037b81c200de2070e036c015f108aa845442b1210f1089a85f30138213e4278c1221466c84b3025a01548093086e2437221b0c0d8e06ef039981b180e540634517922f78323215fc4646a2f2436121b190d8606c701c801c8c0e6606e4039e818d1464405ba0cb8017650cb2173246048c5e091085bc0b05a19190b7805d946d585d881002121d08bc0230102f05ba02eca17610b9e05d01134222410d8606c7038601ccc0e54063447670633840c040282eca17610cb27c56046010260bb68b720c8d07234392a1c990d8606c7036481ca00e1c0736031a26564319c176d09c484e34cbe817c82f34100908541032040086b4435b21add3e1c866d0338819d408dc067c0341019d0449010260ee28b8618601cce0804840c4223811510b9c8b0e0d8486c6436521b0c0d8e06cb03999eec8391a1c990d8606c9039b209e836a21b610d8606cb039ba09e8244212610804843a041a045383ff88af01d841b0c399c1009083414fc4a77854180d860733166505ab111f21f910b9c227002ec2175d0b7005c603f4a1574453a07974292014880f6287b9423188a8d0cda06ac10822167c08da1f140b4b067c035787bad0b4a8682491b859f826c882754510221f1082219b40d18035002bba158c41d086c3039988161409c14ff43d62144c25ba996b4231942782a1289f10d860733102c281380f5895e3026600a002478225c0aef054242bf80e200e2a20e842bf089840ac607ac42bba1330050048f20e468726436181b240e50073b039b0838c599412210dc4073b0cb80498824421294091c5cfe08944ed6369a0f420d8606c21d8f0ec71073020042a121058082e047d42a507b95173c136e0e36871c436181b140e760724448705ce09e785d883fd81f29122c3b1c5a6c80f51234121d32d8659a3de27da60b56074e447d064642dc017650bb085c91acd05db432321ffc0fe0212210c3a181443ce1dbc41d8288500fd2a21f111101e5d39221cc14f90218cd0c3c061f0763a1b190d9486c7036581cf40e562dc20bb48606030385de810021ad10d6c86b74336819c40cea067c0341019d03dca67da0400848842ed219190b7021d603cba18180c0e05de435a21ad50d6c86b74f87219b40cde0671033a819f00cf60682033a03d0c3dca0409423821ee508fc82300252867cc0f628498429881b890dca86c3036581c080e46073f02aaa17650a7a2e16040082080201817690ffe03b043f22166c0acc219a42dc086ad0abc21d502ef218180f2ea167431902004243a12210d6a86b64f87280940cde06710234811a808da041203d8a1aac0d04048d43dca126443648723439321c9d0d8606c9036581b880dd007360383012610c66853c1018211204cdc17650bb085c902e6821dd0b2686c33fab048742bb20d410d46866d0339819fc0cfc1ee5023f25bd83dc4048d424d880790c0c06071e89048743f4a22ec0aec83504351a19b40ce6067f033f07b9408fc96f6022f848d82dc017652c4a85d842e521688243a12210ffe214910b2a0ec10f2e87e450b38166c1de2117241a821a8d0cda0673033f819f83dca047e4b7b012350932045f0b9f81fa5093085b804e2217650bb08e131d8f07234e47872581002121d091087ff01d821e5d0fc8859b0778845c9081283504351a19b40ce6067f033f07b9408fc847d4cb601188091a87e94252811ac0b701be50f73048742a1217690fc8859b0778849ad27d6a12907df80d410d4686a44244812c40cda0673033a86df00cfe068a0355019f80d1e04da47a1811f525ba04d34254012980aca58260b360ef102cd849ad27d686a347bc96f682c5817384156860510732136440d0020042a121ffc0760a0e310670175d117607e942e308275409c07ac4140084144206866d033f88411080618cf054305779058a09c905e020082eda19190afe068c01a8015dd0ac620e8436181b380720072c1077a19640c5a05ec02e6222692bb48447085f05da4cfa018c90610862a02f384f2c3d6415fc0dc4608e0ffe03b0501f879782442176d0c8c8723439221c990d8606c5036481b080dc40728039d882a10e8406d702f6018c90c5006544ccc20b382eda19190b7005d84391a1c912eee86c3036281ca00e7620a843a1017b00c648628032a26660ae8419b00cfe06ac0204a7b940b3e0462023f27c1c2d2c1261094a5c26040086b44f87219b4082c03500aef07ff1053280fc1d84176d32fe179a40d006344319a81600c3406281048082743cbc1ca1035c6d343d141ad10d6a86b74336819bc0cea068c01a801a7c0ce80ed902b493c581002121d0bb4879743030181c0f4485de435a21ad90d6e866d0338819d40cf806a7034101a980ce81ee502be811f940e8206a0204a5bd8091a84393e89048742e3012700bae848d4391a12940d8608b8039d8b3282af810e02c4c15fc0e668736436181b240d8406e201c401c540e76072602bf01ffc0760840249e0884582eda19190c688633430f818780c500626032a24eec2f34176d0afe062a0225018c927c605ec030f817610bae8f2f42dc01b0c072015da0b991c91101da5384235423d639828633432327da50b9c13cf031403b1d0bae86c6432c8f078244212380ba0053c0ae2a1b0c0e120718038e81cc416fa48ca0d6886b64336819c40cf806820f729edb83ff07f343fa89fd203cba109c1d8e9cc14e4881b090d8886c64365218680c6686c3036281b1c0d9606d4038100e400e46072e036980e000e140732037201cf40e560b32076882df4246c07f54244219190afe1ff54247145e82442176d0c8c844d024c2114d0932043a012807d05094415d302aaa17340cc605d9429b818b1054085ab02d7016d80b7005f402ef865f40a266d2e08a684180206210bd2b641b0a0e667cf20fe01fd043cba14903d8c1e5d3e401fc70f4505db4323218580f2a87b042921cc183a681fdc0ee007974fd8a108c1da8866c4338219b40ce20688034a01a483e6807b14292073051394061a022aa10dc8a1415090ffc1f80428d815100a3809c405a68730513941c910fb481ee50fea861a022aa11510c66930c0974018883e2c08604201212210bb6864642dc07ca1091c02500251044501f62855542eba13890836041d0332017340b5a06ef432a21b0c0c3a0657039402cacd18c1ff80fea87b1429202710169a1cc144e5072440c340455422a218cd086e1f690fb5216d80b6e086043f4a795d088a30c63ed076f623547b7a0400848841040100c3eb81f284247009403e82855542cb013ec7d8c7d310cda067f01a407b943ea2867d433781a240d2a1f342285047d423681ee50b7012e810c10542434401a503e6804ed427f81eb10890782e0b1285730b111ef20eff040242442128808188c2e0baf06220c670542476a219b127f8866d0258819f023dc17690bd213120e66889302442484c458c176d0c8c86d4436c21b0c0d967c8e09108498453402c08095a7b8e0e50073b039b8b748e60a272813880b4d022aa1151091084f0021d041c42aac4580768c198c45441abd0d60866d0337819fc0cfa7c220d6886b64336819c40cf806820f72847d833ea19bc358416e83df0040248ac830343df487234392a1b0c0d8e06c2178905d8444105d9876621b091ac086c302e801c8c2ec410ac5a043b1d0d8c86ca436381b2c0e7a552e090e9ee5023f211f508bc046b091b04874b30854289d685558100219b00cfe1edb08131c910319a18a05954121d2dec047e422f048d8ef783b150f2e9e5406a3a1ffc0e9c1ec707610454436a21b5d0d8606c9039d81c98102658960cd6059e03fe01dc4090e848842a1217690c8a9e6e0f4b07a783d189e6d428601f280fc8878d03f881f580a12177104e20272809308455422a21264087a048d4258879bd08d6053902ae81455095285144587819780bf60c82090e864542df80b800b84078903e804b303ef4176d0c8c85e402f2818580ca40653017805dc4392473060fac048842a121f280fc8878d03f881ee5138809ca05a685dc409308455422a20940087a0555429b814ec0f5884ff0f3a2795c45dc17690aea856502ef2186c85bc795c3f4c14900ff007b143eb01fc00bb487ca03f221e340fe217710f2d2157408c605754587815940b3e05de431c85a683f4a77dc08aa85b80f05a456447ac15090ffa07ff0302815d00ae4074e03e501dc4076087f003f221ff00f1a07f103eb01fe90ff0147d02cf078b50a44052403dca1ec50a5c1e354258811ac08f684633c5d048742a1212350964045e024ea171c3c3c1fa6392209ca0e60a18cd08a8861a0311010f40b14859342e3017340bae872344e407258244215300b7011590b12a1c8d0e4c86c3036481cec0dae0736022aa11510c669e0b476881238095c510e091085b80b12a1c8d0e488726436181b140d9206e2038401c700e5e0736024c218d10b94049e0ae9835f42d5412210da886d7436181b240dc407260ef60498821b810e40fe077aa0b9405b80bb3048742a121235094a04b103cba12210ffa07fe03ff81d380f94077101d821ff00fea878d03f881f580ff487f802cf011550da88a634361815380a440524037101ee50f6284984235811ed08b804630485a17283f4c176d0c8c86370e3d07e883b801fdc0ff602004243a12210bb487fd03ff01ffc0e9c07a243e501dc4076087c903f801f910ff807f543c681fc40fac07fa43fc051f40a10059b02cf075310c0a1d7f03cba18180c0e1b5502ef21ad10d6c86b74336819c40cea0676033e01a080ce80f430204a1ee50abe196c0db38103d08c402300246a6db50fd2996b0252818680c6885b8373702004243a15090bb484d90ea3a10e4087004094336219b90ce086724336819bc0ce20673033c819f00d3606af035581a080d3406ae0246a12c42bcc047e423ea167c08d604a80253014280f7285220e48818cd0c44059342c9215c00aca05820dd583d3d0bd005a4023226294286c08011de21d464204a10e009b275162c101e5e0f4485da4322a1ff40ffc07ff0e3ca18480c34061c030d873ed097604e7027301d380ff607ca03b880ec10f9207f003f221ff00fea878d03f881f580ff487f80a3e8166c0b3c1bab42b287470398286050306853842ee2467a0400854242ed219150ffe0522029201ee50f6284c20204a19b10cdc86704778a19b40cde067102fb817d40cf80350033c01a640d5606be02bb219290580053a0c3e00b2109ec110e0f921cf842cd87e48100272b40812866c4337219c10ce8866d0337819c40cea069b01a801aec0d3a0682035f01adc18ae9cca429101490090e854242ed219150ff607f003f221ee50f6285de432523bc50aca053a031f814b80bee0576428b2157408d6063a0246a117828741ff40ffc074e03b881fd50f1a07d603fd219ace5b418d10e668735439ba1b0c0d8e06cb036101bc40db00ec712e907fd03fd81f910ff807fa43fc03bc50b3c1c9119d307fd03ff01ffc0abe1b6f03a701fec0f94077101d821fc00ff807f543c681fc40fac07fa43fc051f40b3c1c890e48818d10c0a14e1030685dc4222446a20e668735436181b1c0d840728037883b1c4cbc121d0a44052403dca1ec527ac823002358103d091a8b350ced040242eda12e40974137e0b7016ce378c07c90100217690c8a9bdf0e2da18500c2a064803efa166c38bc8694434aa1a590d2e866d0337819cc0cea066c033f819f40d6606a90cb2840982a1213b10a8c13aa0400848742a1217690c8a87fd03ff01ffc0e9c07fb03e501dc4076087f003f221ff00fea878d03f881f580ff487f80a3e8166c0b3c1c210204a19b10ce08ef14336819c40cf2067c034a00d400d040692035f01235228484b102a30150c0a6018a5423ea13a90c9485a202ae8129808d604e44312015d909e805f6340b048742a121ff80abe1c044336819d80d2806a703588103d0b1484620118017180b9087e943d8a19540a60052402dc045090bb286934b11a19cc094a0683091b04874244215090cfe03480246a129409621bf14337819f408fa847e4235811880460147f03dca6f983f4c15090ffc0677034a81aa00d64040f48a12162908c405300b9105b80cf9812610dc889c4436381b18763c08010a8485da4322a14bc379c04ed4276213fc0c2a04e441a421a490cda0671033e019c0de3c08010d2886954336819bc0cd8067d0cb604098243a15093750848a0245812c8040085da43fd81fdc0fc8859b0dd5a17700aca1bb04336819b00812855f0cb623df02bb419f00d10196c023f21178262408010bb49b67373d020042ed26e640ff607c903f801fdc0fc89b6702cd810251de285e91e9f19f3047d073383f22166c0aca07c901002121d0a8485da43f806df00aec857842af817d40812866c4337219c10cda066f0338819f00d5606820246a12c408fa84a80253059381002121d0a8483504351a19b40ce6066c033f819f80812848d42068ecd822e84f44cb6415090ffc06b447b1219b40a6041d20400848742a121769081a04c302ef21ad10d6c866d0338819f00d04196c023f212c4246c15090a3e1e5e040085da4da6a10e00c0e040943fd81fdc456415090a0465620400840242a1213640c1406334311068c50d8606d4037301bac0dde04e2426fa107c097604c94d8081f7136121b254202008203510840c42a4815141f7284370d8981e890fc884ed42cd815980d2888850b2702004243a6c24363e1afd4219108481002121d0a8487ff0219810f435f2854902a280ec13626843708a7048743d121eb10ee007c903f801f9109da844207bd06948100217690aac055702ac01f350b3608860aed07ff03a926bd5084e3ec63424843707dc83b1c62bc10f435ea07700d7a1aeb8d6b87828243a1ffc35961a9c43cc81e780eaa879d4d7187988243a1ffc0eea077a43bca1dd10750877b02ae8166c088404534246a10dc0cfe866d01a801a9c0aec858d0b0f020042a1217690ffe04b7025c01d490f068453427f810dc214013da0ffe1a9c42cd81eb135888437022983b081002121d0a848645427f811083552866f033d819f40d16069902380134809ec847d423e214a80a8e04ed434a219b40cd8067f0204a123508c41f96040084874322a19b80680069503540102509d4855f0295016290b7e1236040087ff03eea1d690aba0453421b86a410cde066e033b867dc204c121d0a8487ff033c019f4088884b10253047d810021009090e85424202810180410040c47dca10dc34c08412020a0698934da07be03ef01e990ef2843e027f812350cfe866d033e01a50210a11f6090e859b0110010fc0f4e87a303d4012350aba067f4441857683cc208803ce41dfd0f4484874322a68e034a0866f01a001aa00d6a083c442ba166c0abc058a42df8f278351069240f4e87a642ae8166c0acc15da0a8484ff0100215090cfa06990355813e1082a0417023ea151c09da86944336819fc228020f20a8496f64258811a80cf884a9433686868201212210d8406cc037c81bec0a30850b42062082018ae8ec704e50263d083c84554378210f4086e049e036281be80a2484bb084a868403426074803bc268143cdc42100f449a050eff020042ed215580aae055803e5a1f350b28859b0355222242c3c1dc00400854243d621fa50fb888bb027f842bd0cde066e033b810251da80462081f047e423104098af485db82442176d0afe19c102ec2176532e085cf02e7022410b9405cb025181ced0e78873e436381b0c0d8a06c9036301c2c0e32071f039501bd80e04072e039981cc80dea02d002aaa14ec09ca19ca0af5a18b10bbe05fd0188063482eda30d40bcc86430ce1816cd0ada2df608048477081906464391a1c910e4a87264393a1b0c0d8a06c7036481b2c0d8406f9037d81c600e3a0728039d81b440dce06ec037d01cbc0e8406f1039b01c183340853402aaa14f40ca885cb19c1199e423b8c3182eda66440bcc99980b118142cccb4172c0a6a57720c8c86544af6219900c84145e0bb6857f02ef8190c32fa0518428ca142d0a96162342e5865e911ea098f426fa3b1c0a1e043b094905ce03130f2f82eda0c000c0818ce0a641623420121031098e056d02d9a0b4108ce063b0a25064642ec217650b9e22322bdc150a0f6282900f730454422aa16e843045798246c0801090e854243ff012350962047e4207011880b0e8586430e05c882dd0ece82b7863150b16077003ea80801090e85da43fd864bd096c04b803c201e20080c05dd026e21a310d1a868e4347a19b40cde0673033a819fc0d3c0695033f01a903264048d4af3015a40af0857742c181610275415090872052f09d1048742ed2191531de191f0c8e210e0097a04dc4346a19bc0d2a04ea4274218480a52604e0c8a864903f5981381002121d0c8a98f9429481f0c0914048c0b35858f93206057742af015740b0605840c7c2607c0cda04db4336019fc0d680409413408578c800136d1e9263aa0d18868d4336819bc27948695030d888883fb9813833c819f00d28035002bc215dd0b08055d0c5284eb8243a17690c8a852a030a981381002121d0a8485da4322a17f0082e16480204a177910a2066c4337219c10c2406150336819bc0ce2067c034a01a7c0d0405694af3012350872597a0400848742a121058082e04db4347219cc0cfc16f6318907fb3185048d4259047d810021769307218980c5021a310d1a868e4347a19b40cde0673033a819b00cf40695033f01a903142859b0af9215e516f204b6025c01574314a04e942c284e882a12151c0a5c052f302907873093020042ed2136d09b88edc07a4812dc097a61da0400848742a1217690aac055702ac01ee80f9e07cd42bba166c06a086a24351a19b40cde0673033f81aa80d50067e0c3e01235087204b202c32127023f4121d0a8484b1023ea12980950163e0400854242ed219153092859b0b01247640c240613030a018540c9006470c28a105c0812866c4338219b40ce20679033e01a5006a006b10341015e50aba1856421c8598042dc15090ffc18484275a14bc2e4408010af083504336819b00d540409420982c883ef96088100217690c8a85fc020b810252c90066c42ef219b40c24061403efa1a9c0b3616220400848742ed2101c08100456022b81db40ed2847c42cd819f10cfc866d033981ad00d1c06a3026da3d240af085fc0bbd0388038a81cec0afc21160a84868d4347219bc0ce6067a034a819f809d6854702970119023f408012c64166b0bdf05e7d0806055f0212010e0097a0577426e21a310d1a868e4336819bc0ce6067f034c01a780d4a06bd035f819dc0d5006b2035c819f8081e845c0bf9058bcbedc11740fe0048742a1217690c8a857d0be5012350ad284b102fe017e00bf4047d4253012a0094e04f805d5215200a60065f0c95160842e7017610e468725436181b1c0d8406df03c681f582d0e16d443bfa1ffc08e616790907048742ed219150ffc05670b2e817790c3605eb42c4a12700cac172204008542435a21ad50d6c96484336819bc0ce202080211019f00d180694034e81a4809b68ede020b8105409c8057742bc215740b0605840275a151c08fa176f0b7a960883f805e142c7c178f420f85e590f1a162f03eb178483ff81dc80eee03a843b101de52c5e5e1a0bb4857942bc215780bbc93ca42fe019b40d18136e2eee211a2c625dc22d0e177b4423a1c8d0e4c86c3036481b080dae59b60ffa07ff03ad23b103f141c8d0e4c86c3036481b080dae20e62be012222eda58220efe85bd0fd302004b66a1a310d1c866d0339819b00cfe069c033f01025041017574b17a121d0a8496f60246a12c808fc845f02dc07e981002121d0a8485da4b7aa11e42c0616f60246a12640964047d423f211a4082c045c022f811780aee855c02af017790be817062e7d15c328b5040242eda17380bb08723439221c950e4c8727436181b140d8e06c9036581b080dc4071d039401cec0e3806cf036b81cd80e0c170e0b8885c850ab2055b0b6304884b8e05c240930843028b5040242442176d0ffa045b03b701dbd0ed485a942f3217b459941eb91b9c82900f65048843232170c0b8a05a80fcd0488424c2570c41cc1ffc0ec6078603c501d4d0b9c05d84391a1c910e4c86c3036281b240dc406d1036b96ec8764854282e7017610e4686c3036101c540e3a16e703c696d48244215fc08780498422484538201215090bb687ff02ac815680ab6075943bba16610b6085b14b3c211280c7c0469026701e950a70145a08049687081915e708a707fd03ff81fb91d881d6e0400848742a1217690c8a8edc07a48136d1e6a05de4266817f004d005fb02fc815dd0812855c02ae8160c0b08066c4337219c10cda066f0338819e40cf8069401b001a080d2406be0272013ad0a8e054802a1814bc0a60048d423201929094a047e032fa17342c5e05d84391a1c990d8606c9036101c740dae1685020121ffc2d12168e4205968683ff859f90fa2075b472d077c83b181e28b3f41ffc2c561d3e0ffa07ff03c301eec0f8a8758476207768b3921e340efe87ff0b3c022481d8410090bb6855902ad81ecd08e816c60ffe078d0b36a1d6511be1dde0ffe08390761020042ed20d410d48866d033a819b00d68068f07a315f78258965f82320ecd8259048d829784eb82ed21090087004bd02bba13710ace068c4346a17790cda066f030d81a940cee06a8035c817ad0afa040f42d18589810021ad10d6e866d033a81a300ce80f460204a12f426e408010bb4842502bca15e10abc13ca433681a3009b685fc020b91af8b01210942c5c85bb0eff07d603c6858a062bc1ff40ede8ec40ec507fd03fd23b103bfc17610b9e5842091086464391a1c910e4c8727436181b140d9206cb037101cec0e5e07360383012610ca895ec429908f08323217610bb285c90b02088282eca172824c417e42c9c1e890a8485020b0107e48770065489930f358100217690b360ef10af920d410d48866d033a81ad00d1e0f49026da13710bbc84bd114b0200476b0b7a825281238a2d412c84c6416ec762422900bb6857f1161063242fe86348765040282a1212c408d811f60cf8867e4336819cc0cd806b4034712dd830e84c1831a415fc0da8072e03998114d0c64843a062105db4323215fc47742d18a7e41ff40ffe0813433581cf50ebc877e436381b18449410f0229c19190afe4ee608f214d40ace0564d0550054c03f221ff40ffe05d10adb21fd92af21d762b68844918af15b10ad314d9836186ce8201215fc0832041a025821ba50dd486c5036481c480e2e2c6e0804857f020621b110d8c86c5036381ba40e2c071329b707fd03ff8204d0cd607f603af21f890ba2044929df0d4742e8015090ffe157e42a6824c90a10050402838147c0eb48756499401d5d2b04156a29b50402420c010c127ce1b3a0ffe15430abc21d7507e084492a4904024ab9210600c8c857f09dd0c2f83f2215090ffe154e0ab181d510a3e1568436181b38218c1ffc29b413e903aba4c9c3ab453652abc05d74391a1b0ca7e415fc29be064642bf81b400da8070203998114d0aaa843c42780196c29de06324314065489e7817612a94175e0e562cca0c8c857f0a7e21b0c0e04039008bb85558244215090ffe04ad029f014fc0a7815240a9281d690eae8756428e04ca00ea893cf02eba53f10d8606ce0399810090c8c94ef021721951083406590a83023d431a4544ca91c53e81f8419192a2207b543d324ca00f1e8ec74a7081b090d8c86c3036381c8c0e66073d05e285d782a1214703dcc191929de06544a7e21b0c0e46073302eba19640c6894e129ff057f0394a1ca90d8a06c7038b01c4c58dc1eb10f7293280f2f040242bf94f282eda19190c2e06180452216690e6686c30e2b06c201c401c54a72410090afe073c439ea1cf90d8a06c7036481c580d8c07140206215f8083416621d8e882211eb06c3037400e200e2a1331096106e81efd040242ec234350e468419163b048742a121ff40b16059b077884fac1264117241a821a890d46866d0337819cc0cfe0348034281a240d2a067e0246a4ba80964148c428d815140a3c147d03fd2315d04008488432321fe00f7287b143cba14f0084e0ec7436121b190d94938b036181b1c0d9606d4038101c8c0e66073d03958114d0aaa88f50257014cc0a62063442eba19511ee687a2430d017180bce043908a121275081a1312040087ff023ea11f908d2045e022e810250410147d0a40051ec1d841e5d0a4405240f5b07fd033587fa83cba3b1d0d8486c4436321b210d9486c3036281b1c0d9206cb038101ccc0e14071e039901cf40e34072b06a3a229016fa08f50319a18d11da2123605570fb08557017610bae865922cf064643fe81ffc0afe144f43fb219340eba866b02cf014208c7c4f350a3602a802a981530288c87fd062ba16783fd4174027d407f0287f141f42dc0b828357a45d835845048284293ed062ba1f910b36079743fe814900ff487b14a0e0507d088a0c3102ec2175d0b7005c603f4a22ec08c61427076a0f268336219c90cda0673035781ab878fc4fc509b24fba270685b805d20d0d8224011510da886d8436181b2c0e50073b039b823d49f644fc027e2848743f221e5d0b3605640292014880f6287b9423784ff01da8057841a821a8d0cda0673033f819f825d41236090e85424336219c10cda0671033e01a08091a84b2022f047b85a5077f826c84fb427d01dfe27d61f921da218ce0b364bfe27ae315e0afe4f9a0a4a30e60d862d1a0710071502bf13b682bf81c8d0e4a8726436181b1c0d920388038a81cb40e6c057e134304492673055f021c008c00984047c4207a2dfc33ec1c8d27801c9a261e13b418af0ed90bbd020042ed219b00d680baf0813020047a3010250abe15de0ad810320d8606c9039401cec0e6c2d2e16ea1cf60d86070201c801c8c8d9c11300c54166a263e13664335816780a1005d009bd07e489d404e710d86072309c985d782bf814cc272086c303940265d0de086f1436281b1c0e4407251487072804cba23d40de086f1436281b1c0dfc0735161b064643810381044d41c080e46055542eba14cc44d410090afe040c436121b0c0da007020956843c8323211510dae8af943648192c0e4c124a432c85d7820121221089211aa022a24ce50da886d84531812ac0d8606cb036101b300dd006ed039881cec0e6e0a9e166507fd03f681f890b38044902e884d710aa80813443c845482eda15fc26960932022a24ce50da8853e029f81b0c071007150398815f80b3485984301862b83fe815fc265e133942828140c0f54933f436181b400da8043c08a507fd0374012c1260604760994877e82bf8115116d486d445d221b0c0710071502bf016bc2cc41ff40a9a053e029e04c4d0f5487b7421283cd90d18868e4336819cc0cd8067f033f0f4383fe81fe90a84859e028404b340efe851f03f22112408a88a630f2f07fd03f121df90b3825ba0b16059b09800d47839da1cf50d8606c7037781b184c7c176d0bda05ec0cb912b642388113c258419ac96740801090e854242128147c1de2126b41a821a890d4686a44336819bc0ce60675033f81a240d50067e034784b98246c15090a383cf60e4689930e4b04b2023ea11f908ba045e024e012680812841525ad020042a1217691dbc0ed9014004abc204c15090bb484db426d21408098a855e02f5058a83f812ba853e0b12895604aa90cd8866e4778a19b40cde0425035381aac079089ca022a21155087a043702c7a15c42c341ffc24a6126a095883b082e8016ec08e2048544ca05d882cf01420953c137104c0177a0a6215560abe04230af30200476a02dd8204c12210c8c857f0947a271013940b4d022a21155095a04ae02aaa495d0d86072804cba1bc10de286c5036381c880e4a05d748bb886081002121d0a848b1203cba1dfd084a0ef10935a0d410d4486a34352219b40cde0673033a819fc0d1206a8033f01a3c091a84b2023ea11f908ba045e024e012680812858a420a8157809b4922b098b0b771f05054243ff80ec10b3c0508093082c480f2e851f0eff0402424422728169a0454422aa12b4088a0555458e81b4013168fc203069186824421ffc0c34123e42a6812b40a7c053f01d82176d0b3c0454436a21b610d8606cb039881cdc0c68863242fe862c83ff848b41d841a91150c8675021201a3c26dc19c4356c176d0c8c83300301062c82eda48b80c5886021f6111b00c8d059e0284120c8100215090bb487974589014080efe851f021283bc4243211d90204a177916ee826803522485026dc0801080604bd07c122cd026e419d4347c10090e668737436181b2c0d8406d81297064648fc2112008a886d4436ba1b610d8606c9036581cec0e0a0726039b815550c648629032a2196c0ba0175e0910864642bf846f9239c11ea436181b500e0403900391811510aaa84ae236506c2039882df80c8c8454436ba1b610d9206cb039301cdc0c64862c43318192c0bb085b815f30200435a21add0cda067501a8019d008128b7702b3045043b9c176d0c8c85fd02ff018c90e668736443881b0c0d92073b03a181c140e4c11ae44e005558323215fc0c688734439b221c40d8a06c9039101c140e4c055542eba45dc2ec40cc07d843efc2ef419190ca888770ccd05c7166f0728440d09a4833584679233288a44399a1cdd0d8606cb036101b6041cc23d522a446420ffc07ea42cf116682012176d0c8c87fe030b01fc90b3c066b08b824580893422910e688736443881b140d9207220393045a02ec4176d227e856f08bca41890e5086c3037781cb009bc83000762a1678307c4189226a100a0cb6459e0cda066f033601a881da80b761f0508a44836a1ccd0e6a86c3036381b080de23df60bae85b80b9907fd03f72417d0cd6072845b7112d820121ca10e5686c3036581b500d9420660e50872a436181b1c0e46073d0409886882eda45210d8606c2039401799060004de441ca24cc378c176d0da806ef026f20c001348179a1ea4150a1da815e20b36164e08049118488d844a4226a05db43fe8179911ea060b0fb707284395a1b0c0d9606d4037781b281efa11520910864642e1817102ebc1ff40fec860e0fb50402439421ca50d8606c5036a01bbc0da60454426f21070226c1ff40b3c059d0fb707fd03ff01fcd0c1c1f6208048f7808a9040242442176d0c8c857f025d8137420e08616030d0351d0c60060e047aa298c0c5e07284394a1cad08aa8454436181b140d9604370277810f40da006dd037581c080e46072e01c001b28081884c9421e2373806208208022381114088c053207c9812480944064b032a8155505408537028984254215207dc43ff0426421a885b602ec87f582a1219150ffc109f03faa1dc00ff607c903f801f910f58877f43d1222e110d0859b027f817340b7008bb0856042dd0cda068a034c01af409a4064a431204f881a801a9c0aea8f8242c3a19b90b18066f034581a6409a413e20aca062305cf857582a1217690c8a8613030a81e7d0f5284ff027ba23a827541ff80fa487cd445c2166c0b9a42320ffc074b4842216e0434408010a8485da425b812e00f068782427f82cb0275408010bb4855602ab815600aea88840b1f054709db02004243a15090868043503a521d250e8a874642ae8166c09fe0587427521aa50cea1a5e0d4e06b102e4058a825684988822a1b0c0e50418a0bb68646447aa16780c2e063245dc845483fe81ff80fe408f50fe707fd03fd21fe047ac1ff40fd808f50fdd040242442176d0c8c87fd030b819480ca607f642cf018c90e688737436281b2c0dd806d8022aa11510992840c421d0111424c41ff40ffc06d0036a01bbc0e040723039981ce00740103643fb21fc90cd6059e1149048843ff03f01092804950247040b820281fd6091085db4323215fc098c043c07b8a08a10d8886c64365212b4095c06c5036381b2c0e88073d03958204c0bcc855542fe817f80a6606660ca90ff6480823f081fe01156080485db4800a1cf50d8e06c60395017990bfe100402aaa17544a5c1221095604ad1fdf048843232204c0aaa853f02568195108a885d4032e216e031ec12211fb80fe802aaa12b408a8859e1a8f0402439e21cf50d8a06c7036681b18557c10091026873c439ea1b140d8e06cd036301ca808188445078589738201212210bb6864642a78152c1f8402284222812b80bac865b020621b110d8c86ca436281b1c0d960744039e81cac0ca885e642fe817f8333415fc09dc10f21f5a351e0d6886b74336819d406a006741f0506c4436321b140d8e06fc0448014610a1e12921eee100a0b6885b542dc02d08244219190ffc060a047aa1ca50e54872b436281b1c0d960732037201cf40d94081306e703e58093085c302e201fa90b3c175e0ffc0f9107c1845582012119447641009091082500206215551f0a86464332018b808a888390223062c83ff018c90b3c1fd604008409476a0ee1821d04f2823b04b0841884de833f219cc351c19b45b2419cc33f410700818844d436221b14369c176d0afe3db20804857f021e01031088a08a20d8486ca436181b2c0e5c0733039580c400bcc86250c63020042a121ad10d6c86b74336819c40cea069401a801a480ce8057642b301025087004ed4276213fc272417690ffa05de430421ad10cda1aea0a848502025f04dc81002109045942cec2ed4121d0a848425079e8123508d63b22040085424259011f508fc846d022e84098782854282a12140809b884db425f012f45d74176d0afe0388038a81ca00afc059742b585e683e4848d82bca0d410d44866d033781ab00d60059f0b4b066c4338219d10cda0671033a81ae00d7c06b71e070ef1081304884323214fc0cca0498468305d88258216d1088a2a3e08048475081909d70e7f09d2093106c7039e865481400132c26dc1ca00e7605da42eda19150c8c861a030f0187c0bcc865442fa019740bbc864a425f815780c7017ae0bb4866c433a219b40cea0350035b815e50af0855e02b285de82eda17f40c5a05e642f78ed582af8579839fa1b2c372c1509050029f60a848502025e04dc82a120a00099a136e0b362dde0a6813ce0400821002118409832322e740c52195211c6176e096211fa08048428081904180819046a0258847d82012109c20641ff83fac10090910864642bf839401d068458022c81168092c049703b701028091e049303b32380d0a46050c0242236a50dba86de436fa13640d8606c5036381b480de806fb039d81b440dd806f7036b01c100e4a073502ec217651d1e854b0332814ec1d14065442728114d0cb2043c4278a30d4264419190a2e855543310196c32a419190cca053b032a211350cb205960c6504024244219191c960e5a0737a14ac0a5807b24291815550e048704436181b1c0d8406df04490121508e4103209108e544215822490d8486c6436181b1c0e4607330372017610bb288a407260122109308e194257815380a4634ea0910864642e181ed90bb285231c670b4006b2838650a9830b20a260de807018392c6f3412386a6c12210c8c857f0292838cc0bb085d942e2038bd0490064e06e721c090e068704436181b140d8e06c2039101b7c112405cc42330486820121c8d0e4a8d850e4d04884323238651aa2053202ec21765094405cb070d222490d8486c6436181b1c0e040733039e81555114806650ca9093513c30d7a02ec217651c260892058d0db18244219190d8486c6436181b1c0e040733037201cf41148049842e9012bc0ca8865b0aab040242442191908b00459022d01258092e076e03b2a1494090886dd436f21b7d0d8606c5036381cec0df4072502ec217651acc8646432d81960144414300ee204884323237290856042c044921b090d8c86c3036381c080e460733037201cf40bb085d94452017101ba0848e01240d4d86da836b9091086464295814b02aac1f2809108dc642490d658201212210c8c8db5058d036c50b8605d94391a1c950e4c86c3036381b240d8406df036b8d7e82a6015380a4c07f11a75048845a002c4824c412210c8c88941aed05c910e5042b16af040242442116008b2049603b701028091e049303b2214980856092a024321b750dbc86df41b821b0c0d8a06c7036481b480e50073b037f01b580e0806f2047a82c341664045442aaa138909f411360d8606c7036481b080dbe06d70449026d4242c176d0afe08e505610723436181b081124301a0910864642bf8107c084c0892436121b190d8606c701c801b900b988498432d812bc682c173c32a435440bb085d942e5817286a6419190d8486c6436521b0c0d8e06cb039181ccc0e5605d842eca20e0112086630c67072346a321b0c0d84224a0b9e22421140089a445201b0c0dc4220a0ffa1fea091087234392a1c990d8606c7036481b080dbe06d704de82308241c12210ffa07fe03ff830e5083e0240023f8349c0f8a07f343af222490d8486c6436181b1c0e4606e419c705db432321ff80ffe057f062a834410c6a063702f1019300fe8875f444921b090d860707038d80e400e4602b002eca16a42e641ffc1a0a84260761048842ec21c8d0d8606e20374012c024c4224c391c12210ffc0c57444921b090d8886c6436521b0c0d8a06c7036581b400da806eb037b01c8c0e6606d3037701be00dc8073d03958229019d0079343c70ce383028634824421ff819c407af43d7031582ec41ff819b21fd60bb6861f032e218c90c6885ed02fe85e68323217610bb285cd02e3033350c0a0633431a2198c0cb207ca0ca9048843ea833250f88315a09108cc643c28c56866181ed10e9032b609108cc003d90c56865f21d1c656c0801090e8488432321261108e05d202570195108a6865902e4810dc0c6486220656a10cc5dbc12210a8485da42eda191918b08528029681f1c092807bd442381efd0b360c75421e81138089a84f40644a316809fa862703168179909e405e703cd21408097804dc4346219b40d5406b4042705de82a12176d0c6686344313818680bcc8c3503cd214b80a0404bc026e21a310d1a866d033780d200d2a04e409d3054242eda15fc08a68c38021b810f1186a05e64264017d009e2861a06318136d050007a4431384fe82ed21a310d1a866d033781ad00d5005de42af058a82eda0c0026c4315824441ffc1d84174024c410090910864643ff01ffc0858042903ac01d710eba075f020621b090d8c86ca436181b1c0d960723039981b900e7a072b02ec217650930883802e90bc583e50c2c82650132c09f81e920bb6861e031a217bc278c1c8d0d8606c2185b0b6e0d85040c0805064643fe81ff80ffe057f060c21fd90c9a07f243aea22910e688736443881b140d9207220393017611172175e0ffa07fe03ff830140ff207f343af216ec0804848845e08b99820121b8913a486c3036a01c3011d2115217e81222091085db432321ff80ffe0bc8431b018dc0bc405e3032781fd10ebe8bdc42df02f2817d88723439321b0c0d9206e2036b81261170811520804848842ec21740093086e24371a1b910d8606c5036381b500e3c06c6022a22f182d9c16ec09108bca05cb21b890dc686c3036281b500e46072c039981cc808a883080319a2cfc108e18b208048bc1091107ff05e103b0820e840c843c06348387020e05c0c2ef45d0c2e90093086e244dc86e482012122108e20473118306d84365873781002121d086a074a43a4a15740b36088b0b2505680bbd020042ed21338099e22b60d18868d4336819bc06900695115304884255012b047cc1ff817321fd61108164e166a1a320bb68633431a2189c478c12210b760b93024c22e100ba02da20c8c86e24372a1b0c0d9606d9036e81c8c0e7e048342ec217650b9e046842e486548244212b8088a2db60af6856a0819066f0cef094a080505db454782d642b7410250abe04240af3042202b305788363872a8319a18d10c3e061e032a218942f341b0c391c10090bb08b1d0e47044902e881151096086d4436186e8833f848d839221c950e4c86c5036381b240e10070e039b023a02be4180c319c1b0c361412210c8c87ff0295814b00f90075843c7214980aaa870244e40704847a8b3283ff81e5d0ff80b4007610402424421b080dc4040c4225849882930a7c820121221089004461183091242ef20d410cda1ad20ce20682091b066d0cff068f433a86a482eda19190c6886334313018a0479423a827ac17d02f34176d0c8c88f5031a218cd0c4c05e6430e817c80ca884e3439da1b0c377c1b0c0d8410320afc1662080486e2436181b500dba04544242a106c4e941221091c04711613059b02b2057582eda19190c688abe0c6707fd03ff028b416080a490fe70af643358a168244212b810e20454431a218cd0dae8aae4364870582bf81b55148e1b5e0804848843ff015fc0fe40adb436181b400da806d9036e81c0808a88455424121215088a04ad0206210f10d8c86c7039e8204c0aaa853102dc8468820121b080d9806e8037681ca00e62073b0409825310daa86d6436ba1b610d8a06c7036481b2c0db406df038281cdc090484854554018d10c668aae04a50ab9832d019510a6c8625030f05e682012176d0c8c84b0429f819510c3a05e643020180c083c10320910864642578198c0aaa865a0ca904884323216e4153e85d30257819510aaa853308d1040242062176d088a04b0429e014fc0a7c0a91020f215b00bfe05e64316099882eda0c0026bc176d0bfe15ba0bb685b442d8a17f805a085e642f685aa810020d410d48866d033a819b00d1e040942110133026dc12210ffa07fe05132123814c207f203f9a298c08a88445053721b0c0d8425320804898b447aa1cad081886cb0d95073b439ea1b0c0d8e09c1131706d444d809ca8244219190afe0a4a4255012ac09580454436a21b550dae86c3036281b240e760722038281c98102605d742ec215550cb622e6145a0a4243618a18836281b240e44072602e605d78201212210afe06d0036a01b640dba0702022a21155090484854222812b40b7a043c4206211a10d8c853103638937820121b890dc886c3036381b500d8c252e13a20a0304d602855143286c3036c81b74136609490241212150b7a11a20dc4073b0409816ec4d7c12210ffa07fe03f901fcd1388049844d9a1b0c0e76081304e50265d08aa86f2424f01b2406e0120a0bb687fd03ff026f0102609ec03f901fcd139409bd436121b290d8606cb037781cac11ea04e34271218d10c6685f2030205e682442277c093089e0436b21b5d0d8e06c9036f81c980b7609bf091109db08050402437121b0c0da80454422aa106c0b7627560d9606e5093109d20480226f0409c230020141ccd0e6e892a436181b2c0d8406d8137b06d4436b21b0c0d8e0728037889978372225ed0d8e072a11eb065b0baf0486424f85d984da8402820121ced0e7a86c3036381b500d8c0454420d840c824421b500dba244e114c204e090a86df43638902824421ca10e5486c3036381b500dba06e41229072b436581b2841cc176d0c6685994319217b00bfe0c220aaa84b04299887782f60632847a813891060138e11de1c960d8606c7036101bc4080484e2426a840c822e847e8244215fc0da006d4037781c0808a8845542712138d095a08334363210f10d8e04ee126f06e2437221b0c0d8e06d4037781b181066138a0bb684de420f217bc0bfe179a091085db4323215fc091c05d10224811510da886d5436ba1b0c0d8a06c901c401c540e62073b039101c140e4c057e0409817610b30859a42eba16f40c0605cc43258196c0c56853e0aab0402422a21114206410090910857f036801b500dba06ef022a211550904849e024c210f10dc884c60363813790d8c20c60e7a08130aab0455436fa1b1c36b41ff4125c85060284079683fe81ffc0ebc85070ea90402424421cd50e6e86c7036581b7c0db00482422a21160086c04884399a1cd50e6e86c3036381b2c0dc406df036c012611184120a040085da42baa15d90c0e0424021108ad8244211550da886d5436181b140dc406e702520498836b01c944314122109308860424f01c9511de121a1126126208a885d8436ba1b243934176d0c14060d0bcd0654430e85e683320555836386df832b817c0188410310836120a110e1a52083a15ee0bb6857f02b1217c40bdc18d20af8857b42f88180c2f341009091085db43ff015640ab607d3446301f310aba07ce42de817610e468724439321b0c0d8a06c9037101c700dae0498422aa127845ec16f80af485d8445e070e824f0455824c210310dc886c70d8d05ca0b5106c70e4b07e942ae87dc82de85cc839421ca90d8606c70391822402ebc1088204c10e824c418c90c6685ec0621040942ef219d10cea1ade09c813a20c8c8859113506c30e770268081305db4323218580c2e18ca091087374438a1b2c094406d808ab048842bf81b5007200455425105cc82e48873836186e2820121098206412210c8c86e4039e883e82e5865482c321aa90cda1a9e097c13a60cda1a621108163a0cda1aaa0d54866d06a104884323217400b9e049842e5812880ca88455440d073b832c86548244219190dc4073b024c2174832a412210e668737436181b2c0dc406d8024c212b822a41ca10e5486c3036381b500dc80454422aa12210bb085d942570128824c415780aca215e0d86073b0ca9048742ed22144091a87eb03f785de82ed21f0c0f8c177a0bb685f402b2817990b2685ec0311063282dd817382ec412210c8c85d742cba16610c500449032a2172c24c4121d0f7c07de091b083508a905db4306018242f341009088e103208048454420e040c820121b080e50040c42012176d083804d6022a217990db085f2036581cdc31a41b290d961cae080484d4027d0103108a886c2436186d4822a2111820641025091a867043388682832321ff40ffc080803f901fcd0fe807c203f50199c0cd219520c8c87fd0334019a80cd607f903e281fb80fec1952

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2048 code 8738 10785 == neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 2048 code 8738 10785 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [8, 16] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩, ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩, ⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩, ⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.upC 2 1 [0, 6, 10] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩, ⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩⟩, ⟨⟨(m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), (m.upC 8 1 [12, 0, 40] (by decide))⟩⟩, ⟨⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩, ⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), (m.sepC 10 (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.upC 10 1 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [9, 3, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 12 1 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩, ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 28] (by decide)), ⟨(m.upC 12 1 [13, 44] (by decide)), (m.upC 12 1 [14, 8] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [14, 44] (by decide))⟩, ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.upC 13 1 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 5, 29] (by decide)), ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩, ⟨⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), ⟨(m.upC 17 0 [21, 25, 1] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 26] (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩, ⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), ⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [24, 17, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 25, 31] (by decide)), ⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩, ⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), (m.upC 29 1 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.pinC 31 0 (by decide)), (m.upC 31 0 [30, 29] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [30, 27] (by decide)), (m.upC 31 0 [29, 27] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 50] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 42, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩, ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [34, 33, 51] (by decide)), (m.upC 35 0 [34, 33, 3] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), (m.upC 35 0 [33, 39, 51] (by decide))⟩⟩, ⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩, ⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩, ⟨⟨(m.upC 42 1 [43, 46, 34] (by decide)), (m.upC 42 1 [43, 46, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), (m.upC 43 1 [42, 41, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 47, 35] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩, ⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩, ⟨⟨(m.upC 47 1 [45, 43, 39] (by decide)), (m.upC 47 1 [43, 39, 63] (by decide))⟩, ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))⟩, ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [49, 52] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 34] (by decide))⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩⟩, ⟨⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩⟩, ⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [53, 51, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [61, 49, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)), ⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.pinC 60 0 (by decide))⟩, ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 52] (by decide))⟩, ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 44] (by decide)), ⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩⟩, ⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 53] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩, ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩, ⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩, ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩, ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩, ⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩, ⟨(m.bitC 11 0 3 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 12 0 1 (by decide)), ⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩, ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩, ⟨(m.bitC 34 0 0 (by decide)), (m.bitC 34 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩, ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), (m.bitC 41 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 41 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), (m.bitC 45 0 3 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩, ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩, ⟨(m.bitC 51 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 60 0 0 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 62 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 62 0 1 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩, ⟨⟨(m.bitC 2 1 0 (by decide)), (m.bitC 2 1 1 (by decide))⟩, ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩, ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 1 3 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 14 1 3 (by decide)), (m.bitC 17 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩, ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 27 1 2 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩, ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 0 (by decide)), ⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), (m.bitC 41 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 41 1 1 (by decide)), (m.bitC 42 1 0 (by decide))⟩, ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 45 1 0 (by decide)), ⟨(m.bitC 45 1 1 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 2 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 2 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩, ⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 35 0 (by decide)), (m.pairC 4 0 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 59 0 (by decide))⟩, ⟨(m.pairC 4 1 59 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 59 0 (by decide)), ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 47 0 (by decide)), (m.pairC 8 0 52 0 (by decide))⟩, ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 1 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 59 0 (by decide)), (m.pairC 8 1 59 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), (m.pairC 11 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩, ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 0 59 0 (by decide)), (m.pairC 16 1 59 0 (by decide))⟩, ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), ⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩, ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 41 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 59 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 52 0 (by decide))⟩, ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 59 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 26 0 59 0 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 28 0 59 0 (by decide))⟩, ⟨(m.pairC 28 1 59 0 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩, ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩, ⟨(m.pairC 32 1 59 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩, ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 35 0 59 0 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 38 0 59 0 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 52 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 56 1 (by decide)), (m.pairC 41 0 59 0 (by decide))⟩, ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), (m.pairC 44 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 59 0 (by decide)), (m.pairC 44 1 59 0 (by decide))⟩, ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩, ⟨⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩, ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 59 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 52 1 59 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩, ⟨(m.pairC 55 0 59 0 (by decide)), (m.pairC 56 0 59 0 (by decide))⟩⟩, ⟨⟨(m.pairC 56 1 59 0 (by decide)), extraU0⟩, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124)) (b38 : f 38 = true) (b60 : f 60 = false) (b66 : f 66 = false) (b96 : f 96 = true) (b107 : f 107 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 120, 132, 193, 215, 248] := by
    by_contra hno
    have : (neg 38 ||| pos 60 ||| pos 66 ||| neg 96 ||| neg 107 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : assign p 124 = false := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b38 b60 b66 b96 b107 b124
