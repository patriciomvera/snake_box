import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 11545476112387) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 77524764762243)))) (.fork (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (leaf 39033669476355) (.fork (leaf 39034206347267) (leaf 39035280089091))))) (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811))) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 92919001325701)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110512261111941)) (.fork (leaf 92919001391241) (.fork (leaf 110512261243017) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 1138699))) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149))) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 112710479126669) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063))) (.fork (leaf 113809185431687) (.fork (leaf 113810124972175) (leaf 96217938911367))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113810124955783) (leaf 113811198697607)) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072140))) (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 114909770817673))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))))) (.fork (.fork (.fork (.fork (leaf 15944596496389) (leaf 46731190542357)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117110136348821))) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 47830433718279) (leaf 84023517546408279848181778))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118208171532423) (.fork (leaf 118209782145159) (leaf 1253401))) (.fork (leaf 31337759301653) (.fork (leaf 84628054144109948558278664) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))))) (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 6107389979))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 51129237069845)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 88521223397525) (.fork (leaf 121506840682651) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797))))) (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351)))) (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 88521357615255) (.fork (leaf 122606352326811) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169))))) (.fork (.fork (.fork (leaf 106113677910161) (.fork (leaf 106113677893785) (leaf 106113677893777))) (.fork (leaf 106113677861009) (.fork (leaf 125736550106432867944038544) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))))) (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125906229502117) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)))) (.fork (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127548389367904913555996806))))) (.fork (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 31338833174565) (leaf 57727112241189)))) (.fork (.fork (leaf 57728185999397) (.fork (leaf 89464347790445215167578120) (leaf 92919941079177))) (.fork (leaf 128104984289447) (.fork (leaf 128104447402121) (leaf 101716168319113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128104984289417) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))) (.fork (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 130304812884133))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 25841409253391) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971431) (.fork (leaf 131404458746023) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 106114751783081))) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 132504104607913)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607889) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 64325255864341) (leaf 64324987297813)))) (.fork (.fork (leaf 103915996995749) (.fork (leaf 103915996995733) (leaf 99517816152213))) (.fork (leaf 103915996881045) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))) (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 65424767508519) (leaf 65424633159703)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135801968418983))) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349))))) (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))))) (.fork (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362575929))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 8657575985) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))) (.fork (.fork (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (leaf 125908377182341) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630151012359)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127008023109831) (leaf 118211393151111))))) (.fork (.fork (.fork (leaf 127007486173319) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745221)))) (.fork (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 51132458639373))))) (.fork (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130305886871693)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 130306960662733) (leaf 139035177109791426989342916))) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 52232104534087) (.fork (leaf 61029271330891) (leaf 52232104501263)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405666967695) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 53331750412361) (leaf 53331750395977)))))) (.fork (.fork (.fork (.fork (leaf 53331750395921) (leaf 53331750363153)) (.fork (leaf 132505178595533) (.fork (leaf 132505178595529) (leaf 132505178595473)))) (.fork (.fork (leaf 132505178579145) (.fork (leaf 132505178579089) (leaf 140244250521373594038632592))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 46734814781461))) (.fork (leaf 64327672045637) (.fork (leaf 51132995510293) (leaf 64327135043605)))) (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330785941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470319253) (leaf 121510599237829)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))) (.fork (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940))) (.fork (leaf 1761367) (.fork (leaf 65426915254295) (leaf 65427317907539))))) (.fork (.fork (.fork (leaf 47834326425623) (leaf 52232641372183)) (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415303) (leaf 135804250415255))) (.fork (leaf 122609976631447) (.fork (leaf 118211661586583) (leaf 135804116164759)))))) (.fork (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390))) (.fork (leaf 1777753) (.fork (leaf 53332287348809) (leaf 53332287332425))))) (.fork (.fork (.fork (leaf 66526963769429) (.fork (leaf 53332287332377) (leaf 66526963769417))) (.fork (leaf 53332287234073) (.fork (leaf 66526963769369) (leaf 119311441764553)))) (.fork (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903762026697)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119311307448473) (leaf 136903762026649)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837)))) (.fork (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053717661) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470702081848601313436) (leaf 1826911)))) (.fork (.fork (leaf 53332690001999) (.fork (leaf 69825498701911) (leaf 53332690001951))) (.fork (leaf 69825498701903) (.fork (leaf 53332689936415) (leaf 69825498701855))))) (.fork (.fork (.fork (leaf 105785658223678075989245982) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 1843297)))) (.fork (.fork (leaf 106389051217826615441096736) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))))) (.fork (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 61029808365639))) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 57731139051561)))) (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005))) (.fork (leaf 110016824881924623630630988) (.fork (leaf 139104396091621) (leaf 132507057823949))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091597)) (.fork (leaf 139104396091565) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503))) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))))) (.fork (.fork (.fork (.fork (leaf 110621361578709332567638062) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107217) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 132507057856721) (.fork (leaf 132507057856689) (leaf 132506789224625))) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912)))) (.fork (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603)))) (.fork (.fork (leaf 2007157) (.fork (leaf 66528305913909) (leaf 112434676557187077582389300))) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))))) (.fork (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))) (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664330421) (leaf 134705544077493))) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))) (.fork (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528306077753) (leaf 113643749955258445950943320)))) (.fork (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 16846315739))) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171)))))) (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768221) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243663455) (leaf 69827243532351))) (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985951))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023611969) (.fork (leaf 70926889394241) (leaf 70926620958785))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304358904001)) (.fork (leaf 141304224751809) (.fork (leaf 141304224686273) (leaf 141303956250817)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4210951)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4325661) (leaf 4210975)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4276517))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227397)))))) (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4309325))) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4358499))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227445))) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4211071))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4538769) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424097) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4506021) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4522423))) (.fork (leaf 4555191) (.fork (leaf 4424125) (leaf 4440509))))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4424133) (leaf 4440517))) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))))) (.fork (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4522453) (.fork (leaf 4538837) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4538839) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4407779) (leaf 4440547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783)))) (.fork (.fork (leaf 4506087) (.fork (leaf 4424169) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4506093))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4456951))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))) (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11677319179) (leaf 11678081070)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12080734260)) (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))) (.fork (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11677319187) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))) (.fork (leaf 1925267) (.fork (leaf 16107044883) (leaf 16107331696)))))) (.fork (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))) (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 112160387203096)))) (.fork (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 942115) (leaf 1990691))))) (.fork (.fork (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))) (.fork (leaf 16644333688) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 112161460944936))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 98967723868206) (leaf 100067235512366))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 116559910174766)))) (.fork (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 131953073193006) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 116560312827956))) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 876603) (leaf 1925179))) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))))) (.fork (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13690830915))) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716)))) (.fork (.fork (leaf 13690953804) (.fork (leaf 14698512460) (leaf 13691084876))) (.fork (leaf 15772254284) (.fork (leaf 131955086458956) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))))) (.fork (.fork (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512)))) (.fork (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1cdb04ed82e9c3cce0a2711944f5a62b1217d30b35825ac3b16084b0be58316c12363c690bee82f7474d31e9d0b4e8c9a616921f5d05594f1a62b1217650ab4875a41691386985fe85d6412f930699ad4829343abd3fa985ae82aca5f530c010ec48229c154e175b0e6d82d6c2d7608bb1d144d6a62eca1769054e821442fba26a90a7a4faa6153a17dd047a89aa66a421e1a9d54c59ac156632a98ec58316a45531fd304058582c3cd934a98f6285d9249531de31c54c7c34111a166c9854c77ac2f161e1a9f94c2d943e292f298bc5877aa6e53084b048d49ca618021d890fb882dc44da12329841e8bc243fa52d2986008762414ce1e6704b385d6c39b609db0b9d8536c3b763a298f448262474a21d409114c2db442622ac91d6488f247e1138298bad8299a50530c010be38209c144e175b0e6d8276c2e7609bb0f6d8974247931fd311688fb2439da2b91051f4e72614121d350f448fe042ce93ec9863389f4413b60a091bc04eb2610c237489564c7d943a2a32510b5d826ec3b76175b0e6d8276c114e0ba704138259c4a613749860085d943fa62089065085a843d420aa10e7687db42ed20a3f0baf89cc444922e498be38209c2eb61cdb05d38799c572122498ec487f4c61120ba70bd38319c2eb608db04ed85aec10f61ec70f138299c3ace0abb054485dc42f923c8906398224c65122a890e6e8fa263eca1e690b36877943f9a16f29544c248c51413289841e8a24449113c898fb28759415ba1e689244c7d942dc617e518304c22673e2083c9044c8c247e131f6d0baf4bc2617a61dd304a98754c18e61f1304be48c263eca26f10ffc82f3c7c12310917184a4262eaa097c9884cafc443e230089f04c30042eca0ba7063385d6c13b60b5b055d8750411e20a890b0482d142bdd2809842585d2a6013083d0fe982f4c3ba6089305498efc668220c7295f8c20f414ce1e670bad8736c174e08271cf8c2f4c3ba60a931f88487c63fa617c70bad82e9c572126f1860087f4c7ae217c704138289c2eb61cdb04ed8231c174e1e670f6d875043b8208f10e76828fc7b221dd31a588e2427ae30c010bb28ecc43a821fe10ae08770411e20bcf0afc873b42ed20a3f13988e1c414ce175b05d38d144706216e29c38c20f43fa6344105268757c5162092313c08d144174e17a70fd38319c2eb608db0e6d8276c2d76157b0f138331c2e4e1e87055d8ad441512097d0b9a8d2c471a20c729a58c7f4c11261cf30e964a2c6107a1fd30b718c1443cc60a631d1849cc640a21fd29d98c2d6c29b6175b0e6d8229c174e1e671298c73b4147e3451182885b8a42631f650f458b8c639da0a3e9b18c578410221d409d18c5e9c18e6097d046d8264c2c4e0c029a18c5d6c2d7632509c18c20f417a61dd305498d8427fa31e2d0a96823cc2cb927d1860082e9c18ce175b04ed82d6c2d760abb12e8cb9443a8139d18600876243d120989040485dc411e226d18be487504137632d18e6d8536a45a30a671b8885d6c1012173b0f444e3463b12083d0404858243e1217c915a8825f43ea62d5095a8c20f42bfa1d2d064e8e4825aa31f65041e825f43d461f830ad287d642aca1f149728c76243d1209891d28c75c454a308090be44c9463b121f650fb4853a42f913451841e82f4c3ba615fd1f884c1464a221fd29028c229c154e175b0e6d8299c3f4e2b9185e98774c112638909ec8c7f4c2f8e08270bad8736c114e0ba70f3385b8c17a61dd304498a44275231fd3045382a9c2eb61cdb0be38299c3f4e26109c48c254c18e528918b91825f43aa61f829f88c754c12f92f118f91825f26e231d8905338259c2eb609db0b9d876ec48212d118bb885f226a23099d0eee494463ba631111488c202c18e53111841e82f4c3ba61f131b08c7a0c12f9261185e98e84664222a118fb9831ca6423083d05e98774c2bfa34118f29825f2482317c90bb882622502315890bb285f4c12460ca30eaf8214439ea1f6b04758762c2f1617cb062d82d2c3c360ab30e9882c2c2da217dd0ace82d224dc317d305f58316c2d5a22e18aae82aca79c31f8304be4b3863eca0a670b338799c12ce175b046d8736c13b6173b05bd8229c18f608270edd8d58462c21de29ab0c7d94124632a10af18c5863a161e8b040a828fc189a2a609330c5e2c3bd615cc9530c762414121e89044482db43f6220610be4820c460c31cdd0f34481862b1217d30fe482dc42ee21e6f0baf8544c179a15eb0ef58762c2f1617cb062d8786c16920bdd0bee87d742d3a0ab29d50c762c2c352aa18451825f2654328a1041e8298c12fa0bfd049c8e28639c20bce9450c5d94107a1563053182abc12fa1ef90f918757c109a08510b988848439e935218bc5823aa4a431d8b0ea54e48610a208f51890c5cc4424308eb1f10c5e2c16952e218531825f26c43083d0fe987c8c19462f009910c30043b120a6704b385d6c13b61e3b0edd822c4196209a119a04bf0618021ea712a08276c1342153b045848f0618021d89045382a9c3d4e175b0e6d8276c16b616bb045d854ec418126c186008762414ce1e6704b385d6c39b609db0f1d85cec29b61dbb1060c22c419621d4105e08314411121fa90be44cd063ba208890e9485f225a83178d0e864d5063aba0b4892a0c7624114e0aa70f5385d6c39b609db0b5d822ec2a7608890458832c43a521dd10be44d1063bc627810af14e1063fe217c89420c7504131208210f3a4fe06197616db04234de0615761e8893c0c298c107a1fd304be85c8c7b031e6306394b6063cc60ca30639496062eca1fa505cc875e26303083d0fe98598c12c6097d0b91831ca75031765045282864137122818b31825f27903083d04618750c12f92481841e87f4c3bc615e3045182a8c5e03097d1b80c318c18e52701840085624179e0c2f1c8048c061802083d0b8c87c647001250184ed8289a72031e8105a487e2c4203084b04154f8063eca1fd3064585a2c18e53a018600820f412721e390b8c87c6412b215591c00c25f450031d4105138276c3db5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97d0eaa85fd25ceb175b04a34d9d62c9a38b51d3ac58d42ce92a759acc8b754127122758bb28214413f217309a3ac20042eca1e8105688c4d260eb1f450b29481d62a6a097c9fdac7e442e612fb58fc38311c39b609db0553853ec52b123b5949a82a9a7b6b1f5306318542a6b6b08010fee87a542e9929b58f76879d418021eed165a4bad62d3a1e9d1ca249ad6170e1f87155ac5d6c39b60a670553884d2596b3a791a5ac7d543a8124b5841887502716b0b870fc385d6c39b60a6705538d1026e6b0b310b98873442f221d91138048cd618b61e5b0ec58592c3a960c2b12724a4d639b61f7a989ac27e4166121358ef18d8842bc52e358bdd832a26c6b1f650e748594419612a358600820f43c6a0935161ac25f415321d40921ac5d942fa60b0b0b8582aca406b1d8905bd823ec2eb616db0b5d832ec64a217c9040487a225bab0c01041e87c642e3229d584be85d643a8121d58ea587d2c3b160c4b062d8546c612a17dc996ac30046b3209390eac8d35611321d40926ac300418221de10ea04c3563b121f650fe987b742a4a1d25046482b242dd21f1491aac7f4c17a63ee91d0885b8a4aab1fed16724e5563fba1fff04b582a6c2f6a1db50bbe8250a4cab1fdd0be9854f43a7a0ab2912ac20043fba0c95058b878dc2dbe17df160a4c156422a20559dca82f741236084b04b5876d2772b3a950eda4ae5616b6175b05ed48e562eca17090ba282fc26b2b16c50bb24965650121dca9ccac30043eca1d4105ad85d6c17b608a7133c87842752b17650b35825ac3b16084b0be585d2c123617dd0b7289392612b15890be985d7416ba371585a48767415653b158f268d102562b0b5b0a6d87b6c2eb61cdb04ed8229c3cce0a271f0089f92422b09e50bb24f85616b614db0f6d85d6c39b609db04538799c144e3440960ac5d942fa62e4516748ef92502b1f430aa1825f2402b14db0ea04ff962da22fe58bc882d226fcb0b5d1ea249f962c9a34409df2c5d943b6a166b04b58762c109617cb0ba58246c2fba0bdd04fc893927dcb166b04b58db963b16084b0be58ab962e96091b1172c5f7479cb24e505ee4b3963db625011872493962b120b311db285cc261cb0b5b0a6d85d6c39b60ba70f338c02276cb09a9051482d2266cb22051cb28f596104e30791ab2c736c137632509cb2c7d94530a364517228ef14424a30650b7c87fe4179e1ce10eda825ac1096174b052685cc410a21d5e9832c7ffc149a33a505ee8246c1096096b054d89092674b3c250ec585f2c18b621a5051f88e1473a129a58bad8c696174e1dd290d2c30042b121d89041e85f4c69520bcf17d48e7441012173b0f9d832ec2f92175b046d85b6c3f920b5b0b93823ec16921d41049c87d742e320a990559825f414e60a630f5185b8a424b0c010b5d826ec2eb61cdb0b9d8536c644b09891112c23c43a813c258fff859ac193624258eda856d439c237c504a1480962eb616ba9fe2c75742aba3d449be2c5d942c1235049de2c30042eca1f65041e87a242e761f3b045d832ec470a175b046d8736c2db60a3f05ad85c9c154e08fb0ea08293469520bcf0ffc8d66412721719054c825f413f20a630aac85b8c155e1ea305398a0427a8b15890be985674133a394585a482acc1856164b0f2d4f91618a217c89722c5da42ec936459022828fc2eca34a905e78ae642eb616bb1e3c832ec2db608fb1e824c116133a0ab29022c8e143d123c790bf885aec6e22175b05d38c022470b173b055d85d6c13b60a6706338c022530b0c010fb28745464a216bb04dd876ec2eb61cdb04ed82dec174e14db04b38c024147e2505158287502410b0c01041e8d6642f4217591484829d2560b17651a5482f3c7a0b35990eac8d4163e8a15ee9282c5d9469520bcf049c82264158a1e6e9702c25343eaa0a750bd68a8163fa61edd1fe8488163eca3bf90e8a8c9442d7609bb0edd85d6c39b609db04538209c12ce34409dfccc1e44ef22df90bad85cec73a12df9860082d6c14ce1d4104788262411760cbb055d8736c2db609db0553823ec18ce3009051f8e3e449f334a905e74e3e63eca083d0ffc8d664127215e3054c8d9624ef31f651c3c85d6c2d760a671e3c822ec15761cdb04ed82a9c18ce3009051f8d2a4179e26798ffc8d10274f3083d0b3a879d4166a29089e3cc76243d1209890bf88b44270f3173b050487a2260f30c010ec485f1c104e0a270bad8736c13b6173b04dd87b6c3d1209890bb8823c4537317c90bf887502437317651eb4876d410c23069115c8bce42ed23ad8915cc7d943a2a32510b5d826ec39c2175b0e6d82f3c104e33d8979cc30043eca083d0e7082f3c3ff22dd919ec85d6c16b616bb05338750446b20c010ec487d943fa61e8904c487f043ae21f71049c85f242ef61f7b04348236c39b61f070f4382a9c3e2a1de312408af6615e617a499ecc20f416f608a714ac4b766180217c7051385d6c13b6173b05bd87b6c13120939136cc7f043a813ad99c6c85f1c104e175b0e6d826ec64a22b991c504e3663eca083d1ccc87384179e1ff916708ae642eb616bb132c88d6611760cbb0e6d85b6c154e08fb14acc778c2bc63599049c82ff46cb3158304be4996618021d890f44826242fe21da10fd885f246b3220610fbd823ec147e1cdb0b6d82a9c10ce30510af14ae661802173b05bd87a243b4235998fb287fe43c7139998fb2820f43a2a32510b5d873842eb60bcf05bd8229c12721e391c348778a5933175b0e6d85cec170e09bb0b3a8c94417421e88978cc3004114e0aa70bad8736c16b616bb045d87e1c54313519860085f1c104e0a270bad8736c13b6173b05c3826ec3db62a198f3a8750464a227e89e0cc5d6c114d2c19860082e9c10ce0c670bad85b6c13b60b5b042382aec508127e984108262277d30c01045d87e1c47d31e8905d0859d25bd308a7055385d6c39b617c7053387e9c60a13ee985ad8536c3db6175b0e6d8276c174e1e6705138c14259d30b0b0b8582acc18b61d8b0b35876d241d30b5b0a6d87b6c2eb6) (ReplayFast.packedGroup 6 0x17530b04855b272c71fdd04f58746c169a1ebd0bea89b826cc7300905d385e9c10ce175b046d85b6c2af61dfb0bfd82d9c3cf608fb0502824e46b323fcd19d18258c18c61cd899d1c20f42dc61cf905fe873642b3214dd17564a68e107a1fd30be387f1c104e175b046d8736c16f60ba70ebd82fec3cce359905e98774c1706089306398554c10161cf90e6c49c8e2eca15f91c9185f1c2eb60ba705e987a4c4a4708c5060b4e48e470a32ad184482e9c2f4e175b046d85fec120e0a670ec38331c3ace3a430b0b8df0c2aa6160910114c08e149a21349011c5a24148a14f106024df0e3fa60c7305398224c548617d3054b8213410a227e50e70889d43a960b4b0fa58762c2f160c4b0ac582dac3a36089b062d826ac11d6151b121a82acc728616e30b798268c193a0c0d0ab185f743bba15750ff3827cc29ea0ab510ae4e50e3fa609230b91873cc750216d5060b853c43a593a4385a285d9254870ca314464c90e107a1fd310fe8eeb464a216bb04dd876ec2eb61cdb04ed8229c104e096718048288c2c4616e291c1c7ffc2bfe1657042f853fc775a3e831e818fc0c64a13e83860087d943fa61715044582a2c18e60a670f338259c2eb61cdb04ed85cec29b61dbb1ffa4fc0e13761dbb0e6d8276c104e372c9581c5f1c5bb2175b15cc4f40e60f23cf49681c7ffc2b7e1ec304174e40e3ffe09d70f6187eda4207307904be4f80e3b121e8904c4830243fe21771109285f2244070c01041e85cec1976175b0b6d82d6c11f63599049c8bff63ab20b59161a49ff6184a0bc50b774aff639b6082699fec5d4c3e1d23fd8fb2830943f8a0b2e9afec7b843a8125fd8ec487f4c2a4a0b251016487f6107a1fd306098303c775a0bd29d7ec7a4c17a52afd8400856242eca1fdd0be98562c3c9616cb0be5878ac16560bab0b758746c1136179b062d8756c627a1e1b0bc5828ac135608eb05cd8256c417a25bd05a4832943c5227bd055982d7418ca17a305f985c343af20b030f9085a143d7a16590f408548c5db927bd8fee8748c137216f50eb9878142dfa1ecd0589496f6100217650fee85f4c2eba0865100e8e2f415660aa50e91826e42dea16c10b7e87a042e4222ec9c5ec7f742f46253d05f9482f62b121fdd0be9826742b3a2f4d184a82acc169217a305f9880744a7b170d0ebc82ab44839313d8ac485f4c47da383d04ae87774133a159d17a682acc169217a305f985cb44039383d8400856242eca17d31c6e8e7d42eba0b5d184a82d24156624cd0e918bb743d02179905768258417aa08a105a2877c25dbb08010b0c826e42b561dab06258592c2c560aeb0f1482b042de938dd8ac485d942fa63d9d0432823943f4a0c6517a682d2418a60ab30eee8748c44ba16f5057a828342c1a215d840087f743d6a0855062a87af43d020a5904414897610021fdd0a75873ac15d6084b06258592c3a56162b0aad876ac3c521d7304dc82bf43c0a2b1c9ecec20042b1217650fee85f4c7c3a0b490ace832943bba0b5d05598748c663a14eb0e7582bac10960c4b0b25874ac2c56155b0ed5878a43ae609b9057e85814563b0cc10e8c4cc7610021fdd0b7a82bd410aa0c550b0687af43d020a590ebc4f8763fba17d30bae880743bba099d055985e8c17e61d790b86890763d0a1f0305294a07616f61edb196a480762eba1da89ff6c2d043d012fed8fb285c5445a23e009df6c7d9415461da50fdc48fb617ba175d1d764b7b63fa617c704138f6442eb61cdb05d38799c3ba60bd304a98a84275db17dd1bf282f7265db16090f2248bb62fa6376d182287f746eda24350eee8586c3b1616eb0e8d8b5b26edb1fdd052d8596c2f16084b0f7585c6c5adb2ff50b864d5b6100215890b68873443d02158b0fc58762c10961d4b041585cc43f220b489136c20f43ba637ad05e94d1b6554216e29236c300413121e890eb8881b618121d409fd6ce0c42bc52fad8b268578a6f5b0a9313d6c2d4c12f93bad860082e9c18ce175b04ed82d6c2d760abb19288ffd2535b0c010ec4856c43b6216889756c7f4c2dc60aa306398794c2a1532ad845382a9c2eb61cdb053387e9c601138ad8b5d876ec2eb609db05d38259c4651372d84b38c0224e5b083d0f3a859d42eaa20749196c5aec424a2d2d8bad8e1e26a5b08f1170285a22725b3cf518448c944404a0ba69f16c5bb43ded2e2d8ef18578c3e462e209d16c76243fa6171d0f8e829b2785b16db04334b0b62eca16c50f628231439ee155f1016c59bc7f9b1e930a7882f4c110a3bcd8bd38af3611b60a0699e6c7f742fa61d310ea582d2c3b16178b05d582dac3a3608eb0aba853d415ea08fd0e9187af415661f990ed18d3363be61d789266c56242eca17d3065282a9472893f4d8ac985bca5e9b17650432831947a893b4d913a832e4669b0b4b0bc5826aa7a9b15390f5c4b53611b61d670b79495362eca1fdd0be985f0c3f860c230428874c43a960b4b0ec585e2c175609ab0abc823943d71244d84008586c2a361d8b06258562c3e961d31059882e4414c21e8099c6c30043b12164d1b468e724170e08470bad85b6c16b616bb065d8e8a26d1b164d1d3a49a36109a0cbe9d46c20f43fa6308d05718298c3cc6097d06398264c511b179d0b794c236107a1fd30f918328c12fa270d8639853747b692b0d842e85bca661b084b0ee548c362ea20ca89e86c32942f221eb89a86c7f742fa61fc3041182c32621b08010b2d8c8345c1b084b0ec887e2c3d013a0d8fa58312c2a35320d84008316c2cb61d8b04258752c3f161d310b98873444be93ff59e3c8c8925feb0ba30f5e4dfd6100217cb04158762c10961d4b0fc582cc46beb0a6112fac75843d0139f58bb287f742fa61ddd04ce82acc2f460c650ebc8960417e6170305294f3d661ca23851c7a8300249eb09530a854e3d6408a3224947acd8c4180130f58af1856347eeb2e7504534bdd664a237759e3c8e7424eeb083d17da8a6d256eb0cc705e38a81246eb1ffd04be4f5d62b122eb50be94d5d6107a1e8d04c685e0c6c42))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2555126a4c4ee7c5a0cbe909dc739c2dda0b56971dc28e411f20b190e9c4e8ee3f221530951dca0ec2ec9323b8bb2823142d8a1f76961dc5f24140a1cf104424e0ee3b0a0c84941dc7b142d8a0a0e901dc7f4c39e61f730b164df6e2eca15f90b074ef6e16620ad11ad54cf6e3b121f6505e2853c43e2a0a890f528a94253b70c7318edc25f457fa1e669f6dcc2ac2fe92edb8f608db6e15120aa10ea04eb6e3eca09630ab285b8c3e2a16a70b6d8261a49b70a4d04064e36e18021f650fe985a8419422eab0fbc8258c3a722b5b8ed2831ca66b716a1065087de27ab709e10ea04b56e19462dca9aadc736c3d0e1f149cadc276c12cd295b85c587e2c2f16084b0f7585dac12ea090c9d2dc7e7419512a5b8bad85f1c4d69225b8fb285a24122a0c889a2dc7d943b8a24329c2dc74e411f1285b8fb287f147ed5205b8504859b27f370c011eb2882147135279b84b38276c3b752b9b8fee85f4c15a20b310ea58762c2dd61d1b062d87af415660c3505ae8568c2e19269b840085cc43c421d30994dc5b8c16f20bb89e4dc2a8c18e52c9b84c487a242ee22a509c4dc750451370b5b0a6d85d6c39b6173b04dd8bdd24e371f6505bd823ec406a175b0b6d853a416b616bb065d8d5aa5237083d05ad8536c3db6175b0e6d8276c114e1e6705138f80468d93c1b8bad8b06e2ff60907060282112703717190ea04a06e29a20b48980dc5d6c3bf5201b8bad82dea7fd70b7b0bad8241a6fd71611195549fae3b1617ca9df5c7f7429fa3d3299f5c552c2ba123eb84008752c58d61d8b048c8f8aa73d71ccf0b76855da63d7177f0b76857da7dd70a3f0b7682bda6dd70c0104108308415092aeb8fe982f4c3ba60c931c484b3ae6bea08009a75c2814110924eb8400856242e2217e712c08285a7ed70b87042385d6c2db60b5b0b5d832ec46d732511ab54f5ae174a16f296b5cbeac3fa5356b8600876243d1209890404828242f921d710ea04d9ae3fa60bd30ee987c4c7121326b85d38d0c47d913c6b8e9c87de258d71d4b05a58762c2f160aab04d58feaa40d708511da64feae2a720cb897d5c202c2c160a6c93d5c596c48693bab8fb282094127230511ed5cf0b411f52dab8ed282ee26b5708010ac485cc416620b910fc887b4472012eab8600832842d420af89d55c7a8455571ec10ea04caae6d1a2cab11954f2ae2eb617c69655c2e1c695738291f00492ae2d5217089c55c8e542aba0bdc9855c778c3c8e08db06534bcae17ba170919868246a76570c730f318278a6657382905d348cae6cea368d0be385d6c170d252b8b9882cc41722356c9895c762c18b624349f15c562c3d012e2b8ab18beb26c57151b05ee498ae2c5e0a190fb74a8ae3b121f6505d4821a43e292c2b929082eaa6857083d0fe982a4c11262f009815c76243eca1529045487c526f971fd305e98774c7062089304058209c5b970c731ae5c736c3ccd25cb84fc85d9273971fd30b058202c2ad921cb85e98e0c43d260a930be385d6c2cf60b7b0acc824e279971fd30f188ca2c48960bd30ee98e0c43d260a93040585f1c3f8e175b046d874ec14f60b7b05438561c170e08c706438d66474021d591b4685b545f161d890fe98c3545bda300b058e87c743c59244b85d38219c2eb616db05ad85f1c5de52f8b8600876243fa60bd31c1887a4c2f8e1fc70bad8236c16f609c71acc876842f4222b30416859b42e3a2ded1af9859ba6517208b0be385d6c2cf60b7b05d3824e417a61e931d594822e107a38310bd38219c11b616db0663823ec127235990eac8560c12fa0a93064c8200c77e63a0a9f05ce83444e92e0b8bb28787c3a8a1cee9d05c5d947be63bad1a0587ddc2e8a0c6e9a05c5d9450160cc5047b4a02e3a8a17649805c76243eca16f10ba482ca412523f289df9c76243fa60b1d0f8e858b27be717651e79859ba6be736f31c1882e9c10ce175b0b6d82d6c5de708fb153a4dbce2eca17c70bad82dec6b321d591e79c751413dd2cf386008d6cc6ce609811fb985d6c2e7224b29fb9c2d6c2f8e3373153a823ec2db62fb299b9cf5cc4b6616e29eb9c20f4611217a704338236c2db61727047d8f9ce3d460bfd049c4d9ce180237b30bad82d6c2f8e1d4104788a8cc2dc62d3317d985b6c11f61f27153a87a8a5f67086718444dece107a0b7b05d3892cc127235990ee982e0c460135b3951988cca4b670ca705538236c39b61e7b0fbd87e9c12720bd31d59c2a4c2b312ab38bb2823143b9d22b38be385d6c2e760a090b44492ce164e08a705d385b8c17a60a930f514bcce16b61edb0bad8276c174e0a27184448cce149a15e29e99c5bf439e92d33841e82a4c15aa1f2305fe8228c17a617a7046d8576c18761f5105104a8ce114e0aa70bad8736c2f8e34338fd38c222486716090b444e0ce180217c7051385d6c13b6173b0f6d87a2413120c0911124cf4e60a62dd30eab887f25ba717650fb2820f43fa620d305118588c18ae3bad05e987a4c11de2cd30b7187fe4118a1e2e9669c229c154e175b0e6d85aec11762f749069c5d947a0639530b0b8954c470a09890a7888d4e3a8a0c169ea9c7a043b16158a9aa9c559439f12553972487f4a72a71fd31e298c94c2f8e175b05d382f4c3ba608930aa9831ca64a723851129c58243d113c5385338799c2eb61cdb05d38209c44d930538600876243eca083d04b487f94142a1d1519218744419220a910b488539c13ce15170f8b8765c10ae0c570aab8755c2b021781139182f9c534632ad1f0982e9c10ce175b0b6d85fec120e0a67047d824e46b32291305ac825f419320c050b04829142aa622e29489cd98c682639e30b714f84e107a0bd30ee98c02415260a6704be85d6c17060b7b1acc4d04e3fa60ba70bd38219c2eb608db0b6d85fec14ce1e7b0afd823ec140a0c73049c8ff3477da17230acc4e78e107a383105d38219c2eb616db0abd823ec6b3215831971c558c39b122e3841e87f4c44da0ba7043385d6c2db61ec70533823ec18e6359905ac825f42e4616e30ef187c34111a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x86b0ef582e6c3e960955059885aa416920bf10f4e85754115a15d10ee6879e43a2608330fd14d0be2b121f9518678586c3c36151b0ec585e2c189617cb066587d2c166217310fc882d242ae224aa92e7c5624139615cb0ee58762c2f16084b0be5831ac18b6086b048d85f7417ba30cf184a82554146a1e9d1aa04c33e71ce389705ee4fd3e1642364e97a7c21543f69374f84be89d3e2f8e08270bad8736c114e1e671f008278a6a9f1f650bfd8241c3c8a09450ae2830127c9f0af90618875026c9f08c10f404993e145217dc9d27c25ac752a084b048d82f72789f09a90ae84b13e107a09e30f718f804198631da9827c73ec3bf61d390e7c4be3e3b121f650474873a42f912b8f8b5d856ec2eb616db04fd87bec4b1f0b390fdc4e63e10e20b4894c7c20043f1a2b6690c7ccc3c18013e8f8e7d877ec78d5368f8bfd8241c180a0c449547c5dd42a19328f8be4831cc12a60add0a854d23e2eb61e3a9247cbc3c11b9388f8b0d8fa5c611f1d8b0e8d4823e10020ac104aa4bc3e2f1a1dd50bda49c3e2eca09c50f6282dda661f16a1046c48c3e3eca1fd3053382d9c7c020c730f31853743cca150a9f07c7d943d4a1cf105424983e3fa63e011d954a83e3d12246d1c204883e7c0234409e07c5cec13761e6704448f80418e61ff10f3285f243d4a3a669bfbc5f1c144e175b04ed8a07267ef083d0fe98288c2c461ee29afbcbf04478125f7860085f846bf929f785ad8536c3db6175b0e6d8276c114e1e6705138920265ef08010ac485d943fba17d305968b1dc11020c81058885c442a621d4b05a585d2c3e961d8b0bc58212c18961d1b062d82e6c12d6085b0a8d8b59c2fba0bdd0f5e82a74133a0c430559827cc632d2c778400856244aae0a810b4082c043f1237b716734bede3cf215d09bdbc5d943fba17d3185b85f742c361e1b048d8762c2f16084b060d8746c1736096b042d8b59c3d7a0c430bda87ed416061dd50fca87b4c11ba0ac5041985c4a616f17650fee85f4c153a099d156b821543eea2237062187af43a360b1b0b8d8762c2f16084b0ea58552c2cb617310a9882acc3df20b5d0ae8488de3fba3ed70bda8ef5c3d7a1d1b058d8762c2f161d4b0535854c43c1a0a349debc5d943fba0b0318eb82d2c2e96178b042582e6c10b6319698ebc5d9443af16e50b984fb5e2eca096b042585b942e961730956bcd35c3f6a096b042585d2c44e934d78fee85f4c188616430f5e8746c1636171b0ec585e2c1096166b05358596c3b6a0ab305ae828d24aaf08010fee8ea9c48ae0c95054a876d42cd6096b0ec58212c123617dd05ee8b15e2b3a099d1af34915e2eca1fdd1e4b8fa5c2fba0bdd054e85674133a35e70ec5859ac3b361f9b16b387af4188617b505818c65e3da62197856285c4a7d2f08010fee8586c12361d8b04258562c12d637669e4bc20043fba17010b9e8c85a712f1589188b85f742c36091b0a8d8762c10960c4b0be5831ac12d61f4b0bda828d42eba1e0d1d1d82d22622f159d04ce8d79c3b161d4b0b358c79c3eea1fb4990bc56242fa634e70ace8267459ce35e70ec58752c2cd6161b18f388fb43eea1db5051a829ac2f161fcb052d8c9a26bcf15890be985f2c18b6326898f3c56242eca17310a9887be413520b491ea287f2c16ba178b19f54b39e7c160bdc9a73cf82c2fb924e78bea85ed271cf17dd1fe282f7261cf08010fee8959c7dca376796b387af418862b678bda87ed4106a0c550f404b59e10aa16430fda4959e2b161f8b14b3c762c10961d4b0b0d820ac45c93667913a82144750d3a678fb285f1c104e175b0e6d82a1c13762467992887c5270cf08010fee82a743f2a3ea90bee85a542aea161b0ec582daa674f083d0fe9857f43ee60b929ad3c299c12ce175b04ed85cec3b763ea7992882a225d4f17650b77827143eed3aa78ac485f4c3a36171b0ec58212c2c36082b0b2d8a29e2fba0bdd0ace8267464d12f278576873b4141d2727965d8241a764f3f3b0bb24ac9e2bf217649993ccd6c180123278600827043b821d2c9a93c2aa42f9125278aa28e49e18021f650fe98b7b461120ba70bd385d6c11b61cfb053382d9c198e207b0ea0827043b8234b106398559412a62fc78a6e8542a6f8f0c010ff08f56a778f0c010b7082f843a8123c78fb283094538e318119838b7b42d2d29c7860087d94107a1fd31d488578c4f0e0ba70bd387e9c18ce175b046d8736c13b60b5b0b5d855ec39f61dfb05b385eec2e4e1e87055d8c94440f61d4114fd87f8413821ec10e9c82a24688e1de50579823e439f20c730f5183234137a150b0fc285362688f1d890fb287f4c3e2a2a2b0ab285f2418e61cf3065449e1e107a1fd31afd8cfec2f8e1fc70413857f43ee6175b046d8736c150e0b2705fd826ec690e1ea29d43c752c16961d8b0bc582aac13563d4c9a43cc94453f524878bb2889d410a21d4b05a58762c2f160aab04d5854e439ca1eb89983c5d943eca1fd304b18c60418e617c7057987dcc2eb60c0705d38cfec399e095f0b7f85efc44ea09f904288752c16961d8b0bc582aac135615390b5c87ae4183208a51efd85bba67f71f65061282f4a7bf70bc50a7882a126bf71f650fe9830944c2129fb8ec487d943fa60aa30639855943e2a15a50adc8cbee2f920a310e7c4f3ee109a1fce967dcc06c114d34fb92bd88fb249f714db1c7dcd72c7c0128fb85d38799c144e1f65041288d526ef717c7041385d6c39b60ba70f338abaa7af715fd04be4b5ee12ca0af89abdca1ec3ec9257b8400856242c36151b0ec58312c2b1617cb0fa585cc416620b910fc887b4415a20b4904478747c3d01287b947a8309441d1207b860087d943fa616a106508baac29f215651e4d874e27b771ed10bae8d4326b7708010ac48746c2e361f1b0ec58212c2c961d4b04158292c16620b490a6887a0279771ec7165dc5d6c174d34bb8bb28c8ec16ee0cc50f674c2ee15ba0963127a4fcee114a0ab8979dc56243a960b4b0ec585e2c2f9608eb05a4873d4145208f4929dc7d94104a) (ReplayFast.packedGroup 6 0x175b0b5d8299c64a24c6104338319c583216db04ed8211c157623e8a630c20f43fa60bd33fd08774a88c3083d05c382e9c3cea167505e98774c2ffa1d8304be5fe862d260c931df85be86669a1eb8a7d0c200418c25da0abd0c300416f60b870f1c879d42cea17a11a5a5ce8616b61edb0bad8276c144e33d8aed0c55843d016da18fe987b74894215e30ef18df2c174e17a70bad8236c2f8e0a67066382f1c426a342b0496873cc2cb976a18fb28203c184a30531e815ea86894215e31be582e9c2eb617c705338d102854309233b905f28639b63432ae50c328c3e466ec0a650c3004107a0899064c8a75289433a9119568b7a44e9d68a18f0187af291431cd11ff65c286107a0a670f3385d6c39b608a704138bc443bc5772184008562416221f110f5c5ec8612c608f8ad90c7af41566171b04258596aa6430ca30b7958c86149a1d3ea190c29443ba21d40ae90c7e34da431f951f545348614ce1e670bad8736c2e7614db1de38c8844d81492186269c302e2430967109a54486109a2274b090c5d6c14ce3b14bf10c2a743f1a17dcb710c31344acd4e218e7d877ec70b556218fb887502cc4309cd05e687a7412e15a2198478586ad44315890bb282e2c3f16178b042585eac10560b490b689d08610ca1d78aa10cdd3c10796421927c828fa884315cf061782f3c16ee0c4d3810cfb94f08150218ac485d942f960bab05a4821942da21578bbe0c76243dba1df50bfa87ca414b95bc18ac485f4c124a0ab8b9e0c558c29f153c1853182d4c3f0543c18f32831cafb832a3b138782cbadb831729126d5370615420ca118305570649aa2a74b2e0c20f43f720879059c85a64450149c18aa8832a2e3831fd30aa8831748d820c72bf60c2bc43a815ec19df48bc62dd83083d0fe98798c14c629dab360c2e842b1946c19d6d98b0411b60afb0afd8963ae5831f610f4054b062cca17c8b160c7d943fa61687065387c543c1616e2ba60c7a9c13b6153ab260c2a842a2144c18a708e93c41bd58c185ce85f72d1830a4d053187b8ae1833ee50bda8e87c3f6940c18ff882912fe830b7b04fd8229c12720bb9151f8df1c167214db0e6d85bead6831fd305ad8536c2eb61cdb04538799c6e0216e2b6a0d99043ded4d418ea587d2c3b160c4b0be58546c43aa0bdcb4a0c21848c814941846a877d2e28314e13d20545062f3a3f4cb0a0c9c6c1271414185bd85dec2eb608db0e7d857ec16720bb8b320c53848c830c4d3d20ce93cf0815a418b51825343bc54a418ac485d942e6215310f7c8f13af8831fdd0be985f0c10461cf4ba20c7f742fa608130ba65110613da2decbc20c20042b1217650fee87ffc41be20ff0eda8240ce1020a0135409c6043a96174b0fa58762c10960c4b04e285b1418d60c5b0ee582a6c2a3609430bee82f74147a163d184a828d4195a1d5d1cc785c22e30308010ac485d942dca0b310b9887d042b220b490b54826a45e5546818bae8757414695a81b20085622d50317650be587f2c3b16178b0ea58272c2c360a6b05ee85b9410020b310b98878343e820a35065685c22e1034d01040085d943fba1fff330085f742c36091b0a8d8762c10960c4b0ac582a6c3e9635950b7282714166209430590824f43d014d01840085d943fba1fff0be5820acf4021d8b042587be43a960c9b0fc582cc416421e8104e285b14127a0942b300c5d942d8a7800bd00c20042b1217650be587f2c3b16178b0ea58586c2a960bdd0b7282cc41642640184d4878342ba178018400856242eca1fdd0fff85b94138a0cc512b38cbfc10960acb0ee582a6c12860a3d0b1e824f43d021721059085c2416620c290ea587d2c2ae21d8b06258a37c6c5532ff8ba58246c79c93cff8ec485f243fa22d3e927fc30043b8228ff84888ae543a8120ff8bb287f742efa16b51e1f8b9fc18aa317f0b0d8762c2b1616e5059885cc43f2236be98bfc5d942fba1f7510eb4b9fe100215890bb28ccfc13f22567059885cc42f2236bf0bee82f7449ca233504d485f2c3f96082b0ec585e2c109609cb0fd587b2c12aa09c50b6285a742d9a3955132a85c242a4238aa9b5fc20042b1217650fee87ffc2c36091b0ec58212c2f960a9b05a48d65429a21e810b9e827141285273f8bee8a37c17b92b3f8b6685f72667f08010bb28230443ad2d3f8ec487d94107a0b5b0b5d877ec2f8e17c916ea825f412ca1663057c4a8fe16f609fb194d828e2787f08010ac485d943fba1d4b05a585d2c3e961d8b0bc58212c189609c50ba285b142d9617cb04358772c2a3639550bee82f742a7a1d3d0b9e8780c51be2c5704aa8823c140217090f5482fc416921d9d1cb14a37e3d3a169d1af34837e100215890bb285ed43f6a2fef1c2f8ca7c14aa1e551b0f8752c1696174b0fa58762c2f16084b0625833142b160ccb0ee58546c3d0217dd0b9085c24185215709c2fc5d943f2a0c551bcf85b94743d2f9f8fba85f726f3f08010bb28752c1696174b0fa58762c2f16084b0625833142b160ccb0ee58546c3d0217dd0b90856742ae21708994fc20042eca321f1b0f8752c2e961f4b0ec58212c189616e50ba28562c2d961dcb0a8d82f744a3e1e811ad785c842e11251f84008562414020ac10b8487aa45c3f0cad05f84d87e2eca09f91d0fc20044ace201e990fc20042eca17cb04158762c10961d4b0fc585b94403f0b311fa785cc25fdf08010ac485d943fba17d304f4857a43bd2164f0ba7824042e02093d0b9e8973c2dca14e50e72827142e8a0cc51a17895bc2f961fcb06158762c2f16164b0ea587eac2c361ecb0f2d82cc412aa17dd05ee85b342d3a09a91c5582aca4adf15890be987ffc5d5e0b091ad78586c3c36151b0ec585e2c18960c6b05f585e6c1356086b0f4d87d2c411e0b3106388733416920ab90f68826a416460a3504198214c3d5935af8bee82f742d9a24e504aa82d2c2f16086a9757c56242e1238af0bee82f7449ca1ea906568752c472a1d8b0b654e2be2b1217d30fff8586c3c36151b0ec585e2c1896094b0b6582eac1336)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fa73aa4c5fb4465155498ac485cc4166215912608565263eca1fdd0be999124fa120bf9352485f0c10461f330ed798c84ac93252b12a68d5b42da20c55179d5a926f89271090a8d8293418965e91049f5f126100264093624dabc43d021f8b3f449b882c8930bc3043f9a124b0930a4d059f5a126c3126d9133c49fe242f964f8922445fe2693127d89062d93e2618aa1d8b0b3587ed2cf131fdd0b0d8246c3b16084b0ac5825aca713298f0fda821543d797d8984009262418b6165b0ec58212c3e561fab0b3587e2c9d121e80a4c4c56242fa624351453586262e363aa73f44c212c4f555e898ac48e9a42fa54e898400856242eca1fdd0be987ed42f6a08350f908576413ca16fd05ee85f743d7a171b1d538212c12aa165b1d345122610021fdd0be5820ac3b16084b0f95859ac3f16171b0f409b6443f6a17b5041a87c84e9614709921a9ac242fb95b098f2a87ed2d6132435184a82f72e6131fdd36c897642c6131ebd0f2a87a02fa137e090ac587e2c3b16084b0ea58586c2cb6710937109c5c44869490994e385b8ae21315890be987874123a09dcbf04c20042eca6a093d04990243d026af10f6285dfaf41317652d04c7b142dfd6a09856995bc4c81242092a0485cc284130b4b0bc5823acc6424c0985c883154f881540985c898c82c8136ff135389b6443a36171b0ec58212c2c36082b0b2d890d465fe17dcb7f8c20042b1217d32ef887874123a09dd048d8546c10960c4b04b587d2c3f6a08c10b98577c6100217650fee8279492423ee50ea585d2ca22217b50ec58212c3caa16c10e8d822ac3d7a1f030aec53bc63a96312b26a055bc610021e8121788267c173e6af1b0b8913443b161d1b062d9eac285e31fdd0be9971c4d4e261710be18208c184671710ea582d2c2e961f4b0ec585e2c10960c4b0f2585f2c135608eb04b58546c96e216b50526874fc10a27c40a5b8c76d4149a15890e9f9a5c4169214d10ac4884542fba0bdd0fba87aa411421ed90b5c5a5c63f22159d057a5c5c6149a51210e9f585c62b126d910e8d85c6c6b761d8b04258752c2c36165b0b98890d44c9d6a718ac485f4c3c3a091d0fdf82774b4426d90ae38c20042b1217d322688762c17561d1b062d82934af627ab10f0e82474127e09dd048d8913410960b2104b585ed2af6308010bb287f742fa617c30fe18308c3e6608570edb831fc3a7e66b10fda85ed43f2a0b210f9087afc12f209ed0ed78558c2a8a0b450b628b7b44e620c1f05fb8e4b42dc63c5311e359ac62eca09e51f725eac610021fdd121a924847dca174b288885ed410961f21041a822ace9631ebd0b7e85762c96315890bb287d942fa61d490512858943c4a09250a8b820dc146e088f0e8f87a7c2b3e1d9f062f8297c2f120c490b19854ccd7220b750aa282794168a1ec50b62823143dde095f0a7b829bc3d16649105268313481a270d133e882a7c98626d910e8d8762c3d56169b2f28518c63eca0ae91de3934846bee21350be38209c2eb61cdb0f1d826ecf7c14c318400960c43d0216552888876442e615831840082804a4a244d104578762c18361d1b044d8266c87a21e19052a91f42cfa30c1d302851f4610021fb52888875ac1662164b0e90832ac2bb143d18fee87ffc3d7a0835042c85ed43cd6096b0eb585e2c1096164b0665877ac10360b9b0ba58246c195634750e8985f7417ba15d9043182e7411ba0c190ab18220c2bc61f2d04538329ccc42175b046d85e542f8e162723085134610021d4b0b359a34616620b210bda5c3463eca0bf93328822ba81a31fdd0ac582e2c14961d8b0bc58592c2cd61feb0b0d8286c3e3617dd05ee9b644173a1fb50bda829543d7a17d512475d546143a7e51147a82d6c29b61edb0bad8736c13b60ba70f338289c98c17e51af3095982bca31fdd0fff82764b7821d7d059159946100252510f40970443b2209ab1f1085cc2a4a317990e6882cc458561678ae28c2004db220c4d0e8d87c6c3b16164b0ea587aac14960b312e0896e42a0a309ed3028d1284b1c215e33888884d2df230a67385085d6c3aa631a4b3c8ca96c170d47918f6d8940487c15b918e6887a02d7234d91044f52e46db221fb4b9c8c27b44e622ded184498484174d5d91978787af2db2356110fee536462eca1f65042685514168a1ec50b62823143dde095f0a7b829bc3d166491374857a463e965120b748df444a2414e918ec487d942ea616090bf68774c174e1fa7063385d6c39b609db0b5d87a1c15763251054487c5416e252c0b248c2db43eda0a9f2c48c5d4c2c1214f13848c774ca1230ba7063385d6c13b616bb055d8fa9a9e230b391df65dc46153a09ccab88c7f742b160a4b0ec58592c2cd61f1b218887af43c862f4ea188c290c49cd7d118fee8752c2e9651110ec58212c10aa158b0e8d825ac3d7a0a4314c75c446665637caa888c7f743a96174b0ec58212c3a36096b0fda958463c860a430f5e518463fba083d0f0c828643d7a0a6f0501825f43e4616930601570462c321d91065c530463da20b48ba08c2a9c39b61f7b049c8306415715811845382a9c2eb61cdb0be387decbfc1401186009bf843b115fe1926a94782dfc32f8f0658822c417a217d11f2287502f7c30c010ec48be3c6c6a0cb1045890c842f9143e185ad8536c2eb61cdb04538799c426955e1b9d08cf642eb60a67109a82a9c39b61f7b28f0cd66499420938a0f0c229ccdc17ee186008755415327561063a5db8618022ffd041e59b862bc65ca10ef15eb861802083d045382a9c2eb61cdb05ad85f1c3f0e1e750b3a8755416aa097d059a8750289c315e316c08778ab1c355610fe95a386eec248e18ef18229c154e2de90bad8736c4e9e0a670fd393182eec33a910f918328cdd8215e2bdb0c20f42bc61de30f418f5eae6c30c01061087dc42e09436185a087502fac30c011acc824e4113275618bd087502aac317c7041385d6c39b608a705d38799ce2c315e30ef182f4c3ba67e618fb98a442bcc30c010be38209c59323518ab30c300488c2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3a67046d85d9ccaf158f98fb287f4c2a860b5333708229c2d4e175b0b6d8299c16ce0987063987994caf21f14bdbcc5aec9e72175b0aa190782e6f31f4304be9aae42f8e09a50bad87c542ace16652abcd1ae42f9165798ec487d943bca1ea50a8585b742f91717984008562c17561e810bcc825e2bcf316bb0edd85d6c13b608a70ab38259ca282260ead3cc76243eca08a7065385d6c11b616bb0e7d857ec2f920b390ad287ee2a8f309a528a0591e62b4a0878a23cc7bd4131978798a7887d943d161e93060e854b4118e0cc7056385b1c2eb608db0b6d8276c2ff61f3b0bd3825ec3c0e0a890ae982664190a0b8505025f6e61516088b06395b6e63eca1f15044285614140965b984d18558c2af217e6acdcc20f43fa61f2306518a76aa3731d890b5d85fec120e17c90602903029d731fd3063985e4c3ca609d2a35cc328c19260c5d0b795aae6dd825420a55ccc944111172b98fe9821ec14ce1e690b6e831cab973083d0fe9825f4a8422d5b0413592e6150e09870bad85b6c2f8e16a7269c5c2e63af6150710c782112817308b1065882f4414a21d40a79cc5aec1376175b0e6d8229c104e4d38ad9cc20f416b61edb0bad8276c114e0a2704be87d0c3e461de2a69cc20f4cdc21f4304be594e62eb64e20a29cd1e448c6179398fb2938e43d1651391a5482ffaa2737a090bb287b14147e1e770e6796ea29c7308010ac485d948ab20a810b4082ac42d6209b10a73830dc156e09b7043b831dc16021f891aca87d5c13ca6fd8a21cc5d942a8a1ec536ac879da90737e21054e87e544cc21e1aa01cc752c2c362f9f0b985bf66efb234a90f3b5df662eca1f650fee83094bab208cd0a7287394168a17d73b6c8790c14aa51110fda82cc42cd61e6b0eb58762c2f16164b0555826ac3bd60cab05e6878643efa0ab90aec829e42a7176d9ac6c82f743cba17ed0ba9858243ba60ba70bad82d1c3d8e1f4d0f365f3663fba17d3218885574b64174d98bf685d4c2c12156d3c6ccf2ec3ba558d98fee8586c1236151b0ec58212c1896094b05d58746c1156096b0fa59b6443d7a73090b9882cc42f6a15d10f818740c3cf21f390aec575663e6e6d598bb282d14118a17d7334c8775a8ab308010fee9d964192a0a95046f85b7c2fbe41598eda859ac3b160c5b121a8fb92ecb308010ac485d943eca1fdd284c827a43bd209e7056b8323c3f1e084f0b278793c2e9e1f4f0480824f491320ad30aa28279439ca0b450b62823142e1e15770e8799a64171e41990ac7956642c36151b0ec58312c2f961f4b0b9882cc42f220b493acc85b4417f2090ebaccc2934d4d155998fff85f7417ba169d146f8762c3d56169b28ccc2c8c157161998fd18beda83337e21294c8786c4af6178b1c3382e6cb1316699860e962428d33175b04ed85aec15763251394cc582415115299bf1082a743f2a1e1b0a8d85e2c18960ccb0ef587d2c2f9a3fb504b8562662fa616730e89522662eca1ec50e67542669e320be30abf873fcf8915f198fb28309413a54f198fee85f4cb8d217e30ff18204c16661557053b8597c3afe0aff0b1e874f418661e33108a9c084ca3155198be29ce42ca3308010bb28203c2a8a0b450f62823143c3e0bff0e7795fa42c420a0104008fb94ffd248e92a0c85f743c36151b0bc58312c10d61deb0fa58fed42e620b31233482c84aad154198600832743d3a1dbf060e8b3943d2676a10ea08cfecef522326bff4c2aa44e5217ed0ba985824e12157e9840085624f3d24b691f728959c3d0216552f349b7a495d20b4928b485f2adbd31e1b0a8d85e2c18961deb0fa59f9a2f3d308010600876fc183a2ce50f49853c467f60ba7063385d6c13b625670b5d82aec3d02325105a0881b415114ae98ac485f7417ba1d5d0bae826a416621d4b05a58762c2f160c6b040d828d4173a16550eda523a61002158905a485f2c3f9637f50ec585e2c15a20b210a908586c2fd60a1b04d68237417b94b69bf108c2a4f0515369840185b52c6d31cdb0fd350da617aa175d0eda8aa3c13b94d698fea82f5411b9556984aa876d2cad308010ac582fac3d0215f10fea826b2e2d367c90fb2545a63b161d4b0af59f9a6c4d21730af34c56443d3a1e710b98857345e520b4aa334c5624145208290ee65a9a62fda58e131a49be44426962698400859543e820bccae34d6524c3525ba8a634c562c3f161d8b04258586c2cb617dd2f4482f7290d317dd05ee856242fa6155d0eae8dc52bf5329a51aa75bea617a6092d3bd4c5e9caf5308db066359ea62b120a290b14826e2b753080132049e6a4d4e271090b0d8246c2a361d8b04258312c2b16096b0fa59a3443d0179a9b62482002b353684935389c4242c36308f33c4586a63eca1fdd0be982f0c2f861fc304118308c3e6608570edb82e7c18fe7029215482fe4ac921daea154c2004d05268a90b0d8762c2b1617cb0f4085624489a4d29140d5a2a6100215890bb29f8a4695216ff1ab6876bcaa524d2905a485f2c3f961d8b0bc58752c2cd6154b1ded85cc42ba20b210eda87dd413ca17dca694da5c43f223120aa94c5624135209dd054e8558c3d7e15e31aca8551417ee0c1d22505f8a6f412176505988752c16961d8b0bc5823acd2e250210ed78558c2bc608a7055385d6c39b617c7053387e9cc85216c505fb590a63eca0c253aa45e0a63f2a7710ac14c2864764d682985c88c484981170298e9f91f24979160298ab18c3d2805308010ea5859ac2e6208c10eda5df26107a08030f6a59f26184a67d0a3e4c58643b22173119a685ae2979308010fb29072417f21daf32e487a042f321cd104bc8b0ac166165c98ac48562c3f161d8b04258752c105617311ff282cc2839317652d04820042eca1f652e6487a042b161d8b0f558d6544ace0bf70572830941572262b0bf69a382b9931d890bb287d942a8a14e505a285b14118a5251060f82fdc3ede1daf05328558c2bc608a70b5385d6c2db616bb0e7d877ec130e32510f8a85a943d4a1d39197d58d26114e0aa70bad8736c14ce) (ReplayFast.packedGroup 6 0xba72bca8224c17a571d5864e874b2a3ab72653eaa9ab542eca2a330ef18578cdeaa175b05d382f4c3d2608c50bb75ab563b121fd33d5085494164a2c2ca16ac5d9410a251210ea582d2c3b16178b05d5826ac29ca1ce51b33826e42c3216d91ab6875e281ab1d0919e95fd5667a62ab312fe5bd56107a1ec70be38c2242f4e08db066394d54107a15fd0efe8efcaa6ab097d0f418260c74597d558ec485d943fa66b950b0e82c74113a1597055b87a7c29be09b3051785da49caa086139b28a8ccc4aa5f94a72ad6954e6ca37c70efb82bb4422a6940ad2ac5d9413f25055312a83134f729625586008a8cc3bc615e30f919a7942f8e175b05bd8591c174e093910e585f0429aa0bf4a82ac54fc109a7b95151997e563bc657950bad85f1c7ae55795841e82dec164e3e72bdcacdf1cbdca1df6b5cad745410c26e651be38b914952a15890bb285f4cfd2a5b15051285894124a605122508227c3bc609f904289448412466fa0bf4ac20042b1216b10f58830dc3eae6051057682cdc2e122595289052a56100215890bb282204162217110f8882244122e1601302891284189a0c970ef1854c413f2092305a585e2c2a5609ab04759dc842d7208a51df587462ce2b09f904f29c082f62b0a9b04a156c56f542171f04cf873dc189a0aed218ac8454f4817d1584e88abf2ba2b7aa1040085d94144a0917061b8323c2e3e099f05cf8597c3b9e176928b283134e6ca08a504fc8a8cc3bc615e304918268cbfca0b610b3087a042b161f8b0ec58212c3d5616ab2c0a82dec11f6175b0b6d85f1c10ce3830ac0ac78e412721d99060c826e4157217913510854e2bfcb0c01041e93b94193e1f232f72873dcd3ca17c70fe385d6c11b6173b05bd82e9c3af61e39049c8774c439615830fe08260444b61f8519715a796107a383104be8219c2b0616db047d878e2bdcb0aed108a9c0829dcb08511b3394484cb921d4b05a587d2c3b16178b06258792c2f961d1b062d826ac2a3664e524c482bb439ed64e58400830043fba366704dc8306412321519049c87a046ada1ebd047d8588414b20835045085b6c3a8209f1065d823c444b57365841e8912c17a61dd3353285f1c2eb60b7b0453878e412721de30af18560c2e3216a31e6588c02a2cb4e650b3787a4ca3c23dab05e95b9963b9e7aa0a732c5f1cb1c2175b0b3782e9c75f97a65861087f043c596a65bdb088ed454e9726585ad87b6c2eb609db045382e9c144e3faca632caf643fa57465860087624176208d71fe682f5ab0cb0c4d2dd45a1963b121fd3058e87c742ede1e9337d45fe96107a1fd305118287c15c61753055398da43ba57ba593988578ab74b1e9305e98ef34190973a58426894aaa74b151b24c458e963fa61de30af1880ec7b016da584ed82c1a9b4b16bb04dd876ec2eb61cdb04ed8229c104e096711075c69629b638fb14fb58696180226d10ec45fa963dda32aaaf52c7e34b3516ea584b09cb029d4b08e10ebb5da962b821d40ab52c56242eca1fff0be582eac13360b490fd19d082a54b088904c282212854b1fd32452831cc194e0ca3046d8791c3be964a58ac4826a411b978a58f318bf1ab14b0a39048282112914b44e10fe95c29687c225f73b9285d6c3c7608a73df089e6c426977258b5d8299cf7c274c1109a5ec962b820998ad92c5aec3d7609bb0bad8236c39b608a70bb38209c611a09e2a692cf06413c575258fb28328ca8f165258fb28269419260884ac92c5cec1176175b0e6d85f1c14ce0aa72f628883abc4b0c0105b8822142e0a088919d3822643f3a1d4106548268488f172258fb28c94474ce356b0f52856b43b5a158d044487dc49d8964258bad8736c16f614db1be3878e2904b5ec52af05c096bc0a4c052f628883c14ce348f35025bf163b121f650f8a829143d4a3840a3e2c7d943d161ec304e95af163fba1643062187af2a78b0909183058f16107a480504be8329c3ffa2d4ca6e2c7d9460563d6aaae2c591cc20a1e46a2e2c76243fa6090b0b3482d92938b1d890e9487542a38b1edb1f0a8276c144e5ec5841e82d0c80094ec5860087624104e0a270e6d8276c13761edb0ea0820c42f9152c58600876243eca083d0fe98229c194e16a70bad8236c2db60b5b0eed85aec39f609470be38299c2bf609870ea085f2416723e0125a28298c3cc6097d063987c645b554b45860087d943fa65545050a877943b4a0c73395c85b74cd8155458ec487d94107a0bb90f8c8b75412fa08b50ac6859a42f520c690f8a87f643f414e458600876243eca15632e228229c2eb60b5b0b5d877ec3a8217c90418825645af55c458f7182d0c589d4c45bfc29f014900a09e30ef185d6c104e15630661827ec39b66ec10b7d93c42ff0b0c010fb2820f43fa608a7065385d6c11b60b5b0b5d873ec3bf609470be38299c16ce17bb0afd8761c3c8e1d673a8299c14890a15632542821e42e321f1916ea8750412fa3cff057c82d0c17ca156538e0831cc101a16f324e0828b43da94a858ec487d943fa61de50ad2876942f920c73395c85b742a160c6d0ac6512161802083d0fe982ce4b4f23bed0bdc831cc2e321f190f3185b743a82097d045a85632ce0b0c01398282ce4b4f217b904188e06ae60b0c010ec487d9418620a310ea085f242e326478ba82c30043eca1fe5050a87ee410f20b390b8c8b7542ac63e4eb082c5d6c11b60ca73e02578162f8e0827051385d6c39b609db0f1d826ec3db66804b502c799c12ce1cdb04ed8536c3b766804be02c5f1c14ce3e01240253016114e1ea70bad8276c16b616bb0a9d9a0164bee4010a402c20f413c61de30641900161986097cbffcc5f1c104e0a270bad8736c13b61e3b04dd87b6c4bee7be0b5fcc3084ef914bf98fb29f6e43fa553f9864987c12c7f315c1054250fe63b121f65041e992e4e6f21d890fb2820f43fa666e138508229c194e0aa70bad8236c39b617c70eb387e9c12fa169304e98554c18e609a5235c94b043e294af98fb2820f419461f233760963e4b372097d0f328554c3f8e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x965063985f2410ba7f1d8bb89e072be3b0c010fb28779471b61d4104e082a243b121f650fe9933b4101216090e9c85f2429b20ba53d90831ca9a3b17650417827dc3e9a32511ab5944749dda08c50eb75c4762c1270b8a88ec30043eca1fd30f8a95074843a1d4104e085704151208090b0482d94140a16b304a985c142f2615d2a10ec300414121ea10b36825b42ea645c4aa0ec5d943eca0a653ce65e07618022edb06545a0763eca1fd32f7685f1c3f8e08270613963842eb608db0e6d85b6c150e08a704d382e9c190e09c704dd8799c3e8e0bd30ee98b7b413ee1f4d19288d9accbdb09530ba98abac2f2614f30fb987c542dc6156305b28202471515eedad668e2b4c6d94eed8ec487d943fa61de50f5282694f6da17c9063982024455152ed8bce8224ca64142ed8ec487d943aca1e65161d533b63b121f650fe9983b43bca156504b2831cc2f92089305518ac32c1db1d890fb287f4c3e2a15a50ed285f2461760c72b3b6cdbac15e21d2cbdb6c76243eca1fd30f8a87a94134a328eb1b6c5d94181a6c8d2136827dc2aee0af70f7b82ddc5466308905d385d6c2bf20a67212685b8c12467e6d842894484490e320d0ea582d2c9c5a65c90ec585e2c17560b6b0e8d823ac2aea46cca136c5d9464a263493696947546112238519e982e9c2f4e1fa70bad8236c39b617fb05338281c3d0e61cd12e59b6b4f75a73ad0b0791eb6118a1d0ebdd6c20043fba0c950b4a8dd22e75b63ad2ed687f3ac75b17652ed6823142add5dadbd969e6b2db5b1f650f498cf6c29e266990ef28d3aaf35b17650fee85f4c16621d4b05a585d2c3b16178b04258562c17560b6b0e8d8316c11d608ab0aba922b42d9e085123668248c3a4615230b7182acc3d7a09a30f868223418ca1d793a6c83164139d48ad8bb287f74db226b2d042891b3429ca1ce50a9199944ae5b1ebd045c87e642bb17b2da71685b3cd65b176512438248c2dc61f0d04469d364168a1f2eb696c5d7c105e0b8f0f1f85d942bf2512d0ef18578c124609a3216a544b6af9a722d11948fb24c39a1eaf2716dce943a960b4b0ec585e2c2f960b6b0475855d4f319722d8600820f414ce16670f3385d6c11b61cdb0b9d82e9c138e17471ab582f4c3ba61f4d0ea9825f42bfa16e30ab18e2a43d5e0aa121b08d5b2af9b176505988752c16961d8b0bc58562c17560b6b0e8d8316c11d615752ce68299c2eb60ba70ee985d4cf39b0b450bf75673646523ec90428907343d5e61cd8ab192422839b46cd049185b8c13461f0d044689604e9b217eea366c2bd45e9a6e4cad66c2d6c29b6175b0e6d82e9c3cce2328a166c7b0c181a6c8d107496334104e2ded0e6d827dc13765a8cac66ce2b4e19a50cd04fb5c33664a24a8ca866c56242eca2a3318449f234174e1577057b87bdc2eb61dfb0533909342dc609232d1a8949c2eee1ef939d28752c16961d8b0bc58562c2f960bab05b58746c18b608eb0aba9e634d2e20b49043282144dc9b08010fee85f4c39ea0af5062a82154133a1e810f5e82acc14b21da30ebc509362eca1fdd041e85f4c3fa609a30f318558c14c60c730bbb825f414e61ef939d2855f43a960b4b0ba58762c2f16084b0ac585f2c17560b6b0e8d8226c18b608eb04b5855d43d7a0ab306329e6343af215030f8185c0c42ba0bb4bcc6c56246ada16d1062a82e441692159d0a7a506361802083d0f1c824e42ab20959161a55a36a5ea7934b346c2f4c3ba60b8311ba56a3664a237c7158152a366f8e356b1f6485cec70527548be46cdf1c64a22dd2b646c2934cdc251d52c7098d2413ed448d84008562411020c810e8882c442e221f110448855242e2e17970e8082e24109242f50f619743416da1f6d057685a5c39ce2ce516f68df1c72595d0d8fee85f4c4b967bf5064b854c43a960b4b0ba587d2c3b16178b04258312c2d960c6b062d826ac10361dcb04b58546c486a17dd05ee910349eea169d0559829342aba6a690e7388e542d9a740d8eda87ed412060a34a206c5f4c173a157304b99dc82901b16a3060087624149a7b79337096bd4988a47910aa8825442f9224b529625efd62fa60b750a988752c3e961d8b062582eac18b6151b121a9f8842fba0bdd0b4b8267415661df30af9855e413da27310bf38b3945bda1563184485b8c174e5a350bad877ec724d7af58f269c092b5eb0a4d26228554412a24e44a97ac5534fff270a4a17ac5d943bce65750fb6933d6a9ea15f9307a553d6153a1f950a7a87dac11d61d8b0bc58746c3cd64b90b07adead4486a47750a9857dd63f6a0a55398453dd62fa617dd05ee85a747f5147758bb287ffc16961f4b288885e2c18960a5504d587a6c2a3617dd0b4e82c8c39ca7720b2bac5a5c13da1765041e92ad43e86154304be85f1c104e175b0e6d8231c114e0ba70f3398ed42bf27ab5121a83034d0ea17650e9887d2ca22216c504628312c2f2a1ce7040b8546c3d2614f138ea85f72d0eb17d30fe985db43a621d4b0fa58762c18960c1b0a8d96ed418e61ef30559823746a215bb58bb28224c2ba6175305a28285ac76b0c9705268ac9c3a621d4b05a58762c2f160bab062d826acfd6a09a337608558c49d6089320dac5d4c2ba57eb58bb285f4c13c65cb9049187bcc15660aa53b905ead618b61d8b0ea5854c2956b51d51672829342eca0c971aca8739c67a615f90e988752c16961d8b0bc582eac3a360c5b047585d943fba17d315198b7b461120ba70bad877ec9a6a16e304918e49c15ea1cf50bf38267410aa0ab30f5e831943b461578a69ac268c111a15630f869d36449d5793592fb924d42ec65a34a49ac30047b2232ad1f0985b8c174e69e50bad8299c77560a991e65875028c6b15cf0570853dab46b0c01041e87f4cdfaa59d50bad85f1c7c2617a704338236c2db61e7b066385c9c11f6093928f082ff43d4615990449873cc3f820c210e965bf5618021fd3122582a8c3ba63e130be387f1c104e175b046d8736c16f637b30aa38291c3cce1e390bd0856843aea0c73060587632b3ab) (ReplayFast.packedGroup 6 0x342b1e7058e8e2b121f650be987f4c2c4a092530d187a4c11260c730aa9879946d1e175b05d3827b43ba561a3a751878e411f616db04339ea8a9d47253b3d7a96a8ccd47175b05d39ea8e2ea609d2ad51c2d6c2f8e37c72151853daa5470a4d10358227a8547083d0fe994f0c12fa0a932f9187e9c10ce1cdb0b6d82a9c11f61e39051c8326417fa50231ec085b8abe4717650fe98c02413a672c30aa9831cc2e4652230f1c82dec2ef61f7b0bad8236c39b60b5b0eed85aec2c4e1d6705538883c2dc60a4d0ab182a343e1a089f045787be49c460c03060c881aa9c470c010ec487d94185a0ad50b7987504174a1fa10f0485f22a4470c010fb29408c14720b7b0bbd85d6c11b616270eb38300c185a24ff0b7982a843bca2c1aa811c30042eca1f65060c82a6413f2206b044f829342f3a220f1cca98f14114e0aa10ef28f06aa787176505a99370c13a61e930662829ba9b870c0105d38219c2eb616db05ad8789c11f653c10f1c828e4116a76a4a0e1c300416f6177b047d85d6c11b616db05ad8281c10ce1d4104e982bc4707572c38fb2820f43fa60bd320618274c1472155305a985dec18e6097d046d826942e4616270eb38300c185a3f4ca061c20f43d260c9937a1c9eb413a54f438fb28796414ca08f8b3a1c752c3e961d8b062585f2c18b6151b243454d0e88823089043385b6c11f6654304309a3f2ea8717512aa1c73c419516543849c878e4a3c276e10bb282bb43eee1d45047b5850e15da09f6a0a1c20f416f60ba7049c82f4c3ba61ffd1f885990e3a121f6d0e769b10cd4871f650f458f8042f7e1e6717f69f10e39b614db1be35b10e3eca7d0305ba9210c2f7e4443a1fe9e10ef7fa45fd050a9fff2908746032fc19410e144e3d652021c276cff071edb1be357e0ef2061f651be3827843fc20b5b0fad8536c15b6175b046d8736c2db6173b060385c1c150e0b270453831ec2ece09bb0f338201c64a260830b779ea0c830664830f8a5060e3eca1fd30ef2856943b4a61a50639873743cc66602bd41c5d943eca64830f8a9b80c2c120a890bb89869498ca1cdd0f3485b8c151a1de2b241c5d943eca1d450a8f858242cca0a890bb898692c1071f65041e853c467b60a890ef285824140a1705044282c641932159304be87a8cd68153038b719fd0414c62300be81d340c3c7e6c8d0bdf5340ef20637c721fe832fc8a070a4d23c85e40e2eca3d6519e98a26cc282271b28f0878e42dde76e13701c75142a3d4e0385b0859843d015603a1fe9e80acc073db5148d5180e87fa40d4bd01deff48bf95a039be38cb443ccd4a03860e90352e40709ed28ea8b394ad1942038aa6914e2f80717c72e01cb2ec2ba56c0396f68c222980717ed1ab55d00ea5da5ebcaa01c5d4c3c8964038bf68ef1c6ad578038aa983112b0071f6505d387e9c2eb61cdb0b5d87a1c48cd7ffd8fb287f9464a23a671c565dff6107a0bd30ee985a4c7e217bfd8b9d82aec2eb609db0be38299c18ce2328a1fecdf1c16b614db0f6d85d6c39b609db04538a3ea8bfb3ec90f448282450522d2911945c7f6180209c10ae082a242e0a160905025bbf63eca14f10f5298bf4c27a17c7041385d6c39b6173b0543826ec67b562fd8ec48b7b4470a38ad152882a2299fb1f651d33984f4611238ad0fd38c9446ab568fd860085d943eca1f6d0576904f42b0217810f4b82b9ce77a0ad92d3e984f42f8e1fc704138309c2eb608db0e6d85b6c17b6173b060382a1c174e15070f338201cecfa6fbd050a82ba42a2225230f49853c4110a345b05025b9f62ea6160905225d9f63eca1de50ff294974993a519cad3ec5d943eca2ded18448cf4c470a0ba70fd38219c2eb61cdb0b6d85fec120e1e870fed8544415d26fbd0ef28948c29e23fcd05448261414096fbd8bb287d943e2a47bd05a28585a8f7b17530b04829141512150506025cef617ce1ec316f68c22467a6634911c282e9c2f4e175b046d85fec120e1ec70f138299c16ce0a070eb39dcf49d7a62bcaf5ec31ccdd7b09533c5253af63eca17530b0482914bf520c050eec87a4c29e20a85050a82a22c57b17650fb2820f43fa61617050287514182e14f11fe696e94ca4a0a150eec8326418e60a8904be8254c18c63db5043687e0aee7b17650fb2877943fca493d0fb2820f43fa617530b048799415120c730a788224c180a164505ac825f42e4616e30b7987f344951493d8b0b828147f9a2352b09eca0541079413dbbae857dc157e763d3d1e830baec7b1ec316f68b394715a7c8cbd1ec5d943eca0ad9221e82314168a0b6f0ff787a4c2ea616092cee8574c3fca1665326e510f6107a5ddd0fa18550c12fa17c70fe38209c144e3d650bad8236c39b609db0b9d82eec150e15670ebd82fec2ece09bb0b7d8799c3db63251324e577765bda308919e998d24174e175b05339b234c39959dd8ba985824d5ba0ba70fd38319c2eb61cdb04ed85aec2ff609070f4382aec64a20a4519ed83012d5bb083d0ae98774c1526154304be87f1c7aca08db0ebd8541c431e1e44b26ec7624174e0c670bad8276c2d760abb0be485dc4151140dd840085cc416621cd127aec76443d01775d841e90b34d03a1f430aa1825f42f8e1fc704138309c144e175b046d8736c2db609db0b9d82eec180e0a8704d382e9c2ace0c7b0ebd82fec2a0e0c870aa38271c2ece09bb0b7d8291c3cce08070fa387b6c9a3a585d262e82ddaa4bb1f650fe9879942ea60c7304498574a98bb17651a5d82d143d2641b5047b5e17615a208dcac2ec7d9464a23d65324e8863cd73a1de519ed83014ef3a4f9db88e94672ef3b176519ed830143d9e711d2dcec7514139d6b9d8bb287d943e2a4c9d0602916743d9e1d4504e785d4c2c121644aacec2cc42da23734a2cec7624c33a17c90bb882a242c12519dae4e85d92c33b0c010ec487d943fa61d650404859a414d20c7305448224ca5da08f10eba875043d423e8904718758c13195c9d85a28231418dd4c9d8f49853c4db7215d2b24ec76243eca1fd32f8e87c542aca)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15210af88e554dc1608dcad25c200416625d8b0b985c92e10021f650b84829c43d02684b05ee8546c18961f4b059887344115e173925c55a12e3fba4d690eda82954399a1ebd0f018540c135a785d04505de2e3eca096b042585d2c2e7240dd045792e2e149a66e10f2c829942ac6653904535762e2a424f5cb6c5c2004ce161fb50e8d859543b1644d10f405662e2b160b8b0ec585e2c3a9609cb049587aac2cd61feb0b0d85a6c2a961ecb0b9585eac2b3617dd05ee9d22c173a448b0fda85ed42d9a44d1170f85c22e9170b753f109c5cc153d448b840087f743ffe0b9d059897c2c12061e0d059085964c3315f0b8fff876d480520a550e8c94662ce1708010fee87ed42f6a1655052a87a04106a1ebcb185c7bbc3cb27752be85c562c17160a4b2b888762c2f16164b0b358586c14361f1b0fda82f7410aa7309046e5042e2a9a7ff92f625782e16b2097cb705c580c5a814e0b8bae8f5d2ec177b2506005582e192643c0b305c75f416fa38673ff982732d41709cb0ee58762c10960c5b048d890d44e7d5c0b8be5830ac3b16164b0b0d8796c486a0bdcbc05d3ae412f9580b841e82ff43b721ea2b805c55642cc60a39100d93882ffe715d53a2057fce16f62ab50fbd53fcecdc255f304538274c2eb60c93118756fce6b2a17652a1985794f48153f38bb287a3c13be17cf0afc96ea2dbe71fd3063985e74854955f385d387e9c8be7175b0e6d8299c154e48a4a4f9c27b44e627ba505e98778c174e0ca30bad93bce3fa61ec705338b5ac18e546f38bd38af3415095af38fee85f4ce9e60abd059985ccc3cae0877040787cfc3f1a7140ba79c20042eca15450b728539439ca5b7305128245c186e0c8f0b8f8267c173e0c9f0e7b87e34dc665ee523b9c5d843cc21e80adb9c30042eca083d38b982fa42fd21d773eb9c33142e8a16c505878783c3d261ec3051c823ec67fa16db043391f12e2e76eb30626820042b127be32739853dcf0654e738bb2833142e8a16c539398239c146e15370b5b9e902e4e7747334b1971cc112a0b1f3d20571cec8e615170f8b9e902e8e7158904a491232c8e708010ac485f4cb36644210f619d6cccc82092504478227c3dde0a6f10359dd4c44ea1e93060c876643cb21d590ea59070c115e1d8b049c8562c17567fd32450859e2eb6708010fee83254152a1d1f102a566cef5ea34bb04e787a4cb96609ed0ba99f00cc2795eb3848187af2dd6745332d5987e34113e093f0eaf8325cda815ab3b9598265cc66615f6b959d94ccb4667932b159c7d943d8608253901572ce1802083d279982654172a096f0aa287a4c3c9a09ed05e989cc4174e17a70bad8236c14ce0cc731d253cce3eca7af52a8c87b3ace671d8b042585f2c18b6091b24c452cce531e1ebcb999c21542a461cf4b199c2004196e1f8f046f9c4242c3617610f308f54aca6714e10e73514ce29c21f56bc99c200429c20bf70407855dc15ee1ef705b0859843d026e338ac587e2c3b16084b0b0d820ac2cb64988ad19c538429ed6a33846f960ca946717970ac485d942a921e5705ab8325c3e1632f6a619c7d94174a2b0caa19c30bc179e1ed72f725e0ce2bee4de2ac19c32dc3f1e1fbf04bf85dfce212388f049f5ff4e51fe0c00afe9ccbdcda816fd38f3b90c54141d77d38ac482924136e2c77059b5ef4e97a60a6732128799a97a71d890fb287f4c91a637c704f087f8416b61f5b0a6d82b6c3db6175b046d8736c2db609db041d82eec16f60a8704538541c1376080705138c944d9a61de50f328599418e617c9042e85dc419525cd3181185d42b9a70aa329815b34e3eca1f152c69876243eca1ea51c2096292b1a70c050b048211291a71e3905bd823ec2eb616db0b5d832ec64a215ed1f015dd4e180215890bb287d94107a17d32d899494c2c4a092531d18299c2cce1e670bad8236c39b60b7b045382e9c2a0e14db0ffd8209c3c720a39060c8570481861d41060282a842c8a084505a98299412fa08af05fe87be4a5461de2a929c5d943eca7b1327319878ccdc64b9322498265c196e1f8f046f9c4242c36151b04fc8762c1896158b0fa590374166209af0468829947d1e444104f69b04c2eb64142a5c9c20042b124a93054085a042d621eb104db821dc3c021f570b848272c2b960bcb0ec585e2c18961d1b0435855acf6261fdd273199b8c2afa6b130f5e82dd412aa1db5048187ed2952708010fee9ec4c9cc666e33a4983254152a0b17182a5d24eae26448d218a93c4a89271f650fe987c6411460a390fbd8736c154e16e30ab18798c56b64140a789dac4cee2709ed364655c4e2eca1e57338a8203af62709ed1e2956c4e183a4602b589c30043b121fd33e09878e416f6177b0fbd823ec2eb608db0e6d85b6c16b61ddb0b5d8589c3ace1e8705538219c13a60bd30aa9831cc2e4616e30ef187c34151a4e23060182a643a821fa10bc2878249b8a17c8be09d458cefc657e2b609c300413da366b0ba98b394174e08670bad85b6c2ff60907047d828e42b820c990ea08301415421644bbf1c307487f957e3840085624c7c67be38b5887ac43eae0b370b848965444e963e38bb29378cdbc61e57338a5b78e891a4314a6f1c2fdc101e1ce70f7b9178e44ea79e38ea587d2c3b160c4b0be58316ca74961e385b69180c15da0bf704078739c3eae15f7216659b8e107a42e30f1c82dec11f6175b0b6d85f1c10ce6f42a171d9a8c18021d890fb2820f43fa60b5b0b5d85fec120e17c70f13897dc12fa0b5323e285e9c10ce08db0b6d830ec2f761d67047d828e42b821d410f5082a843f06354f0b228318c3bca1fe50b32830143a0a0c73297685f241632085d11865a58ee2123e0b049f5c58e10967b14a8b1c20043fba0a95046f88952bcc71f6505328cc9a9cc70c010fb287f4c3d2608930549831cc2aa61e651b4785d6c17b6167b05bd82a1c174e1e39051c8774c4a7615c1060e85664df461d41048888c04e34a1f3135a0876e43e296fa38600820f43d420aa10f228541c3a0e08db0b6d87f1c124e) (ReplayFast.packedGroup 6 0x1d3f0bad87c2c149a08a70b7f87b0c2bc563fb84008b83410557dfb840085d942c420a0138fd87c2c2dfe1ec30fb2969ec142a17ed3ffe5c7ee2eca6e211f7285ce4e7761daf30bd8762c2f96179b24bd82d2c2e961f4b0bc58212c1896152b04d58206c10b6151b0bee82f74193a70fb247d821443d7216b904528746291f750fb0e9f5c3ee7a1a1764a87dc30042b120b4905ce82aa43aba15630526947146f8e1d413ebd8210c3d861fb50b7f82b343da6447b0b295f5ee3b124da50af18c9442f920ca73a08879443ae208db0f928b8d292f715890b98931ec5fc9617b8ea591344166222750421823443a7e156305268c13c783215e2ad3dc5bfc3d8617ed2b015c9ee2b124ae905a4589ee3eca73bb0ed78299488f60c1ea63dc2004166217310a6893d7288f717650fff8279439ca1d450fa28fb94df760943064d8db9415356fbb8400924843f6a0b4b0bc5854ac13561eb9055c823043a3173bb8bb29972481ba1d4b05a58762c2f16502104d58f432ab771d890bb287d942c5e15f93c9c8210cf412613d0f4583094104e1cdb04dd88454dc423ee5249085ed43a960b4b0fa58762c2f160c4b060d826ac2a360bdd0e7282d14183e70bb1d338599414ca17c90ed787f24a04170bb8400876243eca5c112c1487a043ede4d690f528d49aae7765c9332859cee10021f650fee85f4c3ffe16f90e8a82c542fca0c150f0a958ec117a0cbd0be187f0c18461f330459823fc3ff20bf90b17876bccb9247c9206e87a043a961cd10ec59c5e2ac771f650fff988ec3dd20a8f04c782d3c3ff25ba90f07588ee3eca419b0ffc82fe4afb6643b05128767cb7b5643ba56d94fcc422a7fdb04f382b5c191e084f0f2787d3c85b57fdba36d96ea43c5e1d2f0ee796b6aafb717d3065987e3c11be43eaadedc56242eca17d338ed858943c4a092504478747c2f120c490b19854cc115e15cf38689714413ca7d0b20685c76e95b653f3108a9db6c13ce0ad7042787d3cd9b576dba36d9eb6cb7521d2ea36dd6ea4145d7adbadd496b6e13ae0be7366d52b6e10021fdd064a82a5482b142db8bb294fcc13ca6cdb840087f74a1b609e90af48583cecb20843346dc57643e5636e504555436eccb65ba905bb85b3cab3a1d4b0fa58762c189617cb062d8546c2fda17dd05ee9262451be1fcf041782934e2b6613d31a48c224174e17a70bad8236c14ce0b670eb38ea32e2b71fd30be387f1c104e175b046d8736c2ace17670f339d00accb77dc12dd485d942d9e0b2f2ace8fb944ace0ac50fa28752c3e961ecf04e78762c189616090e8d8546c61ce6bc50bee82f743f9e6d8b0fda85ed4193a1e5d0526820bc2f2a09d50af6853c4151235a70b9d87cec11760cbb0bad8236c39b616db0f6385f1c16ce0cc70eb382a9c3a4e156d1d46874b429a61d930ee15066e2eca1f650fff857fc2cae1fb70ea787e7c10be1ddf05ef859fc3cfe14ff0ffb96ea4125e1df90bd79972481ba21150ea585d2c3e963ee50ec58212c18961d1b042d8546c2fba0bdd064e8a37c3cba15bf0af69846c3bfe0ac535e287d1429de1fb50bda8587c29e2179504ea858241512173b0f9d85d6c11b61ec70663855b43a5a1f93048987b4ac2375e1b2b0d9f86e59ca37c6af0dc20f41072174305618840aac3717ed3d015986e3ffe1d09320d87e7c3bbe167f218a5c86e12724ca10f1c5886e3fba61890fca8e19c3b6a1d7d2f595d06e2f960c5b23845906ecfd66feb380d90c543dbe1fdf2af55c06e144a1d9f052f967aa8037168f0aa78533cb3d56feb86278267c10fe157f39b559fae3eca17d30b7c87fe4fbd60cb30fc78237c3f7e43ebadd4830bafbd76deb108a9d6cadbd717652df985b142b9d55ebacf5828942e3e099f218a567ae180217650fb2820f43fa6736b0f7482fa42fd2081905478263c189e0a4f04a7903acc3561545066285d142d8a09c5042182c3c3e1e1e0f0567828e416f608fb0bad85b6c120e0a67043385d4c8f8a560b0622503aef6d6178ebfb5c2dec11f6175b0b6d8299c10ce676b8fe9827b457217b6bb65582b3c2eca15453eb95cdae2b1217650fb285f4cfb56161d0a8e874743b2e16b70fc78237c39be1fbf38848586c3c36091b0a8d8762c2f16084b06258562c3a361deb05cd825ac3e9621152c3582afc2a8a16e50ba285b14138a1fef061785dfc3d861e8b3ba98796481ba09aeac35c5d943eca670b04219a9c4d78a0c2f0bbf820943d164bab049f833142e8a0b6f0ff785d4c149a4ff2a5d5c5d943fba7829369083314b9557dabb45587a7c29be4314a6d5c20043fba4cab315587ed42f6a084b0bea87f543f16171b3184586ae100217653505827947ad25d2b0fda85ed4ce1616550e8d87a043b1617210b0d8acfc2e1162ab84158246c2cb64868ae55c75f4b1316cab84e285d929957166b04b58762c109617cb062d8246c90d168ab840087f74ce560c95054a8747c2dbe1db50b358762c18b624353ad959cae9a560a37218a5ecae2fba0bdd05ae9382a96571d1b0b8d8762c1096161b0b2d93dd2ba571f8b1080931a29a5715890bb285f4c862a16250f12824942a2e088f058f8567c2f120c490b19854cc13ca17650fb287f743ffe15450b72833142e8a16c504e287bbc2b9e095f0f4587b0cb3165bcb05ba9d22c2c361e1b048d8762c2f16084b04f58746c3bd6096b054d99e24f7960a9d0fca876d41206660b04a15ef2ec8e60a9eade5c227cab960a9f3185822bc81ba0b4b0fa585e2c1896081b0a8d96302ab9708010fee9032c13961dcb05e58762c10960c4b04a582cac17560c1b0e8d8266c2e96091b0ab599c2c166217dd05ee9d32c14020b210568876d411ba0a550a669a284cad174cb840087f743ffe1e810b2a876d412061e0d2d40859643f461e78a065c2004ef166d8b39a58762c3a96092b0f5585a6c166217312f8582c849eb9734b84008792c2d960b6b0b7582fac18361d1b04ba9c92cb496174b0fa58212c1896151b05ee9b92c3d020bf10b2a832b43b696e4b840087f742e42))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d890ad8876c4176209c933708229c194e0aa70bad8236c39b6090705338281c11764d37046b90cdc13ae17650aa287b14118a097705eb82874d1c143378fb287f142c220bed14d6534de2eca1f650fe985514138a0cc50ba2825dc17ae1fd73292831cc3cca15530522578ded5ae4ed6b71bc7d94a1ae7cd7211b85454902e5237391b9bb5c2cbe5d66b91bc323cbacd52378427875fcddad42378ec487d943fa643d7216b85c74113a084f0ebf9bb5ccc365de70fbf877dc2a7e1e8b052698f5cd5ae0b310468903742b5e15630af18fdd413195bd785ad96ce42eb60a6304538578ac7af5ed70b5f50f5e3b121f650fe9874942e4a0c8f0b2f9986cbbce1cf7064f82934ddae155f0f4593b5cd5ae169f2f6bc57b4a3a96ed7b9639871a9daf0b31046891b5c81ba0caea36bc558c39f22cfb0af15ab5e3a961f4b0ec58312c2a36273ea16bd035cb9ad7cd78bef92b6ab9af1fdd0be993d5c2fc608132eb382ffcd1ae7a4104075a35ee1ae4b69344b5c35eb6261dbea86bc7f74117a7286a06bc7f74deae0abd38635bd5e95b670c6a7abdb95cceae5d672b7359d5e2c9a51c526d289354b4ae158f3cf18fed4166246570abb9355cfd4a0b8ea6abc5624d4160a9d0bee8586c3b1617cb05a485aa42da217090487859c45c5658110e875b95edb2e6a570b089595e2c9a4da5232bcc944f4af0bed19c65695e972e5856b52bd178c2c9a51c5126a9b15c972e1ef72a2b85d92d8af17652c2b87bdca8af09c51195877b4197d78579e558229ab0af679133708229c194e0aa72c0885d6c11b61cdb0be3879ec3ef63599049c9fb84546a159905aa831d2972f5a41045382a9c2eb61cdb0be387decab816d97a2f19ba5c3a961f4b0ec58312c2f960c5b0a8d85f7417ba5e892eb395a5cf12e6697065f5ba5e1662173104c89ea5aad2f5d672d8b59a5eb6261e3ea34bd4f9c3ec97a97aeb3820043fba49210ec887a0492f64c7b0590820ac3b6a084b0bca85df472aa0a03300b5e25e149a6a6936d35a25e3e7e0a4d28e299b846f8e08a7055385d6c39b617c70fbd9578412721e393d8bddb845c155b17b7e99e904101e6d41298bc2934a38a66e1045382a9c2eb61cdb0e7d877ec2f8e1f7b24069385c3a961f4b0ec58312c2a3650510bee82f7451be09f6a70bc2cc42e6208d104c8820043fba1d3924bd931ec3b2240dd041587a042eee084b0b1082c84831a73c11caa893fc3b6a1559061e9805a902f1f65041287f14dfa56017a4bd85f2c3b161fab0b0d825542fba0c9d1eba87bccd7ce63e736a05af9e3eca63e7065f94f9e2fda4442b1f3d66e4149a7de7aae282032bbcf08010ac48d3ecf3ce79e305988fed4898d79e7840087f743d020b91062a85cc43b6a1fb50ea599d0c12061d8b0635828d2adcf08010fb287f743ffe09e90af4877a42e9e09010b80824f42e7a1ccf330d820943d86157728739c39cfc421f95048d9c58c3f6970e7ad8982e3aa1cf158f2fd382cc42e6215890bc89c69c16920a4d0b6894714cdc2090f1be38229c154e175b0e6d85f1c3ef6418caeb3c20042b1217650fb287f7415a61f0b37108fb94d50e74a704f4857a43bd2174f048085c04127a173d330d855dc3f8a5da705ba97e9c16621731046885ce4db4e179138d397b1416860cc305a487f1c104e0a4d0b688236c39b6090f05fd85bec2ac61d391aa9972e2bf4f1d4b05a587d2cce864ef10ec585e2c18960c6b04358546c146a17dd05ee876d451be0954aed3ccbdc2b1d6da7852694714cdc208a7055385d6c39b617c70bed87deca68d71a78ac485f4c2f961fcb06159702c3b16178b0b25826a43d56161b0aa585eac3cb617dd3e5382acc499a0973055c5f29e2fa60b5d0ef9857cc5f6d74a7840087f742fa672c70aa29871c2fc61fe30409858f418661e3338e38210cea4e0b310b98925ec3b2217cb0fe587a043b16178b059082b442a42161b0bf58286c135a64a505ee5d49e10020c010bb28752c16961f4b0ec585e2c189617cb0555831ac2dd6152b04d587a6c2a3617dd05ee87394138a1f4505628203c3c3e1cef301387a04168258270f9f9c9ec3d3a1dbf3de9875648a061d40ac13c562418aa159d0eda91a04169160278400856242c420a010e8c98f1c96d2206b0ace876fc2a720b493de98734486d21d992b5258f1e2b121fff0f9f82c8ccf520b49055489ca4149a160928e2964949b4a37c7255c5c71e924264c70f695871ed78a5687249087ed489a2174b0fa58762c10960c4b0bcd8216c2a3642c705ee5cb1e3fba1d3d061e9651a858f17650fee85f4c3d7a4dab0e7e9861c3da564c794048216a898f0b210a68876d4169227eb201c5c31e3eca1d0b0a8a87a2c7c026e211f728299c3cce175b0e6d82f6c16f614db041397b14d50e53478fee9491c3a7a173d061e9651cdfa637c7049c947846b3276e120c35651e2eca1fdd0be98310c924217b536c582d2c2e961f4b058185e2c10960c4b05cd8216c2a361ed30bee879cc432d5247860085d943fba083d2fc38df1cdfa67a410407855dc3d7a56870abe8588412fa09110ae0828e416b21f45047b57e1e100217650fee85f4c127251e11acc9db845c164187374385c043d7a6bc5249087ed489a24dab0ba587d2c39fa1d8b04258312c2f36085b0a8d87b4c17ba618784f98c1d2830f17653f43c547c3a8a16eeb743c5d94ad0e1f450b8755a1e10021fdd0f4087af4d78a5b08b543c746c52ce171ab943c7d943fba17d30fff87cf4197a0bc30be187f0c184608570edb8253c173e09df063f823fc39fe0a3d0a9e828cc1266661b339d82fdcab760ad90fe2989ecca0e3e0105338799c2eb61cdb05bd8536c104e37c72f6290634aa0f73bb0ed75941e100217650fff9f7ec880e1d4b05a585d2c3e961d8b0bc58212c1896158b0be5826ac12d60a9b0a8d87a04d0521d3f387d9c9ec3e1616ff04a1829343d861fb538b4859543d7d64078af69410a880f0b310b98823442f2215890bb298fec169216d10ed78558c2e72497b113a8c13c4ace) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b9f8bb285824168a151eb1cfc20f42b7a1eff04df9bc7ccede14f10f499e27cbd3e173b0f9d82aec2eb608db04ed85fec140e0c6725f757a7e18020a8904c482824d53e175b05ed8301cc7f21510b54fc300416b617fb0ea087704e3fa0a070f038236c13b617a70b638574c3f5a152cbc4fc7d943fca32512c0185aec1376175b0e6d8301c3ff64beeb78fc5d943eca0a150ef298c7c8edd471f86029b9f2f63f0a890bb8946e42eb60bdb05d39107ac63f1f650a7887a4c2d4a58ef0b5d826ec465a175b0e6d82f6c2e76167b060382e9c3ff6441f3b058281419095e1f8bb287d94f6de0c5705db87bfc2fee09bf059f87a2c184a61ef0bad82f6c2e760bbb060382e9cafde0a150ef295dbc883f0c010b0485d4c7c060a890ae9823c4105a15110f5085a8412da1e4536d28571aafdf17653ef7826ec39b61ffb23b792fbe29e21e930ae9822142ea60a04bef7c30043b1232511bba927bc141208090f84854442f921ec11d2d527be151214f1313794672c3df0b5b0b5d85fec64a2676f0a7887a4cb1de42ef0442828142c12175305448574c157609db063350bbe3b120a070b038236c39b61f3b0fdd8ddd415125e2f1528563be3b1217650fb287a942f920809054482aec13b60c670ae985d4caedf0b45050f59dbe2eca476f8462823baf6df1f6521b78235c141e0ae70f4585514eeb9436f860087d94cade0c410bab87a2caadf0c25347e595be18021d890fb2929bc3d160c253bae856c43b621d810fc0822dc8cde16890a88959be17b65a6f34a7519be2e767bfd2d37c5d6c2f8e613ca537c32fc12ee47af0bdf589be18021d890fb285dc411e217c90b3287c54150e1e870bad8736c16b62c1b045d875042d422f74a037c5aec13761dbb0bad8736c13b608a704139c4828f5f17650fb282934dd5e154505a2823142a3e16ef0b04853c46b4e49af054487f94142a32512f3c936943ac65b24a4d7c7f4c2e761f3b0bad8236c3ace752537175babe3b121f650b0a854542e2a3e0117f68299c2cce1e6704b385d6c11b61cdb04ed85cec17760c7b0aa38271c3b4e14db0edd9c2bcbc5e2a511ad35c2be18021d890fb285dc411e21f090be48750439ba0ca10f9a94f142b1a3c890ab68599414c61cd2a997c30043eca16150b8a8f8045fda0a670f338d69c2eb61cdb050485cec180e14db0ffd9c7f43a81612f8a6882e443d017e2fa69285aeabc5f1f9d3f8e5b8be18e608d311875d8be3cca734eab17c3004107a67cf049c878e4410a542f0bad82d6c2af6418d3b708750439b20c210bc1829d2a85f1f650b9d8231c3b8e09890a7487da46a5a61a4a817c53c4cf9e51e105ad8536c2eb61cdb0b9d826ece79d67cf85bd823ec2eb616db0b5d832ece79f325104c454f3e149a0b5eb1e7c209c6aca2b02bee7c2dec3ef608fb0bad8736c2db617c7053382a9c10ce30511afd85b8ae39f1f651abd9e10ac39f166b04b58762c1096091b35a753b3e5e1e17b505ea95a1acd9f3ee512b39693af59f1d1b0b8d8762c1096161b04158596c8e1142cf9eb4974ac9656670ab667c7f74c3126e3333c485f7417ba2c570ec5859aca71148cf9f729779ae19f3d69310d99c2ac19f1fdd0fca876d42baa1dd53a2087af416fa4b68b3a7daa1c7dca2567376b56d3e2fbe4b4eb5a7c5e34e8354b4f862692b6ae69f1e630a6e8234c2a15434f8fe7858bc2a5e1ed71e7d9178aea9f1f650be287a4ca3aa0bd3060a91bcad29f0bdb30a787f6ae29f1e1732588573ac29f175b0b6d85f1c5f655e4f8fb282fe49c9f1fdd0be985f0c3f860c232a835e93e10562ae4ad27c7624107a1fd32bc7874942e4a1d170b1b85a3c3e3e165f0f2f93e3c129a5e370b4f855542c6a1eed043a82e1c3f0e404f8bad8736c2f8e0aa7171653e3ef2ee5ba90ee755e3e149a083d0fe99cc3c14fa167d05f18304c142616130ed98755c2cee688f2f4787d2cd5ae0c4b05df8546c3dda15550b1a85f7410ea0c9d0bc395ea42c595e8f8bb29e23c114e0aa70bad8736c16b616bb0fd390a3c181e09c50aa28274c2ffd428f8bb28a3d464a25f190bff9923c3d8a1d2eb247c7d943f8a7a56bc47cb8ac81ba1faeb447c7d94b752661b376b874bc181e17ff0fe28274c174e0c670bad8276c16b616bb055d8df1c64a24c02b987c3004107a6a0f05f485fa43fd20a4f04679a43cb752661b0f07875dcf41e660eb487df83cd5ae178f0f76855542c6a480ebf07c2cc411a240dd0a878b8ac59f673c0b307c7d943f8a0a38bd07c2dec8be61f7ab507c3004107a4ef704ca85654172a0adf041f82e0410821dbd0fde9803ce3ee6ad70faf87bb4901f087505c3917cc3f0d600fa9f99986cddae15450b7b858fcabe671f7356b87d7cced60c1d24f99ee944e620a670b338774c3d2615630ef185d6c11b617530b51859ec16f61d7b0e6c85664147171f785988234492f640dd2e0585abc3cba6028a77bdc3dc196a40f733708229c194e175b046d8241c14ce0a07267b9b3dcf2ee43b72c7b5b3def4820ae6a67bc30043b1215b10ed882ec49a6e08d6ac7bde5dcb752543305bb5c3de3a12617727bb903de172e1eb70ebf9e5dc8db54f77acbb96ddc14ee6ed72dd4945dc12ed5b778fee85f4cf2ee55770bf187f8c1026163d0e9e830cc3c6665190a97555deb7526ed728bb82cbaf2ef0ad9371b565de2aae6ed72dd485d5ca2ef23fd3534585de3b124cb7363b877242aae679123c899b84abe608a7065382a9c2eb608db0e6d8251c2f8e0a670f2387decdb6d6c77a5db875fc2eca083d0aa29bedc3d8a1f450562828bc103e176f0b088dfdce742581117165bede3efe5bd7050e98f5c51ea7ae1356b8b8ac81ba15aea5dbd1e4451ea6cb7337058edee1f60b48a1dbc5d942a5e16c504075b6de18021d890fb2972dc19220a910f489dadc3d2e6ad7275b87f142c2235991aba87974b816497aa75bdaadc17cd76b7841e820742aaa08751f6d878d45e216ab78bb2855143d8a08c50bab8305c143a4c60ae5bca3d4d96f0bed3d70532de1802) (ReplayFast.packedGroup 6 0xb6b0b758746c1136179b0ead823ac1156151b0421858242ea6c7010ae99787c18ce1d1504edb94035e831d89041e87f4d848216c30aa187d0db482097d0be387f1c104e0c270bad8236c39b616db05ed85cec2cf60c070463875ec2a0e09bb0403ad504163a1f1d0bb7a7506b0cae10105b685afc29e21e9304966d50618021e317ca0876043f02f68142a0c54445359f9418bf6ae50618021f6550a085604182e09992c3283135c20268fd0f4b83055f481a1419928a050382834af921fc605062eca1f652c3283135c202775d05a285f94182ad641238f831bbac837bff3b058863df48217ef0ba98cbb3f48314f10f4982a13b4831f65044b874dc15be096f2c32b840416dad2418fafa9404142a1d153c4f7090618021d890f18b1105508216410ee4856042f02f681065ab84043d2e40d57220da53c2a21a4418a789ca6388831d890fb28272417aef6814c20eb404142ab100d420f810415be096f7b40a4105c202a500c820e84043ec9e041cfc0a81062edec041ac3282db59201ff818ba985824f1b21e6ccfc0f5604eaa2af81fbc0961939f03377b6b009dff3ef031f6505b6a100537021fe5050a8745474ce58032470ad0046bf59b81d6c087db557030c010bb287d94189a68fd05a285f942fde17530b049586c6ef65fa9054496b342d425620d6c0c300459ca7f550a78a1804ea9dd5818fb2a6604b0ca0c4d05b687db4a33a68fd74c0875bb33030a1d64007a6063a2a17e564c0c5d4c2c127bfd3d8f6c6063eca1d1520378c943c3031fff0b1f87dfc2eae16ef0eff8557c3dfe09770bff832d56d02f68185b6961936d0317650fb28279429ca1ce505a28547c3c625865062685db43eda17bf0b04853c4a65e35a75140828543a2a6dbed140c7d941512173b0bada920417f2086f32e4903743a961f4b0ec58312c2f960c5b0a8da620349031f650fe9995bc16ea415f04d29b8bb31031f6505fc821bcae7665c924bd8752c1696174b0ec585e2c10961e4b0b65878ac17560b6b0b758746c1136179b0ead823ac11566d916380926bc197dc7018428aec0413a2383cdd80c7f742aea7e6d399995cb3560314f1299772c064ffa1f64c580c7d943ffe0b4f0f4582b3b2603613d0b5f85f1c3d2614f17e80c5d6c118e092cee80dd82c15099d01a64e8779467b5ad018600876243c8209410ad8876c508020a88f280c2aec1511a5018600820f4132a0b9505c0876f4f0f21f5ef480c7a4c29e25e9ee480fd804b0ca1f6d0b5f6c406e8cae101045b644062f1ee1018fb69619342031fe5050a8745464a258030edd8276d5c01ee018ff8821135c03096715757380614121d40c700c25348f21f6018a789a1936c0317532cff75806174e175b0533be8034c0317c70533931830c0315c11b6d7e80618021d890fe98ddeceffa38ad193582e9c2f4e08670bad8236c2db6087b0bfd82d9c140e1d670fed9c7f4dd7a1511063983284a78a5578da00c299c3cce175b0e6d82e9c104e77fcc200c5cec1576175b04ed85f1c14ce0c672630720063eca71cf0e8a9c3fb60030c010ec487d942e2a4bf905338799c12ce175b0e6d8276c2e7614db0edd8a3d49bfd7bff8600876242f8e0827051385d6c39b609db0b9d826ec3db64dff8f448262416e21f7114dc517fe118a1764bcffc2874ddfd59ffb6bf9b9f2d3ff1fd305e9853cc2f4a17930bb88c0ac3c595effaab787d92ddff1f65041e87f4c1446162305db87bfc3d160c253a7f82b8ae5ff1f65041e87f4c2c4617f70f7f87a2c184a7fa4ba7fc229c154e175b0e6d82d6c2d7628f5192897b02e1ff357b2b0d543fe3b121f650ee28a83afeff0c4d111457dfe10021589062d8596c3cb61d8b04258592c3a961f8b061582cc47f6a1731309782d22faff1d8b04f5575fe188a6d7f93938774a9aff083d0f918328cf015657f8576961928aff0c4d2f725e5fe3eca1e930be282f4a92ff4fa128905c5fe109a6e32a8bfdb2ac2dfd617f9f008299c3cce175b0e6d82dec104e51e0ab3fc79dc2dda1f56a33fc5d942b9e15f932585a9fe18020a670bad8301c150a08850ae087504154216a10f6e8299c2cce1e670bad8236c39b608c70fb38541c138e1ffb3bdf91efc140a540304c55defe3fa60b730bb9874b28f7f1fd30ff985fcc2ad96bbf860087624141208090ea085f243f3a1e512aa15b6fe3eca09690ff282ba43ed214e919288e99c2d761ebb04dd856ec3b76175b046d8736c2db609db041d85cec2cf609fb06038231c3b8e152704538559c17f609c70bb38536c3ff61efb04b39ab7c2d120861147a8df1c189a1765205f879dc3d8a1ed6a05fc972c3ffe4b3f391f9d4fcc67e09ff0ea787e7c11fe1dff0e7696192967f176505ab87b143bcd633f841e990fc2f7a09bd391f954fcea7f1d1f35af554fef41217652c9f87b1412bd593f8fe98d2a417fe177f0e679619486de0b751386830042b260a850ae09d82c3a820b5105518ae3ccb822eaab91fc5d94185e15cf0b17854bc165e0bcf0b0787c2c39da674eb21fc3004107a1fd33b6f825f43b260a850442857042d320bfd04fe8200c140a1d410e9c9c53c2dc61d2d2f31858843d426b5f064e8e72c18e6514106069977c185e0b2f0e7690d3acbbf79390e7685bfc17fe177f0e678845410de0cbf27168c43410a2244d19e687772edbf083d0fe98288c2c4615bd0ee185b8ad5bf083d0fe987ffc1412160930d282814e6c21705044287a641132159312e59fd7c144616230a7f85ef42dc609e30b268770afebf083d0fe987ffc12fa0c730fa996d7c39c278a5049756d7ef14a635eb5afc237c2dbe0a3f0e769f35ac6bf1fff04ff8295c2f6e1d4f0fcf8777c11fe092f0fff9619439da1dff25378f6d416ea0bad15025057ebcbe4b9f05445797e3b121f650fe985cec3e7608bb0bad8236c39b616bb0bfd87b1c2f8e0a67061d85eec140e0cc70eb387a1c3e2a4b9f37cf8221485da0a050639859942f924c33042e82a8cceda7542b7cfc20f43fa615930ec9831cc12fa0a0b048585cd42ad9))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xda9105d38319c2eb609db05ad85aec1576325104c4b27843d11da91b346820f335231f170a9b85c7c29be4697057b7ca47e9221f6d71488e2854521e2918e708779b452382910e708573b0523bc910e70858bb7923cc917648873842c1dec91a7018200359236ea50400732463f167e892e957d2463edaf8910acb8213c3d3e14df063fa4044145df8918fee85f4d80221e317f88832f42f861fc30611822cc2f2e08570edb82e7c126655bb05fb7fc475e220a25048b8323d20221dced788c20042b12fb11044087444162217110f8882244129208e743f07ec462eca467f7588857e4f271eb1185bbbcc442c1e37db3c9c7cc462eca90114888bb44560221fcf6188c29344b9621151eb4974acd50e4f76f688c20042eca1fdd3d679873c9de215d504aeb10443b6a17b5052a859543d7a160314ad87a0415a20b310b86857942dd63aa13d95644462ecac8113d679873c9de2fe11e20882795ec21de1185988796c15a2164b0f40830acaa91f6118400856243fba5d2b3d9590b3c2c361e1b048d8762c2f16084b0be582dac2dd609eb0ef5825d46b6acc110b5a8775417aa1ebd0f4082df4c4d20bcd0a98879c49821cc11840087f743b6a39550b2a8580c3d020ad116a0710462eca1f951ded87ed42bca7e2130679f5fc2c35c8118bb29d6643f9eb011b719b404613caa010c808c5d942bf25864d008d8624e19dc011840085d943fba0c95054a85a543d2a0b170f8b854dc3a3e171f0b6f82bdc179e21b90af29e4e30fc30849217a7ef862d3ecea0ddf0faf8415ce1cf731597af863eca0ae90508876243eca1fd319e9854943a4a1d170f8a8ac0cf9421e86def0c2bb4cc35dde1844c825643a81ede1daf09c86c16f608fb0badaa7836bc30b5b0a6d85d6c39b60ba70f33931830bc3176504528d99c47d615230e918ae6b53c33c2d5300727863b4226d8c4f0c24e43c72b1e1864c9782ba3c31ded40f0647863b120b6522e2829a43d1981e18fe9821d4170e1f87042385d6c39b616db053382a9c10ce7160eb70c7d94184a082505bb69b867fd61644e370d9724d5ae40dcfd70c2b65f2c2eae122bf873dbd5c31fff6970b33843eca1e8b1aca8283ba5c3e2e122bf8283bc5c315457e70915fc3bed82e18aa387a33f9c3dce122bf8235bb9c31fff7b409619519c2cce19aca87fdb19c3b4e162b0b538369c3457f06077538789c21f6d30a1a15851ac1c4e1fc70915fc3aedf8e18bb287d943eda61430576831342eda0ae70b7b88454827a3109060a82fe4174e17a70bbb85d6c11b665c9206e8759c3a960b4b0ba587d2c3b16178b04258312c3c9616cb0be5878ac17560b6b0b758746c1136179b062d8756c11d608ab0a8d9b64429ca1ce505a295cec11eec7010ba987bdca5da230ec6b0c5d942d8a16f7309e85f1c2eb60ba7262e71586cafe17f6c2b0cd6543aedf9618600820f43a1245ff6580b598417d20819058782b3d1602a161060ea440342c3176505a2a440429e21e9319fe83214779a15d2d730c7c3c3ecab6010ef285f949d21d6618fb2820f43fa61fff70c0bb18418260a130ed982ecc3aae16770aff82bbc3d1658650bb282db43eda15d305df82d14174e0c670a7891a64123dec61860087d943ffedda10b2b87edc10be0bdf0f3f853fc29def3a10b0a82c542e2a4bf905338799c12ce175b0e6d8276c17b6173b05dd8301c3a8e14db0ffd876ed1742a7a1269096195c2020b6d0adf853c46eea71fd326082a234f431fff0f6e9900c3a9a5865708082db42b7e14f135df82a2317430a1d58007ce862eca1fff2c32b840416da15bf0a7887a4c168af1210b0f776863eca1e8b5d90832d558421fd371508550c3e86daa154d087ecc18ae0bb70477961942eca0b6d0fb6a64835343613d0be387f1c104e0c270bad8236c39b616db05ed85cec2cf60c070ebd8541c13760807475073a8616da5efec750fe704b0ca0c0105b6bea843b021f8114d6878c42a21faa1e5e0831e57281daa18ec487f4c163a1f1d053f85dbcc27a17c70bad8231d3a81e2a18f1882145408217ed4c5082e34b092f9c146e096195e9420a4d054b7d2862eca1f65708097bfc168a1d150bf2b9c84149a0bef334c878fb31431765645082d14e5fdc8a1860087d95f3828dc12c32bbc842b021781062687db4bc3e1e970e8ab91045ba5ef218fb2831343eda5e1f0e8a85f94182ac7217390d467593021d6ee390e10055b02cf810f1f6ec8778420b8d0b26876243fa6f2214990a54842a4a0b2548e064c863b121fd3058e87c7414fe176f3e2487db416da16bf0a7887a4dec02092d309e8f2ac118d95218f1885fb42eca9121062b82edc11dee1014c90c26fc168a14f10f498287de24316090ba9942442ba591218bb2a388417ae8dc17080984f4116e0b450be387a4c3fae17532e01638862eca1f653e24b8404bdfe0b450e8a8305439c6aa21060b87a5c2c2e840152206a887ab0284017480aae03e4431f65044b874dc3e3e0adf04b79f12416da1f6d69206f087d3821e31065ab308558431f1f6d20730863b121fd35c1082c743e3a0a7f0bb796195c202c04105b6a4c0370431f650fe9b80843f660c5705db82ebc17f25865708082db4c73de0218600be705078215430fa1984f42f8e1fc704138309c2eb608db0e6d85b6c17b6173b0b3d8301c3af6150704dd8201ded02cbc10ec087e050a81cbc18fb2a77043eca32512c3283135c202814105fc9dd730783f6810fb2a37056b829dc18ff382fe4b0cacdc186269a3f31b831f654c2082f5b6b831f6557c085cbc17f258650626b8404d039f9c18ec487f4c2a4a0b2570e07a7063b121fd3063ca3b042a4a0b250f8fa47062f3ee1c18b3796195c2020b6d0b4f853c43d2625fd0442984f479560c06c760c20f43fa6af41063e8588c2f660c570477878c4422a9ac10b619e7fb358317650fb296194189ae10105b685db4cb9217311906826fc3a960b4b0ba587d2c29e21e930a7287394168a1d8b0bc58212c1896573b3fd28287c3c9616cb0be5878ac1756) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa5f142f8829243dae0c4d0e709e4e34be315cf0e709c53b0be399f10f2b854bc189aeaf0ccf8c20042b129ef1044083204162217110448855242f2e1de760f8c313439c21d315a38884548ee99ef1e77887efc189aaa70e778c7f754de208bd065e858bc189a1ce1272769bc6189acc917fd8a6bc555e238a1603866bc62c1eeaf18e709156355e38af17648988eb15e3d7713ef57cbc62c3a1597055b8213c3d3e14df063f875fc145ebcf18e70beb83b9e3a33105b6a13c42c3a1d7f0bf6877dc189aa9d0ea78c20f416f6404f0fbd693c681720c00e278dafe4180184f18626a83c4144a0917061b8323c2e3e099f05cf8597d9922ec915ef085fb439eda0f1cbb882ac411ce0ad7051b854dc2d6e1db7053bb3245d922bde10bf68235baee34773040065dc7e6e21d110a738279c2a2e1f170ecb8215c2aaecc917648af7842fda0ae6f9b8c5f4db8e2dd7172b8822cc136e162f0e7085d942bf24558eeb8c20042b121f650f80855243caee2913a398309544621ce6f2b8ea9c5d2e21e370e8f85f7c179effb10e70b01c3d2e3158944b88592579a18971f738a19c534e2a1710e70919fd2021a1718fe78573d9922ec915ef082ddc3c62c310f738c7e550ce29a714b388573d9922d671f648af2c32ce31ce1233fbfec4c3124b90c338c223c2c1e1ce11bed9156334e317d30b99ae8c354e30cb70fc78237c12fe710906178586c12361d8b04258562c3a36096b5098771c63eca0ad9041291a5d9d61cc718ec58562dd921f471f648876d368e30a9d0fca853d43ed608eb0ec585e2c18b61e1b121a9f88330e3243531557a1c63fba1fff0fcaaf2c43f6a093d0b9e8250c19366733054d701c61002eeb10fee7fec62cd6312b1eb477ec62eca09f9108a8f5a59f636a873cbb63ec61802083d0fe982934f41e55f33370bb6c4114e0ca70ff085d6c11b63599049c85f1c14ce1e470ad382264184217c1054c825f49afe0b83275c8936c11e65f18f6d8c30043b120a4d3d07957cc9b4a66e12406964948f2208a706538df1c3a82175b046d8d66412721da10be38299c18760b3b0ec38791c2b4e4ca13be492ae49afe1ef124e29b703dd630c95054a876d39d63d3315d58bcac4ca6645330a7082bdc2aee0bf70a7bbeac79922ec90dd58c7f742fa60abd0b998795c10eeda3104077cac7e9620af70abb8739c3eae0bf70a7bb3245b962bcb1ce28ace43b96317650f7b94bd413f221151eb494c5be96308010ac487f742fa61fd3599885a042d621eb104d8829242c9209b7058085c258da209cb0ee582f2c166e1d8b04258312c12960c6b062d85d2c1236156b121a93dd42fba0bdd2520832742d3a0991052699b84156608a70f79855742eb60a6706398328cfbce17953a066ccc6e8e67daae998c265c196e097f489868cc62b121f650be9a04c42c3a1e1d048e8265c3b2e0cb70b5b87e3c133e08df0fdf825fc3eda0c4d04ee8586c12361d8b04258562c3a36096b5098830bc104ab0d14898c57dcc66655ead098da9c55922670ac098c31343eca1fdd0be9a68c4157a17330f2b8555c10ee0a770b2f875fc3edada3104078309561a2ba31ee68854bbb46314e1218a668c63ecaead10e84853b553a2e231491882095c06192319aca87b5bc463d0315118c20042b1217656a188220419020b110b8882244129217970ef382b8499e9d431dc1887f742fa608bd0459858bc15c24314dc18d57ac8c6acc91040085d843cc20ae10b0782f3c3d01d0318fb2820959ba1e0318400856259ba216b10f58826c414921649061b826dc1602aed1636882184166e170904e58572c3b961d8b0bc58212c12960c5b0ef585d2c1236243527ba85f7417ba4a41064e82934132277612ae2957cc101a0bd30bca8244c1799cdd18400a174411ce0ad7051b854dc3b6ecc9123b9af7830ba3c1d10430957adb3a3158904a48245c8919a9d184008565c156e084f0f4f8537c18fe4315664891dcb83a3aed10ac4bbb4412920917329991233dda314e12af56bb46100215890b58826c42c920c3704dbb1b4597220b36e368c2a743f2a48390ae6890d4655215eaf568c56243ecaecd10558829242c9214e7061b82adc3eae0c250fb6ac34579a31ed76e68cac9c39c24e38f668c7d95f1a20c256b7082bdc3eda15770e7382fdc29eecc915648a4043f1a3f291056cba3443edad0d0f468c744411ce09170acb8739d61a343fd44c874347fb22ca516da8b3d453ea2b751042787a7c29be8b50cfa8c279c2a2e1f1745a873d4615ae0a370a9ba2d436ea3fb5163a890ff4144a171f45a871d4615ee14f745a87ed46191e43fd0abb76d4610ae1db705cf831fc87fa0bf6c5a8c76259922bd510f648272411ae9c5159c89d6642e6dfd518bfe87b537aa30c010ec4820f50ca28951064887a442b9215814e28ace44152e0a4d3bb099b84abe63edb065382f4c2ffa08db0ec387b5312a31e314e28ace4582a21cf7064faa9446f8dc1518bb290ff43dee0a4d3d0792034a38a66e12c708229c13f2175b108a873ec3bf63d69356b9385b0ca30b970efb8df1d38a2b3910a9faa946149a5bd6e528f66450722e59152288537c18fecc910bb2878c4422a3d6904fc9aa1c81ed9c51840085d949de261cf3d67bb4458822f6110af2b78444869a451fc288215c173e9590fc28c76242ecacc914d48bfe442b920ae73ee7824e580a24ef130e79eb3dda22fe10e028ece45a7220a96ffc8c76242eca1fd373c8874942e4ac79159c88327c149a25cb04f2978dbcf23899175c8b1e469de261cf3d67bb445882221157b087ae4767221ef765c8c2934f41ed391049c6ce47a0221764e9c8c2934f41e58e12af9b6a446b318391f6c887623fb231d890430b66459b22ed918f6482725a321cd91f2c8b164410ae0b9f063fa564713220bf6f2c8c545c3d3ef990e2c8f32453522ec90fcc8c2895132214f6ecc8c279c15ae0c8f0427855dd13237dcf1accaba441271d191846b8a6b4fb9e173b055d8d6641272175b04ed85f1c18ceda90d748c3004c79e) (ReplayFast.packedGroup 6 0x7932eb34c7d95c4d20b170f8b878dc2a6e171f0a6f85f7c3fbe175f05e787b0c104a1ff92d8983134abd60af6f134c20042b121f65683482ac42d621eb10b248792429ce0c37055b826dc10ee0c770f9b87b5c3d8608250ffc96c4c3eae170904e58762c18b6243504f694754149a5af2e834c7d942fa697a905f182ccc2e661557053b8597c3afe1dbf0a9787b0c104a1ff9062696c4cae2597a98fb2a4ea53b520a250a8b828dc3d3e0a5f054f8573c3d8608250ffc83134b626bde10a7b64ea63eca08e70acb8255c3bce08250ffc83135b3a19da98f18831357bc2673b6b70b0ca5535209f7041787afc157e08b70f4b85a7c177e2d0347d89178c3c7da9a98bb2a32a43a5e162f0ee782f9c13ae0c2f0b0782ddc183abca90aa1984f42f8e1fc704138309c144e3d650bad8236c39b616db04ed85cec17760c07054382e9c2ace1d7b05fd85d9c137616fb0f338201c3db63251324ebfd243d9eacc92dce6f2a6a3aa0a4d0fe79e78da6525ddd0b67632a63d86a4a948548765c2d6e099f5294692a6107a1fd306098284c17661d570b3b8303c13a60c1d05d38eeb42eb60b5b1be3642a63b12bf2953948572415ce0c1d39de6fca618021d890ad885ec43d921db70fa48235c183a6da122f1829342e6da729dd94a6ca4173e5b1305fb6eca6191e70e70abb66ca7965293292d899378b9653176504fcb54a4422a6a86e994ed4a42ec99329a2f18327bc65348cf2fbf890d38653161d05cb87adc18fe0b7f0517877dc3d8663d705269178c2a7db5298f7c9ce93aa53176504fc88454cd9da529ad89b4cc38a530c1d41c8614a62fa60ad9649487ccc1166179704dbb20239253d22905128785c2a2e0837051b87a7c18be0a5f054f873842eca1f650626919fd7bc2613d0a7b99cec2f8e0827061383094183a175b0e6d85b6c2e760c07054382e9c137608071928bfd24118a0a6ee914ff0a42b2e0ab704278537c3afefb48fe14c20043fba842904f4857a42dce14d70fc7873842eca0c4d0afca6bc4108609e5346d610a6189aa829048b830dc2e3e165f7da46a0a7ce928828e414eed2481a988298ac485d943ecac1c90b7c87454182a1e150bfc82fe439c2ebc905248539c18ee1f371aca938e43eae1f43309e830742f8e30790bad859ec180e760b7d20bb323d793cbc9058badb23979317654ae482f8c3cae15570edf938e43e86613d1aca85f1c118a080f0bad873bc183a30790b3d8301c3d2614f16e8065726100215890bb2bed24162217110f8885f9c2a621d4b05a58762c2f160bab04d58539439ca16790b6c832e3839317650afc873853e928ec96b6482f8c12ae0c777da463b26162e1e375b64c237cb69dd6c98ac485d943ecaccc9052487cdc9c723595309e87d5c2f8e0827061383094183a175b0e6d85b6c2e760c07054382e9c137608071928bfd25d99308c50eeb6b326a4ba59dce664c5d943ecabf490f2b876fca132613d0be38209c184e175b0e6d85b6c2e760c07054382e9c137608071aca8203c184a0c1d1928bfd25019308c50e777fd273a021f64dfa4fed242a8a7472cfa4c744429ce1f170aabbed231e9317652f52986242bca6d91366779d26156208e70a9b829ddf6931ce148086ed267aca613ceda4c307441a63079309e6ad26107a1fd30466ac52417c60c1305098255c18ee1f4f052f87f7c2afe1cff0fb6a40243eca90110e9787b0c104a1ff904e9831343f4ecc910e6d82a9d796208bf05268578c2ac61faf12e5884558dc1b1498bb287d95c7e208430f618550c3e86613d0be387f1c104e0c27051385d6c11b61cdb0b6d8276c2e7615870b238551c138e09bb0fa387b6d70920a250f0b8545c106e0a370f4f8317c2b9e1f6d0e70831357bc2673b0a7b8309464a2d4490fca87ed413ca096b1b949f883a8931765044f82314168a0a6f0f77829358281b8498fee85f4df7120abd0b5e82ccc3cae0877053b875fc2a5e1f4d0fb687384189a17650afc88454924244c10fa58203c1896151b0bf682d1417ba1e1f0f2eb1e262ea616090f367ee27c712161d0acb82adc109e14df063f828bc3eda90115648831359921e38984008562538120a810b4082ac42d6209b105248792429ce0c3704db82c043f121ed70fa687db58da20b375b8487384189a17650fb2857e4422a35950fab8309464a2ee89259597dd42cd6096b0ec58212c18b6091b27ba7ba263fba0a4d594482cc5dc121d4b0fa5944442bae1d8b0625829542ac61d1b062d8546cb9721ebd0bee87bcc2d3a2654d944c234569120c010fdaa8c243cd6096b0bc58212c98061deb048d8573417ba0c9d4484a822369130c010bca82955bc1217dd05ee832742d3a1e5d7b849300c2fdaa0890bda827542b1a166d0eb182824555624dad044c59ac12d61d8b04258306c2e9664a50b9887bcc132259b904067dc27261217d2db84c7d942df21d150f0a82fe439c614e30fb18575c189a1ce11aca884543eae92097704823452a124c02c984df3642aba3aa8d184c5f4c3f6a166b0f35825ac3b16178b04258316c3bd6091b0ae682f742d3a22e0ca84c3005e2121fb52888879ac2e62178b04c8877ac2b9a0c9d126da24263b821ed4f884c30042f2a0a556f0485f7417ba0c9d0f2e8936c7556158cef04c5d9429ca58d8f704c7f742fa60b310ea585d2c3e9651110ec58212c18960a5505d58306c3a36096b0a8d87af42f6a0bdd218887c0c3a0634cd046e6482613a24b2b059885d2ca222084b052a825ace6119c0984008562570120881064082c442e2208910aa485e5c3bce1f6d0bb2857e583e1b8098be9b40243e66162f0fb6b20262eca15f9062687384a1add00992e5b802320130c4d7d58780275fe20bcf06178583dffe31f6d5ff8c31359922ffb176489b62b5fe31f6d4bf887e3c11be93f0dbf8c31348afe563acbf8c20043fbad3f149f8827a42bd21ce10aec87cac11561d8b04258316c486a0c4d3d2774fc639c24b4ec9f8c7385c201e3f18fb2b73c42df21d150bf2830543c2a1ff905fc856243eda)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe339e91c85d93467317656e9c87b0c3c5ebd398e70aff63ba73ae3905b6b78e42fee0a1d060e826fc189acc917fd8bed25d9221e2f743899cec167e16e305268229c194e0aa70bad8236c39b60b5b0ec38791c178e1f7b1be39df0589e20938ef1cc31343bdaee398a70af7835c731f65411c85fddcc7216f90ffcb7f643c5de6398b718229c154e175b0e6d82d6c3f0e92390430831357bc21765126a878bda47315f96fec648e66d1a0aed0a7083134c83582398e84be0e467a609bf721c85b8c114e0aa70bad8736c16b616bb045d88dabc8731f650b7c87fe527e21e2efc1cc7d9410c2c8390b7c87fe59fb21e2ee41cc5b8c114e175b05ad8a3d4778e37c70f17bed243eda639effecc32d52fb1bfd98afcb3f63bfb308e167ec67f66f3c66e3324bf6bf663fe22728e7ecc5ce5f5c18fd985bd8f2acbfe5b7d984268563bafb329ad046b65f6618021d890fb287f4d5692c1e905b6bf2658332ded90ad8876c42f621ec904e4859dc3b021f810fa4822dc15da08d70612919bd6f3229ad0544878c4142a566f0a8887b0cd8062a3336d082e9c2f4e175b046d87b1c3b0e0cc70eb3a8764a5da0c73115485b8c13ea15f50f1668766107a2b750b6a8e2a43bfa16e2ef6cc5515ddb19ed9857682bdbddb31d890fe9aed6417920a250a9287494164a09170e8b8323c2e3e0b9f0b2f8797c119215b30b4f82bb439ee82d90bb2873843b9e1ec312fead80479e582d9e3ac8773c3d86bbe117998ff356c0251d51be38b3cd61b2083d18449050cd3ca08670bad826f42db6157b047d8d6641272418d054ca9d6439b1b0d98600820f42f8e1fc70bad8236c2cf60b7b05d3875ec6b32093919fd8560c152697590acc8260465c59759918085c654eb30a4d1e6571d662eca15f90462be70376b31765041e87f4d8ab20be306098284c3c261db30eab855fc177e15d3057682e9c2f4e0c0f0bad8236c64d60b5b05038df1c3a5e15f96ff4a9564118a0aeed2acef9643ec9c5598ec485d943fa6ac59058e85c743e3a0b970b5f82bb43beed6590517a7964c27a1fc7046d8271d8f12ae58df2cc5a9429e20884cf2cc5d95ff02ae5985a28207b9cb30c0104c487a2411e2ce00eb2cc7b0dff02081f17998df1d84b20c010be387f1c2eb608db05bd8231c138e09391acca89643a8217a1102d68966f4ca0c00e12cc5d94611208670b6d823eca3c21d450bb76b16700b2e0595c2c854bc3bce15cf0b17820bc15da0b776414821859b81b8598f61ac344c2868b99167294754171a0aed0e7382fdc29ee5342f02cc7a5c15da73bd05736016615b28f990e888545c10ae1557062687384d1f98f99f9cca2e65f731b79985338799c2eb61cdb05d38209cc27a3108fdccc2bb439ce15f705fb853dc189a1ce13bae62e6615da080ef9ccc7d943a129d990edf878c56332466f22ff873bdd2021de5377e6766763321ce12337aa664887a25cb4accaea654be195998fee85f4d333208bd065e87ccc2f2e0c4d272766666189ad9d12f7f6a6662d2e1ebf054f83135f7c1b1998fb287f94142a3a67309e9fff383331f6505588539c186e0ab7063b87cdc15da1f5706129d8f48cde1ed7534c910f5f531a6998fb287f94142a4cfcfd4cd10e57533613d0be38209c184e175b0e6d85b6c180e0a8705d3826ec3cce08075664bfd24a339fc998bb287d942df21d150bf2830543c2a17f90ffc82fe4100a889905588539c186e0ab7063b87cdc3dae0aed0fab919bdd202ecc8c44cc5d95de320be30aab829dc2cbe1d7f0edf854bc15da080f2337ba4050191ef198bb2aa8653632161d0ecb85adc133e157f055f830bc15da15f72337ba404118a0b6ecd8cc20042b1217650576bcbc54be2fa196ff4b14643a220b110b8887c44122e16970ef38739c39c2466f0498ba404169608170bc582294143209ab065c714662ecaa1190ee782f9c105e0b771884919bc174ee9010bad87b3c2ff60c055b0096e73423317650e70a40654c32a9e97b0cbe58413ce0b8f2337ba4048f59f619840087f74192a16950f8b9fdfb4c330c8f0b8fbe58439edfa19847382b5c2a6e1db75e788275b543315430fa1a086411ce0ad7051b854dc2d6e1db75e788e40b04330aed7978b60643b2e099f0abf82afc185e15f7309e919bc2f8e0c270bad85b6c17b60c0705d38201d9bd1d819eff4ac065e03288190e70b4063103315177bf47c06617cef7e8d80cc7445efd1d019c00ca40663fba08bd065e83134bc9d8019fbf48279c3e2efae0eff4c255c3e9e0a5f0fef873fd79e21d2efbf4d84f42f8e1fc7061385d6c11b616db05ed85cec2cf60c0705d38541c100e93e9048b85a5c3bcecde90e7364fa77bd20a25064785c7c173ebcf10ee76f7a7a3d2a9e97af482a7c2b9ecde9a20f92fbca339f5e9d2f4820bc2ebe0b8f0f5fbe5834bd31765183c9d82df4820c0527ce87b3cdcfa5b9cd4f4c2bdc17ee157705bb853dda9c1d1e9843087384105e3d6505bb707a63eca85296b34821858dd21d150f0a87fe43a5e0a2f0ee782f9c13ae082f0a70b6d2416edc6e98fb287f4d15d21db305df874bc3d8608250a70a92a315d31f655e7482ac4186e0ab70f9b87b5c3d8608252501914cb79d31f656474a5da42c3a159705cb87adc109e1e9f0a6f831fc3afe0a2f0f618209429c2ec9138bf877dc2a7e0a4d31eb723a63eca0a25048b8745c2c6e0c8f0b8f8267c173e165f0b4f8773c3d86082567b48538439edcf69860e94755d922717f05268327b2ed3b3690f61984f45a06390305f38209c39b609bb0a70b5b8416ee0c1d19288c1e366d31f6541b482095fad208e70b5bb35a306d30c2f5ab47f5a63eca082546b49280c2d2e0abf66b4c3135a2d18d69dab483135a661b569862687d95b2d21d11047385a5c3bce08252d89994cbb2d3e9690a70b5b83d2d3d1690ae782f9c13ae082f2501bd9a3a2d3be690e84a05a494061e97234b605a78a5208b6ff34c596d30e1be69ad19ab9a59cd214e1046b6b9a629c20ae6e734fd9a429c209f6fb34c5384ee26) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e3335e2af513d68b14f179a297b142bda9944f9a2c76243eca1fd30be38209d5c8a175b0e6d8564c781dbd45840087e54fc42ffb10ada8586c12421d8b0f40827ac2e8235b563686951618021e39049cb45143ab20899140066516f7fed14505bd823ec2eb616db065dbcbe3a28b89e1041e645166feed24505bd87dec2eb61cdb05ad8299c154e617f13f26b91618021d890be38209c144e175b0e6d8276c2e760c0704dd87b6c11121ff1060485f243a8208991f076291639dab244f922c7e354489b2458fc6a5113a48b083d1accac7841271a245de228f1a4d99e3aa735e26f1163fba17cb04158762c1096166b0fc585c6c5ace6bc52599651162eca176938bfbb24465ed844584138d59579f1b8459fcd823c4ac5d98458a789b6fbd08b0a6716968b4a3908b1765682287b3c158a0b2ee822c5d943d8a08c50b77681163eca151517f6601163eca1fff0eff830947d06d404f7c2e73e43dfdaf85ce7c85d5b9f0b0c010f338d69c39b609c1100a65e1639dafb48f3c2f50155ff1a785ce7c85ffb8f0b0acf4580bb0151509bb858af688b43b70b176566c28742c3e16f3850fc6ba613e70b08010ac487ffd4b0a1f8d745c85ac413620937055b856dc2f6e1e776368a10a39b0b084d4ac2b26156b0be98552c2ba2e32b0b1fff42c285edb4b0b1fff58c28295b0b0be98564c2a73e5630a1e77745c7a6163dce1cd7745c7261639c232f6c4c2c57b4465a9678d8c2e73e416add185a6d28c943230b0ad35242aca15720a0c010bb2820f5320a1ee905f485fa43dce1cd705478263c189e094f046785e3c2ed20c4d7da4b32443c1eec915e58828e4f41e1d8ec542c7db5d20a178ed942c30042eca083d0bb4a73e43dd20be90bf4820643dce15e70e6b85b5c151e098f06278253c119e1f6d570285e3b490b176505c6afc15910a17694e7c875ddd10b14ed5c8285e3b910b17650bb4a73e43dce1cd70467875dc2c9a14e1200d60217f6921ee50bb26fc161802083d5c82a9415320a154105f485fa4103215e705deb34143eca1fd30f07828e416f6177b0fbd823ec2eb608db0e6d85b6c2d76088705a387b1c14ce15a70f4382a9c10ce32510fa682f4ccbda1dd2e682c5d94118a0b45573082c3baa0b0b8d0fc6922943b1da505860085d943c82f9058bb4a73e3720b09ed7482a64165c8a9cf8f482c30042eca083d0f7482fa42fd208190f738579c39ae16d705478263c189e094f046785da55c0be6050f61a62e43c1df6058bad8236c2d761f3b4b3c798162eca1f653fb5ba8142fca1ff9650282d143c1dea05851cbc8143c1dca0599fe975fc3e1df205c002821849d4aa679116899dac174e0c670bad8276c2d760abb4b3c7b0163eca082506128783c3aeeb4058576bed23a80b1fff4e7c8295c2f6e1d4f0eef82f7d600a98b90fb287ffc125e08257ffc82bb43fedb0058fb287ffddff21ff70612bffe5fdf18005dfec85d93fff350434ffc9f86c47059ff9cd7c820f3dff314e17afc6bfe63eca1fff0adfb57e43fee14ed75fc85be43a2a17e5060a87854189acc91065ab4be3d7f31f650fffacfe4104a359504976cfe63ffecdf9719c824bdfbf208430a70a37e3fbf31fff76fc853bc6ef6ede0f6fcc33142ec9adf9ebb8af7839bf308617afc637e6189a61aafafcc32d4189abde0eafcc7d943a120c25557ca47e43fca0a1519289600c74ce1dbb04ed8259cc852083d0fff87db575f191f98fb6a87e3c3f3fd51041e687e63ffea6f95f7cbfbe7f692092edf7cc20f46f8e0b5b0a6d87b6c2eb61cdb04ed82e9c3cce0a274d7c88ca34df3083d0fff9586d79f2baf9fda4824bd35f317430561825f355f31f650b7c8745525f1f2f985ad85aeca1fdd2f9f648adfc325f30c4d617c87db48335c2f984309586c1086fff0de7cc5f1c5a5a2828ce7cc30043eca083d0f45b7ce4112a09950aca87654172a1717044b824dc3a6e1e8f058f87c7c39be0adf04ef8577c107e0c3f05c0821043b7a1fbd0626bbde42df21ff90be7873859fb1ef79f53cbdde43d8698b90be77dde6a79e0b750606859353cf2e6790fb28309566f2086176489b8cc3eda1f5f533ca0de445a2676ad9bce8de43ebe1f6d6648ace4346f3a67978bca0de63fa60ba70bd387e9c18ce175b046d8736c13b616bb0f638299c198e0bc70f4382aed2cf2c1790f168a81410ba302b06398242c12a60a6cf8bcc5d943ba6797f0ba9825bc3a8a1deee0bcc76242ee21f090be4873742cd99e7985b6ae2e5acf2fb4976488307579621f5eeb3cfe2e42ded9679964d87623ccf3ee390b7b699e63eca1fe5050a8c944b0061dbb1cad99dabd4f31f654c5c85f3c3d8608256a5c85fb5a5721e314f5ca26e43eda1f5f13989ee943bc609234cdcb01e42d460aa3277985d6c16f60a87059382e9c3ba6676b04a985d4c2cce08db0ebd8321c2a8e1f650ab1a478439b21f152c05828e380f3176504fc8845527720b5f289082144befe1d4b05a58762c2f160bab05b58746c11d6abb90aba8558c39ea16af062a8d5b48d99abb9be8aa17846cce096f0f9287a4d917193b98fb2927cc19461e93277985d6c2cf60b7b0b8382a1c118e09a705d3856643ba6676b051c85d4c2cce08db0ebd873642ef269ff0f8a666e62eca09f932e48558c2d5d89b9d8dc9c5fdbd71b1b9c8dcaf2c5bd7191b98bb287d7cf74a15630b5787be5c652deb9e59482d7b3d7308617648a6ae43eda1f5f116889cc4f74a676b0ef182e9c2f4e175b046d93bcc198e203acd5cdc5fd99220b5f0faf88b44f74a1e6336f974ae63eca1fd30ff28285464a258030b5d876ec3ba60bd30bad8276c114e09670ef19f9842bc5d4b98b7ba92e503c2ee38d25cc2db57172d1e17c5cf5dc4ce55b8b9e648827b43ebd98b9de9c85d93d1736e335648a3d23917314f10a968231c198e16c70bad8236c13b617fb0b4385e9c3c0e4c9cef9cc7d94107a1fd37fec821f417860a230b118788c2f661fb30fcb8315c2b6e0bb70f278767c3dbe087f057f87acd467208250612878bc2fee) (ReplayFast.packedGroup 6 0x1ed30ab287e4cf149a095c7ec878e412721d99060c9c3ec764e6a210fb7876bdee8a4824fb8ac299c3cce175b0e6d82dec29b608272f629c86c12721f6f060c8ec9bd62b17650fb2bf4543c2a1769065a87d9439dac8090b1787f150c2a0bf6fe8ac5d942ed21ced5a8a6745613861611142d9410de18a271b5c226d4562b121f655b0aa44542df20bf90ed7821344a9a73bb0b688b3ac2b161f8b0ec58212c3d56082b31db644579012ce151e408289c13b61edb4f0a8a3d5dc299e15d70abb856a2fe0bf6d70ae70950889ce15a8bf82fdd118a5656db0ac7d942c5e1ff95d0a87424196a86158fc685384ce55ba1585fba7094109afc1512e58dfaca1ae08617648985042b160c190ec5821443d5616b8fe0ad7b14a0866d210f5f670562eca1fff79f2827142e8a0cc50b62a1d9581ca84150627b88942cfd8415f40a879dc17fe0b57051fbb313d02b1fff680a827fc14ae17b70eefbb313a02b0c010fb2820f43fa69cf905f485fa41032168f05278553c299e1f0f05878783c3ff21ec3051c82dec2ef6175b046d8241c14ce0a0765f2831cc3cca7802e5f2c7d94134a53f8f9f2c7ffd55ca0b6d5af287ba43dce1cd7054785a3c131e0c4f05278553c169e08cf0a67a29158f09b5e58fffaa794144a0917061b8323c2e3e099f042f8597d148ae9e5ce7c8557b53cb1fff7772827fc14ae17b70fdb8753c3f3e1ddf0b3f879fc29fef0e50effa50956789eee58e76a5b935dcb31eb1cf5884ecacfe14f70407a30932dcbe22543b2b03954b0adc254e7c879dc147e09775a12acf1355cb0801497282a042d02d2e4d972e73e43cedd2e58426a119325cb17650fb287ffd11ca161d04cb8765c2d6e1f8f06278267c11be1cdf043f859fc2afee2250afb82b4c3d8a0ac50fa2830bc16de1fef0ffcbfd943f1ad8a4c472c2135bec9f0e58fff827fc14ae1d4f0fcf8777d1489c0e58fffb569301cbc66505c77fd962c2209c348a277d962ecaea655bb287b1536ca088f0e8fa11936ecb1fff43b2a1194131e1ddf63b2e73e4147d87658fff87ba43a9e9cf90e6766d962eca1f650fff82b4c158a1f45197b821857ccae565423287ba413ce0ad7064787a3c109e1e4f0ea787d3c2aee160f05c78743dc2ca170ef2b2c7d943ffe08950f8b854dc131e171f0a6f87b7c3bbe1fdf057b85d7c179e15ef0f37b85963ff2eb450af6aac05fccb0a154c226f99610021fdd3f1087e541236084b04b5b199508ca0a950f4a856d42da64b68e332c20043fba09e90ef482404165a8a64f532c7f74157a16bd4232629962eca0a9d0bee8586c3c361d8b0bc5827ac199609ab1ada85b9439ca09c50562b1b4412e21f91065c6d1962e760cbb0bad85b6c2f8e08fb692261196100215890fb287ffc196acba50e8882c44112209490aa48239c3dce09170b8b8565c3f2e0a570f2b8255d68e2a5854c6285a5c3bce1ff9197b82184ca6617650fb287f142bda289b138d8f594bd8a51e105628205b974b176546d2a4e943d8a9da561d264e96151e0c4f0467ba613874b1fff04ff85edc3f3e167f5ac267697c44adc254e7c8257d31898da58fffbba95734ad5a5854787e7d39f2095ed2d2c30043ffe0a4157c28595b734ba9a50e6b8313c119eabc4d4d2c7ffdfd4a09ff0bdb859fd5789d1a58fff856fc183ae78540229680c97f1fea5f112a73e5b84a1e774d627ba96100215890fb287ffc15a6b4a5055885ac4136216490f248539c39ae0c37049b82adc2b6e17b7043b831dc3dae48390ffc87cdc165a82a522999df4b054b17650fb287f142bda77d3282182184bd8a502f7a52c2b143badb4a5d25282a3c189e08cf4522692963ffed8a504ff87e7c2cfe9444ec52c2cb5d14998a5b8639759bd14b1f650be9b4c9417c60b330b998555c14ee165f041f875fc15fe152f511287fe43c6217650fb2bcc943f8a15ed282197b15364a08611be38536c39b61e671f00b6c9613f25d66cd92ca26c4e361e39049c940bcf62df32584079e4ccf481d325d1928767c10fe8a44d192c56243eca17d35912b2895184a0a250b12824942a2e0a370f4f8297c189215330ae787fe5744a7e2105ee82a7d524a14f72d1999cab524b17650fb287f142bda50432f62827e410a2ce250430bb2444e3609390ac5830643b161eab065c73896a2421d4b0ba58762c1096158b060d8746c12d608dd35e293b3b744b161b0ec58562c3a36ec911f4b72896e212583366388586b644b0b1f0e6fa2913244b0c1d40227889739f2177ed112c7f742fa617e3040992da43b7ddc25ce7c82ffb384b0b6d0af6974843d7dcc25ce7c85bfb184b17650f85a2913684b17656a12c5da5317194258bb287ffc2bfe165705ef8d6543fee17ed0bb4ba09618021f650fffb9e14102a16150b8a92fe414ce1e67742285d6c39b6173b06038561c29b61ffb147aa63143eda15bf6de2be9043d2671fd0a78b63143a821ea1353f76f162eca1fff0462853bb578b1fff59e287edd4a0a0976d9e2c7d943ffee2c56ae285a3c149e154f05a78533c159e8b010f07875dc3d861ff96b7085fb52309d5c58bb287ffd038a15ff0b2b8217c17be1e7f0a7f877fc125e1ff76b7085fb5a38a176973c2747163eca171525fc8799cf886e844c0e2c7d95a58a2e454e7ca9e155f0abcc50f7f858fc2abe0b2f050789a343f8acac54d62a1b163eda66430bdf9410cbd899ac5b719bb2444b96e328e562c2db42bda6e336b3885efba58b17654962fe4143efde2c58bb282da5d989c2c58527879fdf98b9cf90fbf6f3163eca9cf90ffc82cbbd98b0aed5a626b31739f2084d1793a7f63e98bfd010f636d316109a9fd8ea62c2a143ab27ec0f262c231dec0a0cc6e262c7e35768af244fc62c57b52cf1b8c58af6ba313b18b5369041e6631615b2db84f462f3d1470665ec5110162316562a28f4f862c7d95818a171539d095e8479562774e062cac0c4e5a0b87042385d6c2db60b5b065db39639e8b1f650ee28894bee8b0c010be38289c2eb609db05bd87b6c3c72dde1049c6ed16754e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x89f5a8b1b87d410ae1db70e7fb9bd3c3eb176540fa8279d15e981f5e67a82b5c3e9ee6f4ef7ac315c176eb6f505ad85d6c114e0a4d19fb6dbd649aa37c74b7aef7842fede6f58bb2aa3d4191e171f05cf8597dd3ca1f0b757aecbd410c2caf58e76b33d315eb09f933a77cbd7148a0c9ed97ac73b42eca1f653655873dc3f8a8cf57f3ab93d4158a1f450b37ad19413ddccf592e599d3b19eb5ec50be385d6c2e76fe75727ac5d959922169f056287d142cde09ef4c7ac53c42bda345ad47ac76242eca1f650fe9abcd4163a171d0f8e82274109e14df063f875fc199216c97e6287c2c39da9e7504218270cbd8ac8750be387f1c104e0a270bad8236c39b609db041d878ec2e7616470b1d82fec2a8e16fb0f6d9b2ac3bee1fc51be38293572ea0c010bb285b94158a1f455ff885dbc103e16bf0a78853543a820c090af685a2372eb0c010bb2877d417ea16a30eb1874e43e8a081f27a1a05d43aa209810b188263302eb94b50fb27f9d62eca09f96f3afb244ce9d9e758bb2827143eca1df70fe2832d590ea0a4d743a821846f8e09e10ff08284416b61f5b0a6d87b6c2eb608db0e6d8276c2cf60b7b0b238229c2c760bfb0aa385bec144e98750b5fb31d43e464940e63ac7d94107a097d6bda9a30414c6660f0b518578c131a1599040a8b8ec2c619875ae95b7ec3d0ebd1b5443a85afb90eb8da50a9f621d6107aa7b505ad87d6c3db6175b046d8276c16f616470aa38289c12721e3947dab5ed412f98fb5841e87c8c10061df4ebdac20f414c617830b4669ed618021f65041eaa6d416f6177b0fbd85d6c11b61cdb051d8251c2f8e0c3b0f23824eda9e208150b8aa93c5eb6a14d5046a8750412fa08b5053185a33eb6b0c01041e877d417ea16a30f9182d8c3aa2097d04c6826042f82700b0b186a6d612721e390bb2afad4158a176ee8dac2334ba566ad71eb4bfcd5898ab6b50a9f6fad61802721b044c9f5843f8e1d41046d8568505c1b6b58bb285b94158a1f450bb78207d4a8a37f70b0482dec2ef61f7b0bad8236c39b60b5b0eed87b1c140e1d870f2382a9db96a154d7648b3ec3b96b0801725a82755e8e217950b2a82fd43d020991134d652d615d2a4f0f25ac30043eca083d0eb68534c12fa1f23064c8778c3bea1ff50b0a87355c3f209910f82875043b0a1fa10468874c3fe6bfe69042585c6cd78aef35f64899c2b5e6b08010feeab8d4192a0a950b4a87a542dbe17df0a80878f4167ac765065aa6cd63eca9e350e8487f142eca1f0b0e76ab4d57a6a08432f62856d5ff6264070baf6f4d7326a1d5f669aaf8d42ebdad358430889539a6b17651eb4b01c410c20ac50fa2879bc2bdea54505bd85d6c16b6617f782a664d62b12c1353f1092da58da2b4710a898786c105209710bc58332b826b175f197b821857c6b15ed17f68cd933c6b9ed96f4a82bdb5c6bc83505b6ba8d54c6ae635566a82b4c5e4de635fc1a87d934c6b09c3711aa1d9415a608ed1cf5b60d4171dea358fee87cf5984aebd50b76823b417eed8350f5f788d639da9cf905ffbd0d43eca0cb5566a82bb43eda1fc50bdf9a90cf205f435e21a893542c22a8350507ab3146275c4358fb2ab355f06b1fc569ca6e0d62a8a9c14ec1ac7d943f8a9d14f41ac9355506b24fb4700720d6196a7af50bb287d9523aaebd55deaab35415a61f0b7deab3b542a2a3e010f338736c29b608272f6285d9413f217654c5282184c2fe0ac517537ef56f2665fd2ddeac7d943a121fc55eea7af562eca1fdd0be9832f42f861fc304118308d984a0ad30f85bac55732a1d3edeeac5d9569aa09e57aeaa1d9539f2fea5065f7d75615a695d54db28563b2bab846561ca85d95b64a17650fb282185d922cc910f1f82b143e8a156f05f7bad142bdafe64c8eac5d943fba17d30b5e874cdb84a1f0b576aad355dd4a1f3ed76adc504101dced58aa28972dd9aa17650fb287f4d39aacc9104e282b143e8a2ea704fb823dd314a0a4d0430920942f8e1fc7041385d6c11b61cdb0ab385d9c3cce75253b17831cb39abec914c527b356e2821576d66ae73e417fe2f276f4a8283b69ab17650fb2874243f8ae39579ca8845413f217650fee85f4d672aa7550b5e85f8c3fc608136e129759c10c20b6176488562c3b1608cb0af587e6c3da60ac50fa28210c136a1cef0f0f9988582aa1dbed3aac30043b1217650fb2a65550eca72370430bd554bd8a17c70fe38209c144e175b046d8736c13b6173b05bd8541c13761edb056287d143a1eb7950b877d556149af05523c8a3f64cdc209390f1c8229c2eb617c73b70b165332aba1554e7ca4555d72acb297648b3245d0aa17bec8aacdf1c149a51c4d0aac2b4d02a9c1559bfba615302ab1d890bb287d94bace08617648b3244158a1f45522a97b1419860b430be387f1c104e0c27051385d6c11b61cdb0b6d8276c2e760bbb06038269c2a8e176704dd8201c3db632514a2abe3142fde0a4d762ae41542c126ab9462ad2ae4134a0b7129608e99b28ab1d6f5c62831bb48abf0550eb7831bc2bdae8c50526b461330ab15ed28177a156149a592526d2ac605f189f055852699b84f0ae55e0c82ac7f4cb3721d630a6eafe5414167224dfcac76243eca78a532bc875943cca17c90502978936f2b1609255c87dc416e21d410be4875642ccaee01061c8241474cdeb95842197b157fe264070bdf7ce5682164202d9cac2db5a72b1ced4e7ca1b13c72b1f650f45b0e567c020a670f3385d6c39b60b7b0a6d8209c6f8e5ec528f0878e4127276e10bb29fa1d8b2b1765056287d1418ddb9958bb287d943fba17d3065e85f0c3f860c230a9e828cd984a1f0b0e76b20242c5e1ff904fca7a53bd2b14e1320d67a563eca50d70430bb24429c216610ac582e2c3f160bf70ec585e2c10961fc50ea587aac2cd61feb0b0d87e6c2f560a6b0f75820ac17ba17dd064ebdc547c02dc950526a8253b92b15890fb28210cbd8a0b430fe38236c2ece70fb05a482e743aba3dbb04d4856a4146a1d310abc856d413221daf0bca82b34c7ce) (ReplayFast.packedGroup 6 0x160f6016656b7f35a08950f8b854dd6a9a0bcefcd6f7534149a158f6016666b63ecaa1ad60168279c15ae1e8f0b0787fe55e6af62d5bec686b63eca08950f8b854dc179e1ff94856abcd3dd5b1ee90f738735c131e094f0467b00b4159d96ad8600820f415a687655a56a73e417d217e90e6b85a3c131e094f0aa78233da559b2adce0a8763ba55b1f65065aaffc5f6920c4d04218783da95a1ff950c6828e3d95b1f650f6b87fe580998cad8bf6b47155ff1b4ad8f73a9613a95bc4ad04c78253d974a1d8ee256f309539f2c76565d2832fbb15b1f650ffcb7f33d15b1ff90626ab8d3915b0c4d75ea622b63eca1de70ffca81352a9990ad8426bd8b43abda0ad8f8f82d7d015b0a4d7b167fcb62eca15450b72827143d8a0ac50fa28303c3a5e0aef048fb8f35465a08435ff883134177ede750a788562c3b16161b05ee85f743cba0c9d0b04857b5e98a1e6cd196c7d952a5afe2d629682d6c3eb608150b0a85d6c11b60c070a83822155fb20a44ca96c75641812a6e11acc714b63ecafe2d05ad87d6c29b6175b046d8736c2e760c0705438541c1376325137e2877942cca272929527f8b6180232d50ea085dec3ee20899046d8281c1909f62d8bb2be8b413ce0ad70f4787b142c1e0c4d547a7e8b7545a08950f8b854ddbf9a6420d516f10b4112e1d37056fa48b5f69217cec916c5d95045a08610626a2bd3045b17656e16827142deddc2d8fb287f14189a17650b7282b143e8ade7504b7877bcba56974d0faf710b62eca15450b7287b143e8af02d4fe682e5c3d6e882d8626b9bd3e05b0be704eb9f704145e0c4d7fe699d3b805b0c4d6648b79d3ff9b086168666ff37f6920a2eefe6c3135fa999fcd8626a4f33df9b0c4d579aa8f339f9b0a37044782a3c163e1d9f052fb039415a6fbcd69728227bf79b17650aa2827143d8a14f762a68573b979b9cf904bb62f36107a167d53c26cf3616ead2e4e9e6e653582a993cdd026b7733c79b0c4d502668f3615a634a941e6c74bd399a84650fe7777363ecae9cd062ba37343ff299ccc6e6db2ac15ce99cd0bb296495fceacc910f4b82b143e8a0c174c7a8585b339b34a905f37a736107a1fd34e668288c2c461e2305dbbf335839a6cab0bfb70737459a92cd04dfbcb35fcea17650ac58762c2dca1d4b0b0d82f742fba1e5d064ea26142e761f3b0bad8236c128e1e4704c687fd411a209910e987cb363eca17153f178c943259b1f650fe2b7333459b5d2b0bb285b95bce9fccd8fb287fe5b99b34a90f17673362eca1f650aa285b94138a1ec5056287d15a69ad0cd04eb82f5c3fae1ff96466b5f65bceacc910af6822db919b173b5a3285d6c2f8e5ec4e866c7d95de9a1ff905fcb2114139e16cf6ba6974add922c6e0f7a6ff535908a09cf5da68210d7fe2d74d8417a5d3629e215ed0b04a811468b635a724d76ed36ce9eec91664893694105e32515dc2a26147c0249aee9a6c7d9411ae270f0ffcaa3d3869bfb490f0760d3708ca1736fea6c2b6551e9bd4d856cbb533ba9b0b754072a1193da9b0801579a82a05809a8465059b6d5363c6e08df547a655363eca1fc56e26b15362eca0ac50fa2829bd5c9a1eeecca6c30043b121f652f6285f1c104e0a270bad8736c13b6173b05bd82a1c13761e670f6d8c9447c02af8cd726c76243eca0a4d2c92b813419860b432f6285f1c3f8e082706138289c2eb608db0e6d85b6c13b60bbb06038269c2a8e176704dd8799c100e1edb19288f805d8a9dc4d8400856242ecae6f5058885c443e2216e50a7287394158a1f450e988205c142e1d4b05a58762c2f160bab04d582934cb7242a113a797b15c09b918d52a26813610c2968ce026c7ffc15620c37055b856dc2f6e0c7743c66be362c124ab90fb882dc43a8217c90eac8599418720b050f8a61e362ecadb8d04e287d5bb71b1f650fe2b463416865ec50be387f1c104e0c27051385d6c11b61cdb0b6d8276c2e760bbb06038229c134e15470bb3826ec3cce08070f6d8c9447c0237c70526876242eca1f65056287d143bae17d7482a8582518aa260ee8c6f97d53d19918d85bd8d2acf41da18d85bd87dec2eb61cdb053382a9ddd199e8dd2fab3a33dd1b3e015746c29349149ce8d8bb2ada34c2fef4a4db46c5d95e0aaf4a4cb46c7d942fa61fff794682f8c166617330f2b8555c14ee0aff04ff87fe5cde9f28d8fffb7434107217d90e76b52343c2e1517051b8767c3f3e0a5f04e197b14144ebde104ed9fe0c29edd48d8fff9458d091a0a570ea7bcfd3091b09c34f86830043b1217650e8882a442d2209e70ecb8215c18ae1d572f6287f1c11b6674f05fd87be4e7821fe6cf86c5d958e1a08e70fcb8255cbd8a0a2704ed87b6c6f8e09c50e7371c362eca9b0d056b85adc3b6e8af4cd86c5d95e61a1f4f0abf873fd15e9f30dd186821fcbd8ad33120218289b461be6f505e18793d95e9fd0d840082205d419dd0d8fb287ffde01ab80d7f06b9434146e1f9f052f87fe59c19e50dcc868239c15ae15370b5b876dd148a1736cc86c7d9439da4a3335199458d981a1ff96706873fc12ae1f4f0abfbc914117dfe0d85128245c191e171f04cf82e7de5e9ce0dc906b98342dda3eeb189d82fdd5dc9e60dc3068567d706a089ec306c2004a2c6aa0d044085e5dd41b8465064b6a836196a1fff3519a5bd551eabde10ffb648362c221ced6a069458c94666a336606a103417861e4f5606e2914167dcc0d8fff8753c11fe8a450b9f750363c2e088f0e8f8567ddd4a089ec206d28ccd466a8f4dc06c744413ce15170f8b8765c10ae8a45054b7c037a01a1ced67fa740363eca1fff05128245c191e171f04cf82e7c2f3e085f0f2f87fe5d5e9cff58bb287d943ffe9bf50e888239c2b2e1f97052b8255c3ff209c572fa8739b37eb1fff69fa8753c3f3e1ddf79fac59fc11feccf4e9fac7d943ff2def556faa27d42c3a1d970b5b855fdd06ae5f569986b7d62a2e0a370f4f8297dd06abde10a7bb97d66f8ea5f585ad8536c3db6175b0e6d8276c114e1e6705138f8046045)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac56606824bc2c3e14ef0a7885d943eca083d4d8e82b4c3e16d69d065abe0f43a2a0b150bf283055a5f2b7f106268562c10c21d8b0b0d85f74193a15ed138d8a26d088a1609672c88cb5c98a42ef0b9d832ec2eb616db04838749dbcba0bd96dee87914150615c2fc1ec5d94107a9b1d056987c2dad3a0c4d6f3aa81342b161d8b0b0d82f742fba1e5d064e857b44e3616091a2da95142e761f3b065d85d6c11b616db0f638331c3a4edbdd0ae185a0c1506156cedeec20f411aa1efd0e966af763fba17d36c4ea37743e7a0bc30f9985e5c10ae09b70edb8253c173e1cff065a85d95ad3a17696456637762eca86ed4d8ea7b7417c61557043b829dc119e165f057f876fd53ba09c504076a7762eca1f654d8e82b4c3e16d69d0aa287b943d8a1f450562854bc3c3e9cdd0e7767b762b1217650fb285f4d0dda9b1d056987c2dad3ac4dd0f0e82474132e1d97065b85adc189e099f043f855fc157e0cb5566e857dc2a8a1ee50f6287d14158a0c2f0ff782dbd39bb1ff971e6b4f3359bb17654d8e87c2c16d215dd0b0d8762c2b160c4d56fc71377f6bae75d686e873dc181e17f70e7387d5c3aee2e45564eae9757cb9d0dd8bb287d95363ad69d7bae8245c186e16370b4785e7c3cbe1ee50f62b51b43b9df75dedae8255c18ee2e45752e79d763b1215c90eabb6d7415cdfb5d8bb2827153639db5d860085d943eca9b1d056987c2c2a8a1ee50f62ba1b55aba0a410e888539c18ae0be7054b87fe4149aaa2cd6aec20042eca9b1d056987c2dad3ac95d5cae87c0411ce1f977f2e8325b72bbd69d752e82ac42b6ecc9d0f6b725762eca86ed4d8e87c2c3dce1cd70b6b8553c2f1e825d59567f976189a88acdf2eea6743dedde5d8600820f5ad3ae65d04be82d6429a61e450b1c8542469a9e65d8600b5a7419321d936a62858e374bb1f650ffc89c3d3639ea5d8bb2a1bb5363a1f0b422e85b5c2a9e14cf0bc7a0975148a1d8ec12ee6c7439da17650fb2a6c743e16c34d0fe2831344b96674f0fa282b1410c21f0f4ba682c3b08bb1f65041e87f4da33adf9d06098284c2c261e13482e87fe5453a1d2ec82ee6c7439da17654d8e82b4c3e16d69d7f9677e762eca9b1d0f85aee75581a9b1d0e76a8a743c5e0a4d0bb2a6c7415a61f0b6b4ea7f33773b17650fb2a6c743e16ed9d514eace743ff2ec9cd9cec5d95363a0ad30f85b5a7439dad2e50fe7bf535c79a0b8d77e67b6762eca1f654d8e82b4c3e16d69d54ce85be43ff2999d06269c8fc39da08610526a0f33333b17650f62a6c73533b17654d8e82b4c3e161ced4056746762eca1f654d8e82b4c3e160bb70b3ba8a7413ae1ff90e7683135015a17654d8e87c2d0699d69d841e87ffc112a1e7d0b8b824dc3d1e0b1f0e6f8277c2bbe0bdf041f830fc5c8a1f65614e87fe42f9ea29dcbc2a6c73853b17654d8e82b4c3e161ced59e6a82b3d93b8a450fe76b27616ea849ce64ec7d95363a1ff90e7685d95363a0ad30f85831357a99849d8bb2a6c743e16d2e4ec4ec5d943fa6161d04398565c172e0ab70f5b8213c149e1e9f0a6f82b7c18fe0a7f0ebf82dfc2ed21f654d8eadc743ff2978505176dc762eca9b1d056987c2c39dabfcd7ea682e343f1af62d0a9f66c762eca1fff7a0e82da581caa5a543b2ad2b5858a17650fffbe4755a3a09ff0bdb8777c2cfe08ff691c6b477aa3a1cd704c78253c119eb404ea8ec5d9565cae2256e12b1d95984ad238fc8ec7ffdd23ab21d65e687edbd23b0c010fb2820f43ffe86ed05f485fa439ae168f04c78313c129e154f05a78233c299e0acf0bc7a2c043c1e1ec30ffc82095230a0a39744287fb416f61f7b0bad8736c14ce0aa76a82aba355bf26e330ec76c8763ffeeaed6e0e85edc3bbe167f057685384189a4314ee0ee73e5179ab2e57112ba7942c7eafacfa0ec5d9575da0c010ec487d943ffe86ed5ef6827fc2bfe16570bdb87edc3a9e0b4f0fcf8217c3bbe0bdf0b3f879fc11fe14ff0adf877fc3fee0c25060e8b915cf0a922568d2820542c2a171525fc824bc14ce16670f338259c2eb608db0e6d8276c2e760bbb063d8536c3b7683ed2f1785f2410124dc167c260fb63ffee8250b9f6f7b7b3da095f0bff85dfc17fe1e770b7f87bfc147e155f0b1f825dc159e17570e67ad0945c8aafacecf6c5d943eca86ed0f45a9bb5320a1ee90e6b82a3c2d1e098f06278253c2a9e08cf0a6785e3c3aee0c25060eadbb43ff2d4250f076dbb7150a91850f61a02143c1da6ed8bb28293d258986ed846687db535d9baed8f7385da54b099aed908ab2bb3d5db1fff77c2853fb95db17650fffaa3b4144a1517041b828dc151e0b1f0f4f8567c3b3e1f9f052fa63b415a61769062685d943eca15457436827143d8a089f0a7b8573d409a1ff962a6663b62eca176960726a3b62b1217d30fffbedb43c3a091d04cb832dc3f1e0c4f046f87efc2cfe097f0bb285da5c44a15dd0b0d8246c3b16084b0ac58746c12d66bc50626bbcd3f6db17650fff855142dca1ee54ab6827fc2bfe0a570b2b85edc3f6e1d4f05a78217c3bbe0bdf0f3f823fc29fec02d0effbfbe43ffe8cad0ffb853848afd956d8bb287d94107a1fd35736829f42cfa0be306098284c2c261e130ed982ecc12ae1d57063b859dc3e9e1fdf0e7fa9e1415a61ec50e9787fe5fe59ae6d8bb287d943fa6e26d04398565c172e0ab70f5b8293c15be0c7f053f875fdf98ae86d056987b142a7e0a2f0ffcb9bd4171af62cf136c5d943eca96ad7756a51b417861797042b826dc3b6e09df0b7f87b142c5ed46d8ffca20b328dbe86d6236879dd50d9c46d8bb287b1550da14e7049bbb2b4166de86d85baae0d350db906d048b8323c2e3e165f6016ba79320dbcfad05ffa96950ecab4ad0f7f828fc2c7e097749f8abeb7b15a0b2ee7d6c5d943eca1fdd04e287b15375a0abd0f2b8555c14ee083f057fba2b42a5d9bad840087d957b5a0c810e888239c2e2e1f970e738779c3ff20c4d5026a5535fa19bdadf6d68793c3dbec02cf6d6c7d95335a0b8d4ad687fe4179e) (ReplayFast.packedGroup 3 0x9b1d0e7685d943eca1fff4d8e82b4c3e16d69d725e87ba413ce14d7056b8323c109e164f0f278753c3e9e15450f72827143d8a1f450562ba1b42aee160f0b878743c2b1e1ff971e6ab933c97b08010bb287d943fba1fff4d8eb5a750e7a0c95054a85a543d2a0b170f8b878dc2a6e098f0e8f85c7c11be14df0b6f87b7c3bbe17df0fef854043c7a0b3d065aa6674179e1ff9062685da53669873d8bb287ffd363acd3d05128545c106e0a8f0f4f8567c3f3e1ec50fb28573c3ff217650bb485d95363a0ad30f85b5a75c79acfcce69ec5d943ffe86ed4d8e87c2d57ba09ff0aff8295c2cae17b70fdb82d3c10be167f0f3f823fc29fe15bf7dae87fdc2a8a16e50f7287b143e8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 23, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 4 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107)) (b8 : f 8 = true) (b22 : f 22 = true) (b28 : f 28 = true) (b36 : f 36 = true) (b48 : f 48 = true) (b103 : f 103 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 45, 57, 73, 97, 207, 215] := by
    by_contra hno
    have : (neg 8 ||| neg 22 ||| neg 28 ||| neg 36 ||| neg 48 ||| neg 103 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 45 ||| 2 ^ 57 ||| 2 ^ 73 ||| 2 ^ 97 ||| 2 ^ 207 ||| 2 ^ 215).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h45 : (2 ^ 45 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h57 : (2 ^ 57 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h215 : (2 ^ 215 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h45, h57, h73, h97, h207, h215]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b28 b36 b48 b103 b107
