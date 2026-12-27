import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441080778755) (leaf 12645390409731)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715))))) (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 13745036271621) (leaf 40133315338245)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)) (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716)))) (.fork (.fork (leaf 118482109776547054372307076) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 9346855575561)))) (.fork (.fork (leaf 18143082831885) (.fork (leaf 26939175854093) (leaf 44531361898509))) (.fork (leaf 26939175854089) (.fork (leaf 44531361898505) (leaf 18143082815497)))))) (.fork (.fork (.fork (.fork (leaf 44531361882121) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861)))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122108149311589196837830788))))) (.fork (.fork (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))) (.fork (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (leaf 47832447000599) (.fork (leaf 30238650327047) (leaf 47830836371463)))))) (.fork (.fork (.fork (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 101715094462601))) (.fork (leaf 101715094446217) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (leaf 1946378251) (leaf 6107144219)) (.fork (leaf 2080595979) (.fork (leaf 6107160603) (leaf 1812094987))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (.fork (leaf 12550643867) (leaf 10671579283))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 10403078283)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 51129237069845)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528894341157) (leaf 55528357404677)) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)))) (.fork (.fork (leaf 99517413499013) (leaf 125905692565637)) (.fork (leaf 126945623585576177102004386) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811120682653817520134) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1417261) (leaf 59926403964965)) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 130304812884139))))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))) (.fork (.fork (leaf 34637770743847) (.fork (leaf 34637770743823) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033))))) (.fork (.fork (.fork (leaf 35737416622097) (leaf 35737416605713)) (.fork (leaf 132504104607919) (.fork (leaf 132504104607917) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 31339772698647) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 105015642841239)) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125908377182341) (leaf 136617030286625992909299906)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 56630151012359) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 137221566956385805480247430) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57729259986953)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 128106595147973) (leaf 110514274869385))) (.fork (leaf 128107668906183) (.fork (leaf 119310502125705) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 42336231399437) (.fork (leaf 59929625469003) (leaf 51132458688525))))) (.fork (.fork (.fork (leaf 59928551710733) (leaf 44535388872717)) (.fork (leaf 59929625501773) (.fork (leaf 51132727140365) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43435743043599) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 131406606491847))))) (.fork (.fork (.fork (leaf 131405532684431) (leaf 131406606491791)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523155985))) (.fork (leaf 44535388905489) (.fork (leaf 123709085573321) (leaf 132505178595529)))))) (.fork (.fork (.fork (.fork (leaf 132506252353743) (leaf 132506252353737)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 51132995624981) (.fork (leaf 64327135158341) (leaf 51133264076821))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 1761367))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65426781003847) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068487) (leaf 122609976533143))))) (.fork (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 1794139)))) (.fork (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811))) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003407855771) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)))) (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961569) (.fork (leaf 123709890896033) (leaf 123709622460577))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806307)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15772442819)) (.fork (leaf 16309313731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))) (.fork (leaf 57731139264549) (.fork (leaf 59930162520133) (leaf 59930162520101)))))) (.fork (.fork (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 130307766132963) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 61029808365607) (leaf 65427854876743))) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840))))) (.fork (.fork (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)) (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873)))) (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136905372803273))) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))))) (.fork (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 1941613)))) (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))))) (.fork (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 69826438291503) (.fork (leaf 61029808201775) (leaf 69826438094895))) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192107185) (leaf 132507192074449))))) (.fork (.fork (.fork (leaf 132507192074417) (leaf 132507057856721)) (.fork (leaf 149916247450678124873580752) (.fork (leaf 149916247450678124873580720) (leaf 149916247450678124873384112)))) (.fork (.fork (leaf 149916247450678124604948656) (.fork (leaf 149916247450677025093320880) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528305913909) (leaf 68727329300565))))) (.fork (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 2023543) (.fork (leaf 69827109511255) (leaf 66528440279127)))) (.fork (.fork (leaf 66528440148023) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528306077785))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 136905775554793) (leaf 152334099125940578825339096)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615707) (leaf 8523833459)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 70927023824991))) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))))) (.fork (.fork (.fork (.fork (leaf 69827243663455) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4292893) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749)))) (.fork (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987))) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4243773)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))) (.fork (leaf 4227401) (.fork (leaf 4276553) (leaf 4309321)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4227433) (leaf 4276585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4325761) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4456847))) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871)))))) (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4456895) (leaf 4489663))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4407763) (leaf 4473299)))))) (.fork (.fork (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4440549) (.fork (leaf 4473317) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4489709)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))) (.fork (.fork (.fork (leaf 4424177) (leaf 4456945)) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181)))) (.fork (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))))) (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))) (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11678081070) (leaf 12080734260)) (.fork (leaf 12214951990) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 745483)))))) (.fork (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075)))) (.fork (.fork (leaf 11543928876) (leaf 11678146606)) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160))) (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11678277678) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))) (.fork (leaf 1794211) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))))) (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284)))) (.fork (.fork (leaf 11543601196) (.fork (leaf 11543666732) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 12550783022) (leaf 11677491246))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 14698266670)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12550832180) (leaf 113261777895476)) (.fork (leaf 12080341044) (.fork (leaf 14698315828) (leaf 12550848566)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 14228611156) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 16107044923))))) (.fork (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14228676692)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033983072)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16644595832)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952)))))) (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 14227824724) (.fork (leaf 14698578004) (leaf 123159530176596)))) (.fork (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15033172059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (leaf 942171)) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))) (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16108052592) (leaf 1990763))) (.fork (leaf 1925235) (.fork (leaf 16644923512) (leaf 16107069552)))))) (.fork (.fork (.fork (.fork (leaf 16309420144) (leaf 136355548954736)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 38924746820)))) (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39730249820) (leaf 39864483934))))) (.fork (.fork (.fork (leaf 5702213) (leaf 5784249)) (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6267475))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x14c24303cad1f4513b4c19197409afa4bb520a44d786079144c8ffe294b01d810952520a426c013640a3c0516028c828dc1e3c8a27465d01c841e4c0e86296b81d081e360788076f83b781e4e878903c801c880f1c0f1603c511c4508604e67478ba84e019768cbe4330215c4451a865e065f8198419dc067a033a4e1e831601c881dbc0edf07ffa3c6c0f0c878543c403c7c0f12079003c701e481e2c074203c501794a5780f1742b7010c0164c31ae23a221e310ae121520a92057115850abc495ce31cc4fe901c210d600e26295322c5c0b2a4fc865fe81e315592844e042d9399d43a2ca32197d0fff5146b1c6116ec8adb02d491aa4a52e8b1f078d2113810b64e6750e8b28c465f41e2a3a2411e01d0c0a2747ff12704a51c87210391528987ff039981cce0ffe078f349d8a50a1a4c1b1f4d4287ffa15240adc0a2744ab83a180e440f260513a3c9d1dbe1ff6027c8f8f40f2114161dbc078a0513a3ffd0ec08f1f03c481e401d0c072203c703b7c0f240f2603a10255ca2328b1702cc8f1b50adc496d5670a331d25f6b37a09048a27463321ff81ffed22f2905a2cdc0b380b3b02cf0397c0e620751075301df01df607b403e001f840fc407e60242824380c68076844ab94465162e495542cd0f0210a6007e842b71254d085c085f0803219781a4c0d2e035081571156ed20455f304004513a293ca440d22329142203a90952f5515b4057103a101e2a90641001080a0406a423521b25eaa2b680e421ff69df504ac038f038fc0e800774077d01e041d7cc6e8a2330ede25eaa2b680ae2074203908f99478bc1e228cac2899095251db421801c841e3748061ffe8a66030b057987ff03c790f140a274c0f232e81dbc51f6474781ed40f7347ce1e3e079203a151f283c402899144ed195452781368136c1e27478ba3b7c1e4c057128f2a279e8f0c3ffd42704e46456dc9f4a8ee927d1162e4adb9f910fff456dce568c0f21c841e3e2d1f4513a32e81e360ede03c501d08144e878828caa293c09b409b603c803b7c1e4c47104513218b013ce51b1473b01d701eec0f8f07e701e95a2a48b1728dc215c0898e3ebe1ffecdd4456d815b81f5ed13b24c58fbba8d413b557cb44e56058b924c095960e860723cdd487ffa2b6815b6056e058f83ffda33e8e47421f3d4e858f83a18a3323e39272b12b2e6ea43ffd15b4056e25c60f17878f8289d0b788c6643ff1446d170c0b87060d81838183c0c1f039c839d81d6c075c03c103dd81f1e0fce03f702df80b80063507efb45e1162e5152288d0eda82412289d1ffed15c076d2255ca232c92f64ada15b892a685301670a32ed197c8660432f032fc0cc20d2e034c819d00af28b47024522a5c0b08849e0b050a26423c012a4a2a4d156284e07f28513218b013ce511ea2970fff676aa2b6815b6056e07d7b2e187cfc3ffd898c325d07d7a15c0a2720fbb689da15b808aa8454591504ddc10f62107156f213787cfa16565c343ff81ffe857424c39421145ca07a542b7023dd1f3ecb86466f32ac04378065e0fe90346c0d300d3725fe81611160e8f3a4543a2d69087c044108a307fe0218136ea733c1e2a88b4255c9a84be3d056d448c876f01c840e840a2667baa11e009520f2607ffb42bc9daa8ada056d815b80f2050d303c621005120c8b7a4633a1ff8a1ca8826039001d040eec077e03c022058171e077843c22682433e80bdb03062306935dcb6ec030101924354a06404af123899122c05b00358232b83ff143741f3c87cc03d803dec6ad2b3fd0fa30a274c0f2d5e4a1aa873207538af15149cf8720e44078975d507fe031601e451dbe07222865a1d301ebcf8d21d0c50bb43e623e9d3f0a86fa46fba1ac01ace0d5f06fd81ba820bc1827442d02c7e5c8cd06c6c8087b018cc2a7c5341219f4036521ad80e2c05e50ccc0c67858b83b7c303c87902844942601e2c509d284e01f450ebc0e7a03de01fa4579a85710fe92abc66ea410c23844165842708430154c2ae387ffa2b6815b6056e26df289a1442e508f109807d182cc01d781cf407bc03f492ac0fe9428990c5809e7039103c5a841c8c4a61dc3a18a0583e39078bb3f21a04c057102ca93751a09405e503c703c690f122af10fe912b9ca0de078c65fe87858513b3b149d8623124e8c8216c9cce8cbb465f21989198e8785432f032fc198c06641619a337819dc06a6067d0343c0d08069e06b3837f894d8504e04db83c39a09e4e771e1f06245779048242308743455ce23da9260885b2733a32ed197c86604663b3f210cbc0cbf0330819900cd40cee067b033fc0d14068c069301ab00cd20699033a019f80d2206aa034f012f83a324db69eff0fff456d02b6c0adc078e03c4d02584cbcadba7c093fbd9cce885e0228032ed197c86604663a1978197e06610332033b819ec0cff034501ab80ce8067e035501a78097c1d1928038b3790b2a078c43c333fb83c2c1209144c85bc463323ffd595a3261031b21711188c05da27fa8ad2d65e2898742ad028689d36259e09048a26428a014040ca48b57091549309fd74ab010de07f4a5fec10015d6a44c627c393e3119bc8cdf4338219c90cbc0cbf0330819900cd00ce6033e01a400d3006a806ad8199819de0cf703448349c1a5e06a2068b0353c154e1d1927cfa100811b64fc6078ba165478d412090b788fff67d78114510f60ab602ac812299cec4fb4430a018b90af28bb602c0018900974bbd2144c8c66431b2281c1434cbc608008c6643ff03ffd11360422109ba22f864940b47031b231180c5c8584430b02bb8e8bc1001090485bc47ffab0f089a6880f42232f419127c093f02300299c105e85ce02e2212c9188e05da26570400447ba11f111b64b1789a70cbb432f0337811ee88db226bc4d384cb92de878bc12090b788fff421f10f5564d0bb9802232841c127ef21e9ed04f6b076f83ffd9df48ada056d815b88e248e568fbf1ff647ffaf8e9e36c265c9e16cf62458b87fd997561d821ffecefa456d02b6c0adc0722279093d480e7c0edb076b81d940ed20ec703b32ac8076741005120c8a2747ffa1554112c095726a12104808b408b60248012440eb00eba020502068122e091b074da3a792916b271038421c250e14972744bf81ac00d640d6706bd0375c1bb60dfb06bb81b1008920554082f021fc6dd288fe51a504ae009f2085a139a93c7df8941d049a843afe080289064513a255c9a8484120248012440eb00eba074da3a7929168e164b93a1ad00df80b7742d313bfc3a841ff80e70075a03b633c109df48ada9b8d07fe07ffa16649dfc856e1f3d0b1a95bb07fe058b82cb89ba7374a1ffc0722277303c79303c8a27465d03a18144ecee903b02255c8ad80a2744ab935098ac12b2e1db687d842b84d42855f83c98144e8ffe277032704c0f43b7c303cad1f43c48289d9db289570ec10760474301e3889192e8a144c84a92725a18b013ce0722168fa289d9d968cba303d0f2603c801e38303c878907434ebc867333b0433a41aa10d54865e0330819a80cc04e6764bb05bc43ff139749cda899727392216808604e67465da32f90cc0865e065f819840cd40cee067b033fc0d14068c0693034b81a7c06ac034c819d00cfc06aa274e22df80b8017a23a333a6a8c5a122a1dbe0f17478b015c455e22b0a238927f4816ec8b7742d4816880bca0a276737a359c0dd40dfe0553215495d488a5f053b81c210d600e26235483c690b244db603c2b39d01e1ece760787213d5f8a41184185c2bda08dc06240b0b2cfe03c9078a673741c29fae5131e6f1539a17c6204300f14b19dc3d2d39927314100110bc085b101f0f9f42b8ce5ea72f215c49596cdc70f430b1f9bad0a27452781368136c3e5a076f9393108008fff6263a217810b6078643c2a203d088a043e5a154acb93e92f1003c9060795a3e8f260200337808e8c885e042d8203d19768cbe43302331d0cbc0cbf0330819900cd40cee067b033fc0d14067a067d01a080d2a0674033f01aa80d3c4deb66f681e401dbe363e26fa812f80e440f162706137a01e4e8789024122899144e8e86078ba1e199bee8bdb02d11181913dc04f80787a3c3908dc462d024521429109c1209144c85bc463323ffd087c43d55656811100c6c848a42808ad2d130e85f502e22259d17ee04f2022f01501bf6d1c6117b63c5e144c8445168530f5442b4897b050b8be8a1e8c789d891a7c8a9596078c43914c9a879ba3d1d0f9887e94fc2a2f6e38ed2b2c8ebf1f320860445503c8137550e4007900513b37550ee289b69b330e869ba904308e234dc4303d4add1f750a2643ff03ffd0fe2a10342cd016580ed88fba4254810c2650411166cbc1ff89a841db2144ccd0426a3212a40f144dbb0f1907d951342889554c41e4a6dbc32ed0cbc0d3e0bd14db10f0d048247ffa10f887aabb98452f0400451323ffd088a4d9726cd2217810b6080f465f219815a148cbf0330810f842b48cfa0341019f8142e097b21e8a2d5a393d1c341e4c079099490a2644f3935b892d84453256f30f0c884a1e291ed5122080cd48cd6466ba19b10cbc0cbf03308331819cc0679033e033ec1a0c06a806ad8336c19de0cf70340034681ab40670069f8345c9ade097b192f2c76c09b913e289b63ffe08008a2642de231991ffe885e042d8203d19768cbe43302331d5a14865e065f819840cc8043e10ad21a281a4c0cfa0341019f80d54069e050b8cbc512f6099f61e8a2fe817f6472742e2218d90ac20b9b02e60191455bd34350f144d4003b02289d12af2e8a9a763c4b5eafa6931925f2b767c624d34269b878a65ee4306c0f0407ee92f905bc46332b385085c0cbb465f219810cbc0cbf0330819a80cf40cfa034101a640ce8067e0ffc934653c528c1e060f81e95088a441a45ab014f02c141d81144c859a07a72111487aa08a7620d225ec142e2213423843d183bd03ebc0f7c4788476722cb80b3407d265ff87d9855f9331d0ae84cfc03b02289d12ae0b2e974504004513216f109524cec452b0295c0f820f3f66778f8440a984cca1ef50430264d216547bd5338908604c9a42ca83e7c144c859510eba1e8513cf30a6144eacfe03c913359149e09b62386a78a499b0474c992f059524980798879301e40999e4cd142cb0f27a3f621dda383478a49992322a03d0a3d1c0b2a67ae144c89e7898d0a264513b32c9149e4bd5425481e28997c079299791e2765330f1a967f03c6999708f26996d44552619130da6321325d92604c34261b078a03c90289d98c6894e04ab81d81993acc9f42a4810c099460790264783b7e38343ffd0f4c87de4298255a909c330f2618c3c980f204c990cf60f179f18878a664ac67b00ef1310a7c62043023f6311541e7ccc321ecd4c8d1f1c8f968200228990b788c6643ff131900f42cc34442f0216c101e8cbb465f219810cbc0cbf0330819a819dc0d260350819e819f4068206a3819d00cfc06910553885205a14c3d510ad225ec142e099f6463217680bfc86501794097682184931a627a1dd81dfe0f0603b923bdd98b00ebf65d12166895ba1e12144c84a925330c8a98fd8a13324c5913f4404ed6561e4c0790262093109988c0f6623f6210c097443b3e98864bc7421846e6a5d14c039f1dbde6a603130c598781a4c423c21bda56d8786917291318426608f7422a284d48ec0337a9260496c1ed548e2851323d197896a1d742548279c985244c6645504004241216f11ffe885e042d8203d19768cbe433021978197e0661033501a280d180d26033d01a081a8e0674033f01a440d540aa70e8c930243e1c048a4e9101571173614d61ffe843e044bca4ca600886f51e34c93142184bfe82cd12de4793d2b743d152b743b0c319d1ffe8555060392fa91bf686fe46ff21ac00d640d67038401bb80dd807141619a305d0aa8054e90430401448323ffd0aaa105e18e5321f90e1086b006eb8376c0aa83250112fab2283b0216685e108ebb07ef01e101fcd254e144e89af05278149809b4078a03c701c881dbe0f2625e181c841ffc4bc61e3d4ba20ec11ff603b023a1a5d143ff81ffecbb7439a01d581d5e07ea476b32e890b320f9b42b73e65a5d083a185a3ecbaa458b81c840f241e2743b023c6c0e84078805974b78839083ffd97440eda03b403b181cf63e3a0ecd3e3d7f03054925ce03a185a3ecb940ec10ffe071b839380e520e66439a838e976f6fda6144e895702ccc5508513212a413ce4b7703c74b85a263927d10b2a49300986b2b6c3cd42afd59052e000f12040042412dbc25bf4289909b01e1a96f844c70f190abf1590216540f0ccadd1e350a2744cb813680f1c078915850abc43fa407210200a2419144c8b7a4633a3ffd0aaa4b3f45938b28416ec8b775584016b816bc3e384493a1ac009280b4f03740381c0e100640438a2359c1acc0dfe082f11d50183485fa42ea0154108500827420a12d1d09b21e161ffec75e03e921e653fd2043e0228b1d81eacc1005144c8fff42aa8bad4898c4b1b42ba08c480bca4ae7238921e31153c0c071613a1c210d600dd706ed8155015aeb25002200209d96468418026ccb1f822a2114589f4043c03c2a1e31180e21bc90fd4afe023e222e8962c3c6a5d4a841e16f48fff42aa8165416ec8b776354a16981c4c871443580359c0de20e0703840377c1bfc0ae7082f0c728183485fa429b02e9c57f416f116f48cde432f01a580d30057202f283c690b2a0b7645bba16a48d52bc39071321c510b8886b006b382e5c0e100dfe44d50d5f46b321ad50d600d67035b01c200e28070045631fd41fff0fff5f1d127c594924acb254b83b7c95a407fe03f801d6a5664289d1ffc4acd43aaa32ea4ffc3c9895672b1a0ffc0ffe0d2107e9164303f5a144e87fe07ff01e4095728e67439c238ed0e58caa2065d0255c0b32571a1e2e87fe03c8a289d5a3e8cba93ef0ffe056d12a9c78f436390d9086ca43580359c0d6c070806ff01c58ccd41ff80f2007914513a32ea4fcc289d149e052803c801ff80f22bc6d039103c580f1c078969fd04004513231991ffe89e7042f0216c94cc880f444f032ed197c86604663a1978197e0661033201a980d580cfa03410351c0cfc06aa034f0746494d848c644bdb29c80c5c8c46031b22d180a0405f60c8d05bc4633218500c2c06365bc805c482de2177012ec85c443120185831741001144c84a9042f0216c101e8cbb465f219810cbc0cbf0330819a819dc0d260350819e80d040d47033a019f80d220aa710a40b42987aa215a44bd811b10aac3ffd157e0adb0222860791ffc4a3c078f2289d1974363e079303b7e51741001144c84a9042f0216c944e880f50ad232f9142e0b560236032fc0cf412861d0c07220513af1b40ec0878904abbf6e85132fdd07ef42d0a0453afdf03a32066a466b219b10cbc0cbf0663033980cf2067c067d81a040d2806800693835681a2e4a0404bd928310a2b12c208008a2642de268dd64bc85090210017704bb4289988308a171dfaa1461e42c2419144e891f162701cf912af25f60e440f175e3683c580f1cd06e1d0c0722078b3e1c8200228991ffec9cb4517828d8147c1d19644101aa10d5286aa46ab2355d0cbc0cbf0330833180cc8066a067701a080d320d470330033f80cec49d00407b23bd0884097b421f0451824123ffd10f404514443a2628c0f2289d1ffc0fff64cc21300087c49b724c59270119743c7a1dbe0ffe03b023c79144ebd960d210255c0e4525f6144c8fff456d91094088a2cfe1ed5110617ee82d0a1697a253c142e066a466b219b10cbc0cbf0663033980cf20cfb06ad833bc19ee0680068d035681a2e44bf428c3bf587ffb24ad15b40adb0f911262c1e4c07900513ab47d19744984075fc9888513212a413ce8baa0ec08a26425491e2917541c885a3e8a2744ab83b7c1e2e85990743455083c5010010904bc6d64b6a1014086c086e039a01ce41c74ad2f42cd019a93fb01cf21dbd259209048fff434e234ed3ef8865e0330821ecbe5c1d081e3e495324aa9256c92b21ff45784016583b743b69165c3eee144c87881f1ca28ee42ec1da1165c1f6a09048a26463323ffd0a60493b42ce016780fca063403b4216680fd0c94342600136649641ff81ffe9e2945e701a710cbc0d260350ab0e83c411c410f240a266498a28ec3c52869c432f01a3a27e4b3f8f14d24b47ffc3b690b323e7e0980043e7b2d0a26567f0f6a8921a851c051d014540a30322a4335233590cbc0cbf067d81a040d500d5a04bd924310b788c6647ffa1114642e899f45dd02fec0b88863642fa2b75a45f81001144c85bc43ff03ffd91c4894f051707fe519cc8ce7433a219d50cbc0cbf0330833180d420682034c8351c0cc00cfe0349025ec154e48ef0407a856a463c10010b788c6643ff01108918c899f42ee02118084805fe4328019382c2c16f11ffeb22a4335233590cbc0cbf065d833ec0d02069006a301a8812f60aa72466a1108918c85dc02e22299a2d9410010b7887fe07ffa203d32740a6764590a2642de21ff8133c899b42ed014302ff4100109048a2642de23ffd88a648820222922706454866a466b219b10cbc0cbf0663033980cf2067c067d81aa01ab40d1704bd8c97963b605dc02e22b18112ec8a6602e601450108c467289bf0a2642de23199129e0a2e028d07fe519cc8675433b21978198c0664033501ab019fc0d571697a25ec42b4899f597582fec0b88863642e62b758513228f83a32c85e64bb0401448323ffd0aaa2c3358e62359c0e108709438601ac00d640dd706ed838981b2e06d407178155064b23250112f8209d124eb25b0ce8a17e4169e0c9744cb224dd09c4188636421aa23c52869c432f01a385e028760459703c6914fcf8ba0b788c666423a1838183c062e43532353d0cbc0664065d833980ce512c60800848247ffb20e155e81e2958d3a23dd0d388d3b4210823580cbc0661033544da83c62319d1ffe8555240fa3c5d20bc854e03c2a1e191bf686fe46ff2301c0d6006b206b381c200ddc06ec038a0305d0aa805f90bedab8e878ba10050904890645bd23ffd0aaa21bc02ca81e151e34878651728301c45742c3358e6223dd1ace07084384a337919be8dfe035801ac80cbc0cbf06eb8376c1c4c06d40673019e419de0554112f8c9643fe032500493a1229104e887e020a0c96c426e0b964250a15140b52ae3a144cc7cc44a7012a40a380a3b167f0b47d8b62c7e162b60ebfa3e911f750e9847c91efd090663eba12440eb80e9e4f14af82a3c42f8f47b468eda03b4bd9f8200a2419103c04100493039da3e5c17963e3c78a48f1ed5a6144ec6070ecb4784168fa2419144c8b7a4633b1e91167c05a0039901df81f0c0fa74fc2a1be91bec86fc435801ac80d680dfb037903858584e060c460d23d1d0c000be7026c0c8a9172cb22845d38a4b17b1c28998f2284d8026c91d2c1dbe072223ca03a188f10aaaa4cfa068240c189e890c4799c983a603df957161e8259fc07228ecb0a27471da255c286689972b8d0a2644f3c7088513a3b3912ae3f1b8aa10a2647ff03ffd1cec075c03c103e3c1f9c0fd747d7aae2c555499f40d0481e9517ce060c4c47813606454bdaa0300018086464066a4e01a3ce90cbc05a2021f01a4096443b7c0f18c7104f148685078bc197909bceb243d94c9750cd48cd7432f0198419760ce6033803b7c89631c1a6398c7184384238590d6006b4037e114e45bb468503e84289909b004d923a203c980f200edf8e230f1f079303b7c0f20078643c2a1c881d0c079203c481e381e2c473658df47359eeb078c878ba15c455e21fd2235c2417917ae0bda06ff244d41ace0b7745bb21c52356410011ffe887a168608569101e88d70250a32f9197e19ea0df486fc435801ad01bf7188645741fd2080622ddd180c060155f10722451b078a07ff11c348e103c7a135e1f22478f81e481dbd11560e440721237322c5c144c9ff6423c012a41dbc0f2742cb0aa601e362268456d015c08dec078855c90400424123ffd115c08af1d9ca3a7d0e9c847a4298014f00ce2854c46630d1f8783a166875f43c9d0f1246df478d81d080f100ede8b630a2757ba03ffd8dac8ada056d815b86af2078e6c830a26478b119e909b004d9028c828dc0e84078e076f03c6c0f1005e50513a3c7c1d0c079203c321e155716078c634d213e409f00760478731a8c1e2e857115788b0cd1ace0dfe18e521c211c2c86b0035a038980df80b7645bbb1aa41e348b1b559309064633a1698169c064042d88927820023ffd8d288886022202c780a782ef01634aef69f40215c41e2ec69522240760a349112cc163cb132080085bc47ffa22180888467b078d2c590163c053c17780bad40a98853202988203d0b88866042ec819845a62867406b3abe982c8a1d183c703b780bcb19da62c8c8aa0f140f1f22fb01c8a338c21ed68ec1209144c8a2747ff03ffd8c3289de0527013e413dc04f8039083c791d0c079203a103c6c0f1007604787a3c398b62445503c2b188115b6325d6229819a919ac8cd7433621978197e06610663032ec19cc0679067d81aa019de0d2703380345c1abc097b22ff01e1962ba0f1742b88b0cd1ace0dfe18e5238590d6806fc05bb22ddd0b5205a22314118b4091488d7028504a1851323ffd10f6045e04ff892e824122899110c044416860fe7113fe122a1c2cc72a1ffe878c42b80682433e83e1c42b71f0a874303ff80e420f1e43a103c6c0f1045b123008fa0115b4057002b881e311e2eb25d630290f103b04255df1ecdbb1f404c591144c84f2027845f88513a25380954c062144c850902228c7f1642e896f63570a26428ac5f483c911154f9141e481ffec4550f9101e3115b6325d5f17819a90cbc0cbb033e03c9d0800c5d40407ac6ac0bca0a275f40215c48bae8f0e4787a7f1114360786590bac9384bb43ffd0f308532509f083f03c2a289d1e1c8f0f4282117281e2e857105edab39853d8a4dc1e3485e50200a289d5d8e9fc4470f2387d0e208a1b050f01ac00d640d6706af81b440da843cc4413a25fc10fc04b4099105cc64510a2644a7012a40a380a3b0c0f21005120c8fff62a5915fd15b4056e22c2b153c8ad8459622a821168116c0490024881d601d740e9b43af22f6dc6c41005120c8a27420801248124c0e6e073b810240918072c473d2396d8a548bdb027c826d997fc3b6c1d8e0ed703b281da41d7ed73a8ae40ed6076d83b1c1dae0765071d81da41d7e073e0767215c05946bdb68a9e456c22b4a39dc1d743e3d0fb1072003a08f8f43bd41005120cc55742a4915708ac084100493039b9c704f8f47e368fa703d9448c8200a24190824049103ac38e08483269080e4445504248012445f043a7a7c7afdfe0e6c0eaf03e20f8cc3eac16f118cc8fff455f82b6c8a7685ee05ef02f7c0e6c0eaf077f03f181fb60ed662234519a28a914dc3b0416b816bcf8e28a2c0edf2298239dc1d7407d042b8bf7f8513b14a08a3e89b622950d8f9fbfc39d888aa391e120c8490024881d601d36875e5b74a15c417b6d5d218cec51b431f039ba28ccaf140e443f7f6246215c43d84fc54513c15248a168c1b073b01d700f040f7607e703b698918fc3a144ec4550f9101d817e2a07908a09078e89ff0edf079301e380e440e861f8da1e2622a4af483c24153114fcbc061ffe84c089b304004241228990b788c6643ff03ffd0bb805e844bb22e680b9c0b9b02e601008108c08f7423ca164889be887b023221229889a4495137f0fff4d1ba2af93a451136087d12fe0ce8bb22087c0b1f7a9d0cbb465f21978197e82ca163e44cf561e0ebb067342c7c5878045143352335d0cbc0661065dc4c0992ea19a919ae865e0330832ec19cc067089630482451323199088a36376249814040a04048a431b307310b58d8e211b60b1e63250b1f5d59040042de231991ffebf740453afdf00cd48cd6432f032fc19cc0679033e033ec0d020d2704bd8266d133e842005fd82fe857e0063642e2217d1923412850a0041ae09048a26428a028bc142e32830915044587ab0a2742b8911a909f20ede03a10289988e68a3b028b01e311e3e078a078d81e481e2e87880793b1075085c085f1670a32ed0cbc0ccf5997446d078f81e281e3607921f2b8f1787ad01ed47cb43d7e144ec45644d7826d809b4074203c403c6c1dbc0792078f81e281ffec45703c62fed91e2e87855f3c07869f1c8f1783c8445482603f0f876f44488340a1a090cbc0cbf03350339e1eb41209144c8a2e050b84cfc22a41e201e3f107a08008fff6212910c10cbc0cbb067307fe464ba8cd6465f8349c886a0564453d8203d10f5109e08008fff44430b430884e203e144c8fff433503498575c84a822132b430403e85321575053c0ac90694434aa1978197e066a067387fe55d750fb61e7c163855fe1fd9637b042e10ad2d13824122899088a4411428d01404267f0f5609048a2642228fdf07ee81d1921fb812293ff243d54335233590cd8865e065f833180d020cef067b81a001a340d2706ad0345c71f4851565070a2646732339d0cbc0cbf0335033fc0d0443d5451738fa878ba2f380bcc074203c501e480b7885c4434e21a790cbc0664033501a38198e2ce105132f99514760516078d81e310b1cc6f63ff2ab9a144c8fff426c810f8453cf7a56ebc267e0e84078a078dc3c48633a1af00da406d5038a025fc0c8085f950990792877b0685434321978197e0ce6066b3f9285132289d16f4c312426c01364870c8c0f030487a583dd80f1605cb237ed0dfc8dfe46ffa1c010d6006b206b381ad00d6c06b806c3036580dc006fa0717035ec0d820d9a06cf836b81b760dbe06e781bd00df0071a036401b480e2806da037801ad45c30078643c2a3c9d5ac08520050f904c985670bde1e2c0a274793b0d2d16ce4374209930dec86208520210987858513a319d18dc0ca70318aaa910a0c1e16120c89160252816c4128e3fac16ed823fd86d4bfba0f0b0c674320238991c4e8714438aa1c590d6006b206b381ad00d6c06b8037001bd40df407010384035ec1b340d9f06d7036ec0df00e1b06b301b641bfc0da603650ba783c342419144e8c67618c224580f0c8785450f90c7c7f58406c46b3835980d7206d0036c81b781bfc0e06038701c400c628632613810c040a52864803202beb81c4c8e27438aa1c590d6006b2035a01ad80dea06fa06bd836681b5c0da603652e9e8633a31b8180c430a46b38bebd61cab83a144ec13260df90c4582ba85100f0d42ec0f1941a085f13fac212e818c50c64c2672138411385bd2319d1bfc07100318a18c9194c062516ed0b968633a1b811b8e86b0035b038981bf40640464785b9a0dfc15d84832289d18ce85b960e7a1264169c0654050f02b985260b632120c8a27607d904c985268c0f0304903f51bf686fe46ff237fd0e0086b003590359c0d6806b6035c036181b2c0da7037001be81c5c0d7b06cf836b81b760dbe037a01be00da40714036d01bc00d6a0f162161014a50930050685070a27429002419144eae182159816e5839e8499024d014400902897f042d01329fdb4100518ce8b67032b0190116cc8c974793a30d8186e0bd6062f02b9813744295190e30a6d08e8082744bd0119409aa8937443f097e8200a22580900addb058b210a021a411d45c3e276a83a08b670793a2419144e8c676141231b8194e063143892aa910d6c0498028301b1881121206120c8a27612a0feb084ba06314319309c016cc8c4f03148162011fe84980294a1b810d600e1a83a30a274633a37bd0df086b0035901b801c4e3f820a5309064513a162011fe84980294a1b810d600dfb07132c8c8513a319d1c3c871043580359c1c4c06e2168f06408200a289d0a400f162109908ed1ace06f906fb81c5016ccbfb6442d10900090084815642a11d008ca2b971c3d0d86436321ac00d6c0dfb5f610b7a4633a35980d7206c4036801b640dbc0dfe070301c380e2006314319308ad191d07d218ce864047132389d0e2a8716435801ac80d6806b6037001bd40df4070806bd836681b5c0dbe037c036980d940b6643148ba7990e42de918cec1fc03202aa901c4c8e27438a218c50c6486b003590359c1b4e070806df01be016ccac0b4314817e0175c2c2564390b7a42fc907b91ace0dfe0388018c50c64861a160582e5916cc85e018cc8def86df81be41c1e070a038c02d99182c8c97461b8186883b20631470f2adf80d60321c5fc881b601b74047504dd09da84832313c0b10060444d30bef85710892f11ff0aff18af0f1683850c6746fb81c51640c289918cc894f0222088457ee8066a431b219780b5884221e4ec1bf20d6c15d85bd2319d169e05b9437d237dd0df886b006b381ad01bf60710070b018c50c648c8e030d08c5460b4241918cec1a0432a105e80c62871043892359c0d6c0df703630b4d42dcc2419144ec18b02dca1be91bee8dfa43580359c0d6c06c006fd838980d88071006e3818c5591805294627012616c642419144e8499049b014a50dc086e243580359c0d800dfb071301b100e2006315646031396c641005120c8a274633a14800ca805100318a38791c3e8710438921ac00d640d67035b0357c0da206d406fb81b1812fe05b9424c8120510b4084e0413a61b5fdb42419144e8c6743202b6201c4c8e27438a21c550e2c86b003590359c0d6806b6035c036180dc006f5037d01c040e100e1e06bd836681b3e0dae06dd836f81c360d66036c837f81b4c06ca02dca18c509320936047fa14a509d42e9e0a2509064633a3ffd0aaa092746c72363d0d9086ca435801ac81ace06b6035f036180dea06fa070f01b040df00dfe038b103f482220f274318a18c95e6c2c8c20898fe0c2dcc319d194e2d9a08028c67440b810380f928631431930409194e0b66432021620186c0c37023488ff8633a16e5191e06404963adcd878b0e404793c2419093809162055a303c0c120f2744832289d16f485ec05eb03c58172c8dfb437f237f91bfe8700435801ac81ace06b4035b035d80d7c0d8606d381b800dc806f1037a81be81af60d9a038d01b480e2806f0035a8b860817605b9606621480128c0a1f811904014633a3ffd0aaa406c4253231b8195c84720473816a118bc08274573823380902883615fd09064513a319d16ce0b5e02d881294128e0ae70320214a511feaddb03240141453ec11a6120c8f27478b10295094a09477fcf09064513b01e10a400946050f90270556286b05b9b0c676044016e5191e06490319238791c3e8712435801ac80d6c06d106bb81b500d8c097f14260120110b4feda0df48df646fba1ac00d640d670713035f80d880710047fab76c0c628632579b030dc234c289d18cec06a4637101b11ace071003192323c0c9005b9496a052986fb844f02dcd00d910b440414200a3ffd0aaa40024239101491c3c8e1f438821c490d6006b206b381ad81abe06f606fb81b18104e85b94a1d848185bd2319d1ffe85550318a18c90c4a0ca616ed02e591bf686b006c301bd40df4048156e205b98633a3ffd0aaa06405fd603899090286b0037a81be81c3cb71a120c8a2745bd2319d7f6c84c0078b10009128e08e6047381288802a8d67038701c400c62c01303202315d1c4c8e27438aa17800d6006b2035a01b800e100dae06d3014a55c35000e144e86e2800b0a2745bd2319d0c6286324312832985bb40b9646fda37f90d600d6703700bebc0a5285047f830b7a4633a3ffd0aaa3fe716e6a1ac01abe0d7a0366037ec1c4c04a643202b8611b0e86c4436321ac81ace06b6037b037dc0e2405b94318afe803194241916ce0b5e02d881290144e8c675fd60120111feaddb042d0fed909803fba0956a19010a080e264713a1c510d6006b206b381ae00d7c0e1e06cf836b81b760e1b06b301b641bfc2d7f170f826e813ac0a26478723c3d0f0c850904ef81115fcf4289d7f6a0a0e02fcaa9c9f8787858513a319d0c900c36061b814a508d286e143590d7e8513a319d1b0c86c4436321ac01ace06b6071301b880e242d380c8105a843129fc59fc787fe590ac100109048cbb06730203d3ff2048a55d72118825dc335a3ff2c97616f485e20c090ce64673a19d50cbc0cbf0663019a80d040cfe0453225ec25a2c6ae191e16a20c9019027e360edf079301e247edc607a0d38ad081a7706a646a7219780cc20ce6066bad0483542355d0cbc06640335019d968243c587ec407901fb183c5d144e930f46b38fd91136cd80e591ad2e27c3a1f32144e85260290827bc09ec07907eb707147e3b0c6743c703c5d22ec0b7645bba527c29568d67036401b480daa0daf037c81c141c1e07141f8ea2f5c17b4105e46fda1bf90e0086b0035901ad80d7c0d8606cd81ba00d820dcf035a8415c7e6c097f2997040144832319d59b23f2a0493a2d9909320655047f223bd10ac4612080289064633a24580b6209470320223f90b4c04694204020ec0a90154618ceaab920d50fff42a4815b80f12078e07933f0e827c8f278513a286df88cfc3c79dc289d2614c72a7b443ffe0bca078a1f5e03b7c0f2007421f82217981e3e07887dfb07fe078b03b780f228f275f3e226bdf4041001080284824483228990ffc0fff43c903b781e360f1603c621e457ccaacde44d78136009b20a3b028f014580a32069c469d234ed0d3cb4b843c321e150cbc0cbf0330819901ace22ba033501a380d58067a034a8351c0ce806aa0663835980d8806d9036e037f859c231ca470b21ad01b8c3e811697a21e810f6080f4245220fc14f6049c0413ab3e0493c100109048a264513a1ff81ffe8526027c813d80e840edf03c903b781e3e079003c403c6c1e2c078c43c8a3c9d1e1ebe7c566f2136009b20a3b028b01a711a748d3b434f21e190f0a865e065f819840cc82c33433501a380cf4067406638359c59c20dfe18e5238590d6806fc05bb216a47d022d2f443d021ec101eacda09150886633534b846b3837f80e20f95a0ffc0f161f320f9d83c8c1114087cb44e0e8407900513a3ffd7cc489b61f3283c7c0f240788078d81e313c4e9f224222810f85a26ed320c58f96e144e84f97cb90edf1a5c2359c1bfc07101f2b01d081e3e079203c403c6c7c723c9e16f486324318af9087c960b7645bbacc151c4c86b0038423188633a1be90df886b0035a038981c2c064046470c1a8633a329c194c0b764804060c855f83c59f19c68507bdc15b87c6278a6120c8c6746c703898823c1794d4bc3c987c54607a0d3cad0059fd3e117c590fff42982b6c83472ba415d4c15c01dbe0a265f10226bc09b0079003c701e247bac1e1a1ffebe1542b73e1c9f0c8a2783c701e240f20d3fa3f0a933146fba14989c6cf7990a923e0703c53de4824123ffd0d1c8d1e432f0198419cc0cd70ffc8578c9744100110b4042e042f81e481dbc0f1f03c501e380f12079003c401d081e36080f56532416c2afe0cc744ef019900d3c1e29048323c9d3d9cb9011aba07c5d093212061ffe843e044b92ae8d0a01f39ed1cf76913bc07901ed1a15240e840ede078d83c7c0f10f6860f203da342a483b79eeac17955c5c28990f120792078f81e380f100742078d8f68520b6157f167f014700a2a05181ed5af6a86454866a466b2335d0cbc0cbf0330832ec19cc0cfb034081a400d500666034001a201a3c0d3f1ed60f6741e4eb90112f7ae1e0f91492c87ffc78a57b8c34991a4e865e065f8339819ac1ff964551a146c81043e7699078e03c4aca68cfa06824f4acf6641e36078803a13c7982002120910dcf59e162e3d6c456d0f5c57b023d841ec38f62878f284004241221b9eb4c1ff81ede85700f6307fe03f2215c07d341ff80eb285700e9d04004241228991ffebc29557f822b8115e0459022aa12a41cf68b2e074fa14c00a78b4b20ffc1a425e14a1d650ae23a6a0e843c290390bd6687ffa15b855fe229a144c8f1b1e3b81e207ab889e71eaebc6d83b0a16643d0c7f707ffcf1e47958bd4e78db04004241219a819bc0451423e223dd08c008be0210824e88084bad4799c3d414e8ca1aa10d548d57432f019840cc80cde0330019d9756412097a0c3d26432f019a819bc0cff03450114508f888f7446d8f4cc79ea122a08008a264280822ec147e880f465f21981197e0661033481aa865be111a08008482451323199197606680673033ec0d2c06980354012290ae4050119fd2bab119be8670465f819840d000d16051facb7c097c044656568108408443c36431b232782c24120908d808f7466f219c10cbc0661068d81a580d300cd702b9011450882093f05832f0e4543c1001144c8c664673219d10cea8676432f01984198c06640332819a819bc0cff0345034980d3406a40353019800d240d570228a11f111ee8aa71083a236c65be080f451fa1058117e0502031b2ec08188c06190c5d048242de231997866228311728114511ee8cde466fa19c90cbc0cbf03320339819f60698035401a001a9e04be0e8c8b2b464c2063642e223118176e062e42c2216150aea093f0e6d848a822aab3f80cd48cd6466ba19b10cbc0cbf03308331819760ce6067d81a600d500cef067b81a001a340d2706ad019c01a9c0d170e8c8bab009048a2642de2f12d7730048a5e42828fd58c0893b02500311c176e1616144c85bc4633214500a040636462302d5c0c5cb55a430b017682e243ffd0adcb40e144c894f0254828f8145c051a028e03ffd78d6856e03b02166478bc16f176a40788167f07fe519cc8ce7433a219d50cbc0cbf0330833180cd40cf6067f834980d4c066e068781a640cc00d07067f01a48114cb41945bd8311c0c5c8bb71e240b0b50b2a05991d9f04004617026dc561a3c41420101109977c10011ffe880f5799a11c414ce16de42ba858482de2311c176e160a080088db021131958200219a919ae865e0330832ec0ce0047c447ba118157bc28991ffe8adb1df2a147014740515028c0279813ce045543352335955fe065e065f832ec19cc0679067d81a500d3806a806ad833bc19ee0680068d0349c1ab43b9203c40f0191f2e85990ed104004241231991ffebbf502452efe80c6c85f619252c8ec65ba131a188c05aa032922fec17eeb0ae080085bc46332111016ac2213446f8203d65d205c442a00159917ee0bfa031b212f9656c1209144c85bc46332ee0c08aa866a466b2335d0cd8aaff032f032fc0cc20cc6065d833980cf20cfb034a01a700d500d5b0677833dc0d000d1a0693835680ce00d4e068b8ee480f103bbc07cb874645d58076645970eeac7cb4120918cc8fff42ca816647764859c02cf01da175a4157209048a2642de231993a322eac0767aee600914844405ab0ee78147ea2134281018d9188c3263431722fdc987428990a280a17050d0b1810a80ad3a144c850119418b2a43a1a32ee65df04004241216f118cc886e0437810e00910048916568eb2c0c6c85c445fb816a82b2c2899129e04a80254828f8145c3b591dbca395d0b3238ea090485bc463321e2076e4859903b43b6e8241216f118cc8f9702452339919ce8675433b21978197e0cc60332019a819fe06ae067f0355c114c8445100fab321097c0c4702ed38ee82002120955fe08a644370221876a207885a0704824633216700b3c375c3c5304824513231991ffeaf101ce3a27d80a30051a051b014500a0209fe02810b47d75d28ada056d815b9d9bc3a690b303aee427007fe1d938ecb80f0007b803e303f68764a1fc60f20357903c483b7c7650bb230fd33b236b1907fe1ac907f083ff01e4508028a2747ffa1554758e8bdb1d82a1cc81d4e0fa74fc2a3d5975f886fa46fb237dd09f006b003590359c1abe0dfb037281ba80e2018274319220d818760c3a14ed072207430dbb1a7f43ff81ffe85f502588157925ac20be144e8b7a47d3a7e151eac86fa46fba13e00d600d6706fd81ba80e200550431921514d2dc19780cd411461d0cac8208aa866a466b2335d0cbc0cbf0330832ec199c0ce6033c81a400d28069c03540356c0ccc0d27069b019c01a3c0d3f1d632f4f8200211f111ee84160407a1084108ee0060b78ac9d1fff07280cf607b09b1eb6408513a1ff81ffc3a041d55a2cdc0e620ea6077d81ed00f840fbf43f101f910fcc07e847d321ea97140b9bc02b8013e017ce1a090cfa0e4046dd8e40208008482463321ff81ffc0fff431b21930750e84560457022bc121e071c073f81d201d2c075203aa23ab80eb28eb7075da1d3908f20570073dae9640b340e9f4d04867d00a6039010b6821688d7741001090485bc47ffae96074e6048a45538e9d50a640531109b8203d0b888a7f02ed01770176ce87a0b78ba5c1fff04004241216f10ffc0ffe07ffa10d408700e37071f039380e520730073321cd41cde873a039e239690ae03a590397214c01574854c42faa09682cb3a3e82de21ff81ffc0fff458b8e8d10a6405310298015280b88ba3c421a838dc1c7c0e4e039481cc01ccc87350737a1ce80e788e5a4397215c034121aa5740d0400424121229426e080f4f68216f11774c99a0800848242de23ff81ffeba1c024525b41154e05a5457782ae90bea098602e2220bc5ea621370407a29fc0bb405dc032921278212c1001090487fe07ff03ffd086a0438071b838f81c9c07290398039990e6a0e6f439d01cf11cb4855c42b8068240b4419f41c809aee8200212090b788c6647ffa1d0873f0886e021c012240c6cb8f16207048242de231990ffc0fff5cf4216701674059e1c502e3ac73ac85f5054b02f3d0bb42b1a09048c6647ff012290c6c85ac02220128573a239dd17a8b9d682de21ff81ffe8531054b02f3d0bb4b2be0b788fff42a622af914f468e2080085bc47ffa14f011be2caf4407a2fdc0a642b560b890fff5b7b215240adc3902458b8e5e5157e397a1cdd8e6d172201fa2144c8ffe073321cf1634c859a02548e3a8513216f118ccb98c07bb8b3f8732204554335233590cd8865e065f8331819760ce6067d81a040d2806a80677833dc0d000d2706ad0345c71a004be1615ab2b4098a8987453d0176871a818da144c8fff425487fe573161dba7312b47e19ccb97c5e110fff42cb016680f103982156e8c874767c28991ffe84a90ffca3b3d19cc8530029e20109c8d8ebb9cad03aec0fd0073c07bb8b3f872e09ff95ca1b91d82de23ffd08aa866a466b2335d0cbc0cbf0330832ec0d2006800693834781a7e32ee1a0ca2edc0a98853017840a4d03b74100109048ffe07ffae440723639444437039995a5e8596066b2335d0e5c8cbf0330814c00d000d1e02a62cbb80a7cba5e726eb47e19cc8674433aabc210cbc0661066301a381a4c0d3e033001a49107416f11ffe859602cd01e2059fc391d022aa19a919ac8cd7432f032fc0cc20cbb034801a001a4e0d1e069f8d06565dc0bb702a6214c052687fd2144c84a90ec104004241228991ffc08ae045781d510b340e7b4254864f023d41209144c8c6647ff03ffd0b38059e07dfa16580b3407da43b4214c009524c8a0e84e3d63d962dea18ce9aee4e8321829191e0c3a339305bc59770bd780b8885dc09a10f2603c803b7c0e42e3be17ee0a7a0ac90f1671db2cad71b5078e02f2b8db82002120918cc8fff42ce016780ab8853202a50203d110ce0061ffc072203c483c791d0cb29a0e44e366719618da1d0ce33a144c8a2744a7012a5ad8cb2bc71948a3a028ab886851321115c66ce314793ce2050a2ade0e0b54194a0800b8075bf6a2218082a203e303cb76503c4011550cd48cd6466ba19b10cbc0cbf033083318197606680673019e419f606810683034380d200694034e01aa00ccc0cef067b81a000d0c0d270352835680ce00688068f034fc1a2ee26e09048c6647ffa16700b3c2aee080084824513216f118ccb84d451d0145470f0b8811603012f80b88acad04c3a29e8710c859c02cf0e005264c7e6618cc863645fb8bd4c0b54d56a080085bc42228dbe4101eb2e902e222fe8649c1342090485bc478d82a9c5a3eb41945bd8e14970d8048a44438c93997cc100109048c6647ffae164101e8532055d2adc80ab88636424a817f0105e84c104af81339526804b809e90c6647ffa1108097204d05bc8068ed9734789c097c04c545f381e25bdbc100109048a2642de231996f6c1e271603012f80b88acad04c3a13150bb2095e05f38dff4700e0f1b05538b47d0c6cb81c051fa326c7058048a4250ae0bc11be203e1ffe853217a82afe82412241c704c895f1c08226dd586c1001101e89674e86818606f7e845e0270211e511b4137209048a26450d02858091484dc1c080259d3a1a06181bdfa11782704257c59521a800d470defd55540478154c0c6083d14289918cc8a7a1c00818d917eed00209048c66459d01678563c1001090485bc463323ffd6fc68a7a044301110101e8532020a817686fda859c02cf055c82412289918cc8fff431b21229125c8aae05632326d9ff4100109048a27478d8b47d154e37c90245284dd127c093a09932105412be2f5302d1011e4136e37b744e783b1d0f649a8004ab815c04bdc2dde080084824483811190804042104b3a74346f7e845e08f30a275bdba3b1d1e7c87b247b3213e4467ab09e55541e320800848242de231991ffeb78d078d82a9c6832b79d44438110865be048a4407a14c82dbc8aba55b9012540c6c882f42fe013040bb8133a09048a26463323ffd649c3790031b217d825a085a4064301229142e28fe144c85fc028604d08241231991ffe84451bc1a16701674059e02ae22a58563c100109048a2642de231991ffeb7760407adbe5145e0a1702860dc0424541209144c85bc463323ffd0a6432e902e222fe80bb804d04b64828bc0a18048a431b2748968a42899129c04a8051f028b80a3807886ebb0bfa12ed0f1b6ea7040047ffa1a710d3c865e033203498198e2b6b0ab90ffe07ffa7fe559fc0ce64673a19d10cea8676432f032fc0cc20cc60332019a819fe068e069301a681a7c0d0f034a81ab80cc00d07067f01a481aae08a65b982111430928aa702990bd482ae416f118cc8fff425f0261d595a04c5431b22f9c0bea064c02e2217643c4e2d1f43c4810010b788b7a4633a3ffd5554078c453d02fdc403e895f041702ed8136e06525586816a40ac41a8002ae216880b72ac97437d2359c0d600dfe038803898172ca97d0c6506364e91017d864948646455f213190ba0c9d60b78b2eb197705c48c0f21001090487421b7521224100c08070242012196894289d149cd3da6dceb47e0802b687120d0a265b1fa1a711a76869e432f019840cc8066a0677033fc0ce80cc71b5622538095004a9051f028b8349836be1b670db310f7407e63ff30775077d9ff987ffadafd15b6363e078b0db156d6c1f321e2e87880ffca1ed00fd08bdb6c151a426d7907b603f11ff99b5c01ec00f980f7b6ad30f161b5aad7343f4cdabc3ff284fa072781d245eda1ec60e620ea603da34bf87ffa1e2008aa8451456d02b6c088036991b4ba2cdc0e620ea6077d81ed00f8407e207cba3e994270ac820fa0a21569eb0790109c0d5e41dbe367f1b482d95c3e641e246aecb68c1b1eb5698200a2419144e8bdb1b42b5b4822d022d847fc289d149c0a4f04ab8d6940e7c9b7a144e84781b39a29180a4a0a4e0527812a812ac31c4154c0c715abb42419144e8c675b202d95c6c8484fc04fd81ef10f648bdb1b3283cf909b48a3e0800848247ffa221c0884048a4407a7fc01176092e42ad0131912bc095f351d04004200a241918ce8b3f02d081cc81d4e1f8547d3a1be90d600d5f06ed815b115ac8c0702a303d1d104e8442225b0722074334fe83d835899b1b215c478bc289d129c0a4f04ab8aa603b342fed931ccb6595ec28996b36894e0254012a4147c0a2e0d260d6481dbe0fff43c80d8780f6007cc07bd81cb01d360f9707af81f45661a8adb02f2b6028513ad8480f92075e03f481ef01cf4342743b72149813de04f6237b0bdb03c403ffd6ba48adb078b0d7340f120a275b0121cc41d4c0768427c8acd109b449f616f48c664633a7fe519cc8ce7433aa19d90cbc0cbf0663019900cd40cff0357033f81aae08a6500fa1114599084be02ec81315595a0be7031b2789c0c980bf7060d21c210e148e1643580359c0d680dfb071301c400df80b96432022dd90c3405a9062fa18883294d73d0e980f5e352f35cd6b89073e6b5709064513a319d18fe07320753824780ed284f9249b09064513a319d6b6e89f7039401d28091c07b24763a13e4272084da2dfd040144832289d6b5c845a045b01cf909f2357411ff0a275ad4a13e41c762f6d1d9d35a01ad28bdb456683b3a0802890642048123065fe396e144e84da03910bdb424fa3b3a1ffe87881ab38115515b621386b27077842cc07849ac8ad3d43e843b7c0f2035791ac581fa40f78d5da0f1235226b1107cc6ad3358543e622f6daabc3a18144eb57a452301494149e095702550255854b40e3b45c5072269fd074c07af0aadc3e4c1f450ebccf7a1b0c86c4436321ac01ace06b60713037dc0e240b7759828b76839603a6d986c19a919ac866c432f032fc198c0cbb067d81a041a0c0694035401a01a7ec31990d500d5b5719040144832289d16f48c67459b82cfc0b420c7f039903a9c1f0c091e063b81f310fd29f8555e2ad4380df48df745278148809b4325d0228a1ac01ace124d07d3a11001abe06c006cf01b601b740ddb06fd838680dd407100c13a2b59469415ca05cb218c50c648428062ba30e80978047655eb0a274293029380f1c040145bd2d45d14b40a5b03a603d795dfc3c6c1d0c072203c483ffd1e2eb4fe456d8aeb90cd48cd6433621978197e0cc6065d833ec0d020d06034a01aa00d00068606938345da614bdb43c641a181a4e0d17078bad05c69ea0edf69850a4f4dbd040144832289d16f48c6747ffa15540b9406100308818f018f40c7b073b83ae8171c05c80637831d81fcc8bdb062fa38791c3e87104388a1ac00d640d67035a036380e0c06e50382037dc0e140dd60fe9017e816ee8b76460d2182909b4060442d802b3c124e855042a922d38984c1e401e2c0f1b697d2f6d1f4d0fff5a0f22afc15b6078e1a5b0f278483237dd597c2f6c68d407890513a16f116f48c6747ffa1c8868e88a4f026d0789d1d0c127d03b021114691e05c445cb817d468a404c6478721748157c85a205bba1be91bee86b006b3837ec1c4c071005cb218c50c64862534a50a2642de22fe868fa0f0e5a432145409e0348309a105bc595ead14c177c0f0f42b327ed50b52124f0e2104004513213c8657ab453025c81370101e895f5755040144832d13d08b408b6022e0102810340917048dabc9820022899144e85bc46332277813dc04f80787a3c3968a405c45a29812f8595a0987431b2257c142c080f451fa22180a84c9360970caf61ffe85f5025804c6851328b88566807605a220b0ad682c84f0027903c3d56723c3a16f48c664633a1764685c04be03c32b2b4098aabf1431b22f9c1ace064c060d237f80e20070845cb218c90d60061a33170a2644cb8d059088a0bfa028a8d0302684289d0ebc07bc073d01db912ae127d426d0ad2569a41e381d0c072203c48ac803c6416f165803ffe0b303c9e0b788fff44cb81114657ab2d95a06017110bea32cb098d05bc45bd2176417f40bbe0d12215990d6005a906fd82dd94d202e5a0accb24d03288a3f8513a2938149e8e7e08a2866a466b2335d0cd8865e065f81984198c0cbb0673033ec0d200696034c01a700d500cef067b81a001a340d2706ad019c01a9c0d170553817959ee41f651cf4ac82080084824513216f118cc8fff598f214200a2a0a2f19a4012f8595a04c544c3a18d917ce05f5032602868142c0651064f81711091485d9024a0cb84101eb3bd03c833a584832289d18ce87fe063d031ec1cee0eba03f821e990fa087d8465d01368584eb34f0384238590d6006b406c701bf0124e9fd230f10a2743ff0cc24120c8a2743ff0cca067140f9e43d801f290ef007cc039603a6c0f4284da060388ae8584e89274384211200d6006d1036b025f826b41ff8669e07914200a2de966de862c0f138259d18349d0d0384215c80d600aff0543036e81c34062a02c3211a866e2895a0257013b877348a3545a61c92080289064513acd85082204900248810280e8a8e9e43af23a3909b409ee65ff0a2759aca1c800eec077e03b921de909b4ae2e144eb355439221369169c289d451a84da079f01e891e8eac82162e059902cc016546670076e50af0fbe820021209144c8c6647ffa285c0a18048a431b216900bec06465925213190abc8415646904824513231991ffeacad0262a261d0c6c85f502ad02868193e048a4317224b965c2c9d60e980f5e07bda6a5d162e059902ca81d951efea27a11ef0a2743ff0cc3d0e980f5e03e281f190f900f7b465d06a5d0b32059803b2acbc43e4c1c880f20cc325eda1f2a144e87fe1984232e83c8c1ff80f22878e66030c674318a18c9194eb0321dbe0e8665f50b7a52f7097bd4c0485c547bb0f2665f105da09a10789078ba1e315640a13842cc81d81144c89e763fb04be3fef05bc47ffa17d57aa412e417f413421ffe85f5025884c6863323ffd0bf80bfa195f063682002cb707ffc289964e8319a082a259e098a898742ad31938513231990cd48cd6433621978197e0cc6035401a001a2e0a3f426601431939410010b788c6647ffa12c40ba4080f455f21090190c324d0c6d05c4498f1a3982d212d08241228990b788c6647ffa2b6c575c84450335233590cd8865e065f8331819cc06810354033bc19ee0680068d0349c1ab40d1706af0ca5809148a170b64a2fec17f4063642e2217d80a0404c6451fa1748190c2afa144c85bc463321ff81ffc0fff42808ca0d145e1d1902682326817f4065942e2232180c8404c642e90abe82002289918cc8fff451fa74880a18092e431b217d8647604c643232105409bc259e0a18099a165686368368a1b491b4c86b006b381ad00e100dfe038a999a82de2b2f47ffc16f10bbc0b570ca5065242c0856682de217300b9c1312088ac7b21ffe8adb575d05f8025a899684832289d18ce850605070249d0c80844802d9056c82a30223c56bc17702de4319919340c9b0acd0a2647ffa1690140c24ba0800848247ffaadc9157c856102d201229094288460273097687ffa21ec0b480abe4497219190a6805bc42e81a3a8633a18083392864042fc0c7f871342ae956e464ee1ffe92ea3ad10fff4335233590cbc0cbf03480349c154e0aba443d021ecf58414c1006c241918ce84a5032b0512856f8f9a82228c7fd5d7412091ffe844515d7219a919ac866c432f032fc198c0ce6067d81a040d500d27068b835780914897b18eda21ec3a32c7f2256219aa25aa306a3a3228fe144c8c6643ff03ff81ffe850918eda267d13368c9a032ca1908190c0bfa04b78afc055f41209144c85bc463323ffd1336899e428a0285c0a180bfa0245218d90b889d2202fa0309c3234289918cc8fff42848267d147e899b45fd82fe812de06364c9d0afc00c8a0644157d2c334ce102de90c188c1a42fc018045cb4a9683de4289d1ffc07e043f4a255c55301da6164cc6ba09048fff5780a78a5110c0d3a469da1149197e0661043d819e80ce8048a446fa21385132279c55febb7a1ffe843c043d021ed880cbc91780c100109048fff421b021b80e78845242cb0335d0e5c866102981fda82c72f01896a8c1687ffa2b6c0adc1f2a11ee9873160d0415125d0a7e047ba337919be8671432f032fc198c0cbb034801a580d300d27068f81a80441c878a15fe040047ffac5710adc3179420301ce462a0396a08008a2642de2c42862d48a56052b810100b820f2e458f013640a98ac224280ab1785132c59008aa84d9079d0c4a83ccc19a919ae865e0330832ec19cc0670058f2eac851323ffd1ef407ca472b81e6115b604d915d72335d0cc20d3f5e9f040042412289918ccb140421b021b810de0438039a039195a5e853c026c819a95a38335a09048a2658850c4a909b22bae55d4819a919ac8cd7432f032fc0cc20cbb067301a401a4e0d3f02452140458302c06526904004513a16f118ce8fff43ce014f0163c2eb517780153146240532029881e690b88a0e702ec8b4bd5a62844004430359c5b74080f437101c505e4e06405634814a50a0a1e5609048fff443d8b37509148ce6458f2b1082e2214c4cf541001144c8ffe0407a856919768cbe424e0253c0cbc0cbf03350337819ec06850347019e80d2a2fa144d7813600a2c0519051b822681e4c079018708f1e8633a1c501c6c30190c810edf1869a2c5c61b087c957cba16684426846c0ecb0f2742cd016585f26aac90ec10f160513a2de961620f2743c70c305149c0722074301e190f12078c55c5a15c00bd80bd609840b96985b01e241d0c0b7a439101e310ae0157f098407e044bbe2e5a144e8957154c0c1410ae03b3a157e0f2744832289d608a309045270291c09f204f804f701d811e1c8f0f439103a180f0c878e03c48235c45a204a1423ca249d0b5208ba023082dd91e348df645a701ac81b2e24de120c8b7a582801e3860fc85ec05eb01c881d0c078643c2a1e24172c91351168837f916eeaaf3124f040144832c1c1116c049003a2a1d1156082c3345bb2359c0b5206c417e184a183c481005120c8b7a5830a21d80e488e4753a32b0cd25700d6706ff01c4060a618c620d48d6706ff01c400c628786448322de945a2092743c2aac1016ee8b4f17d707e1c4dee2e5a144e8a4602928255812ae2a5a182081da41c76073e1372876182b881c880f1c0789607d0a2744ab8a968763c289d60303011581b213e413dc076057d10f0f84832289d16f4b01f42f602f580c120e8603c321e15172c8dfb46ff21ac01ace0da7037001b2020ea89274507814a509a2132a1d0c078643c2aaedd1ace06c45fad06263f450a27452301494149c095604ab8a9683b041e1960100f175109a12091ffe849e029e0abd82a641005120c8a2745bd23a180f0a8f1757eea17b0181e0bd6030482e591bf686fe46ff21ac00d640d6706cd8369c1c5c0d9f06d701b20124e850604cb2bf945a228b4f098c2325d107404e212dd04014513a148409f009ee04d7225b9081025ea144eafd9427c82c783b04bef8576e8d6706ff01c400c64863146130884d16f4846a023601d8111fe88ba17e302e590c5004701e1f0b97061d02599687c1005120c845a047f811b039f4319d1b0c86c4436321ac01ace06b606fd838981bee070a16dd01c485918b6d20e24b2325b74b2ea18ce87084384a38590d6006b2035a038980dec0dc6037e0bd0c3204235d109c6df05e961faf17c322c5c1e4c0790168fa3b7c5f288a2755ceabdd03e4c3c9d144e859a02cb0be2444d08a460292829380ec0895654b50b6f02b80ab8c76743c980f20072207432f81979c0e9b876f83c585ed42d1f43c48bddd0fd28fa742b8097b8fc2c3c9d144eaf7244ab8aa603b041e310ae02f6d4abf84c20f51467d02610198c56310a2744ef029381e4ead1f43c701e257b1468503e64bd8117b6b29a0f0cab8b0f190a2642de231991ffe8bfb02ed018d90b8885f402810173826342ed82de4adc80b4a858c441d05bc43ff017a516f617aa19768660432f019840cd406740af187fe5611c289d18ce8fff42aa81440194e06250294a16e55a6205060b510abf0d2119e88633a30d84df0b4c6144c894f0ffca856819cc8ce7432f032fc0cd4066902232d2f846b84a18513a287c0a20b6ce08008482451323ffd0d1c8d1e468faaea50cbc06610663028dc19760cd70338823dd5d82880f449d021e9697c1ff81ffc1a5007eb2289d1ffc0cba065b87ec87ff0bc100fd88b2e1f7d0ffe0597816687dbc1001144c8fff42f3078a50d3cacfe433201364198e2c7f0407a14c82a6423dd084a8cde432f0cce820023ffd0d1c8d1e468fa19780cc20cc6065d8339819ae0671047babb80101eaae05d83048257650fff8200212091ffe85e60f14ab2000d388d3b434f219780cc20664066f01a380ce80cc7047ba15310a64080f44430235825ceb4be144c89e7027903c9d1e1c8c3b0c650400424121a391a3e865e0663032ec19cc06710407a1229117611f20d388d3b434f219780cc20664066f019d0198e08f7423e210010904846c046d812291176203e16f48571030623069154c860129410a27569a0b8605d1c8a1b050f82bfd6db41001090485bc421b021b80e721a515a5f065e06731ff98200a2419144e8b7a4294ab8690c020b96573d8b609124e84980283023fd0902897e0427011d412f4269e080289064513a1270122c2c9b16cc818a85c4409a744bf21300131e098e02820306913740ada0ae20b9380900addb042d0209d1e2e883f03a103b780f140f1b039081e2042b407920793a3c7c144cae2d43c62b40d18b60f0e451d8abfc0c2aadaa0802890647ffa155408e409470413a16e50b50853804670176109028c26042d03c5d1e360742076f01e200f14040042412b8c1086c086e039a01ce40e78aaff5a5f0792078f83c9d144c9e294787a1a7159fc86240278816380cbc051e0353062e970fa11c811cc25ea0802889602402b76c109e10d2182c92de09ad04014483222585c22044a4413a12896edc1005084c042909010906444b02458094404a404470b70c5c0286b0035c036180900addb086904014513a2de91ffe855506af837781bf607190413a2b9c195caddb46c3a1b110d640d67037901bd80e0806e206fb81c280a5285b9460b216a1119c2de245d38175057f42de91ffe855505cb217e9178e098f25b52cfa08030b7a47ffa1554174e061c060b21c251c2c86b2035a01bd80df805a80b730fff42aa836180dea06fa070f023fd0b72863242be05a88200a1b591b5c86b00359036180d62048054bb08ff8369036bc0dc4070a5acf0e264893adb196d90640837cad6196d2863284832389d0e2c86b2035b01b040df006ca16c622d98124e84990b730b7a4633a1868191e0c8e02dca305916cc8601037c22e590d641bfa1c4c8e27438a21ac00d640d67035f036181c3c0d9f070d835981bfcb5fe080288ff4240a2138477c37bd0df086b0035901be839ba16e6120c8b6616b4092784832289d16f48c674319218c55a8a2d5005cb21868174e064054c4838991c4e8927435801ac80dc006fa037c014a516cc09360b730a274603014405a6c8c16496f052985b32cba84832289d18ce85294283028380a0809274320226e80b620c060fe801299135c847212f509064513a2458143e2d444473011c85a8a0c5744bd030184d749e845bd4100516f48480447fa1064104e884f04d721804172cad31061d0469831921920294cb438513c126447fc15c4261e8d6757e30b7a46ff23378513222991476114a0b340b2e075da3a7d3c52869c469d21978197e0d2e034c815e918b416121ffc3c7a141e14a64426122a0cbc0cbf034a01aa00d000ac75656816a831b417d855f4b429670c1c8480ac289d0dc4adba09c23c3a180c051009ad08860222215a865da19810cbc06610335019d03ff2229e3c52869e4fbe21990198eb3861ffe9f7c443d021ecfcc41201083223fe08028a27463321ff81ffe85060232814a511fe8481423504520083404a144e3016b01e1c863645ff018540ac88558055786468200210b810be203e3c523c5e1ffe843e0797215a846f04a184832319d0ae2105e48bb0abc416ec8b7746ff216b816bc0d670493a1c50abb41001101e9fec086305bc4673219d10cea865e03308331819fe0d3b067f0b2442e244c780b8885f5098909064513a319d0d900df7038a016e50c808b4f089e2287c493c11100b58159a144c8fff4281017d8262c28991ffe850144c30f1743c6215c033e813083ee3057005ad867d02610745a0bea131909890a27450f8239c16bc129a1bee070a02dca30590b520bf6158d04be07ffa17d4096213120ae2ad2616f48c674318a18c9189e062614be8b968633a18c50b1006260abb05b9853d810010ffc0fff45e702a583c52869c469da1a790cbc06610332019a81a4c06a103488331c101e887a02292b0d03fe4b0da09048cbb4330219780cc20cde033a011f108bc122a0b788c6643352335919ae865e065f819840d3806a806ad035380b889d19030b017300c5cab7558510e9b42cc873e8200212095878045243352335d0cbc0661065d833980ce0080f447ba11f108d808bb0915040047ffa21e842b4880f42362adf95b902fb855d415815da4319d0e140714030623069180c757e0ecc8b2e1f2d0a2642de2aff87ffc311831b4301c0ae01832099284d2182d215a08ab0a2642de23ffd09b2043e022aa335d0cc220d842df2c068513216f118cc8fff42f7017c00f3887d5426c810f8098a9ba2575d0c8f0c810b7a46ff01c40172c8c4f0c630a2647ffa1364087c05f5022aa19a957ec335a09b2043e0fbe011550b88866a466b217d40cbc0cbf067d81a00097cad2e577a289e080085bc47ffa32ec0d38080f429a05c4824122419144e8c674364036bc0dc4070a038a0aedc4422045242452110009280927450f814a5141c0640460303059131e135a1ffe859602cc03bdd0a601de21ffc07ec43e8a15c513448fd84890a4184999071087ff03e180fc087cc43f4a15c5193c395855901f261beeaeee08dc13a216ec8b7748352287d59dc10f042b4849c571105bc42e221a710cbc0d2615b92b9587ffaab9908aa887a3f4308bf137d0fff4347234790cbc066106730335c55cc0455422a24ddc10f684de1ffc0f8743e4a3df90b34057044d106b006af882783ff03ffd0cd40d2603508114917dcad5e180e05700ad506520c6d05700603867d03064289d0daa06e20385041d50bf20a0e02652305909a414a616f48e1e438821ac01ace0dfb038502e590c02305a1ffe8b4606178646863323ffd15748c870ab90529450f907582c6054c8299080f820021ff81ffe9e2945e701a710d3c865e033201a381a4c06a1066382fb8101e887a0299011490a988560157505bc47ff03ffd0b9c05cc0417a2af915de16960b78856642ed12f687ffa10f8262c241918ce930f48bb0417924b08d6705bba2dd9128e06c8038a04be50cac411e227885b125f30a27559527ed50a1c13330e2109064987a2f6c22ec0d6705bba2dd920d484a502d8913c8633a7ed50e208d6706fb81c2816ee92e016ed0927443f08278513a6824341a19f4158c2293c3fa495cc333510543acb0fff4347234790cbc066108032335c97e4197819bc607e17dc2ade0b7885dc05db09ce837d2abb437e42dd916ee8b5e02d715d2837e29a40226a86b4070b26f78fec066a87ff03ffd1a4e0d3602d2855c821f0bee8a399135846d880f82ab0ac784dd09d68fec0cde86b382d3c83ac1b2145748d6706ff105e835801ad01bf60e26070b04179158c11b02454120945343ffe0f14226842b80ab243c6421e9108c32ed2fa623de08008fff5567a14c0403a887a043d87ebc5550880f466ba29ec0cc20d1e526f0fff55660a5d500ec3ffd0a64053141e923121e350c6747bda7ee017b60550437421ba90d600d670713037dc0e14106a45bb22ddd183485b126970fff456d02b6c0adc0f7b45ed9a9784832289d18ce8d8e07130249d0a2219020ae019f418350fff422aa115110f4807e144e8c67470f21c410d600d67071301b888a5418c9192e8e1f43590e2f8200a289d16f48a4602928293809540956152d214a814b40a5b0297029780e520e56074b01d301ddc0f5b07af01f081f0c07c407c78205c3fa48d8e46c7a1ac00d6406be0378838780ddc2a68153907ee1171417944dbc863242b802db81efc8b1e118903dfd1876a7161ffe8b1702cc0165816de05b407bda3dfd0adc05301189095681efca4f80f41048245bd231991ffe855514ff22cdc0b380b3a059d816780e620ea603be01ed00f8007e103f287f491b1c86c84364a1ac01ace06b4037201c201bbe0dfe06ed015500fe8aa1f42cc0165816de05b402db03e5d15cc07da47f7a3fb90adc07f6429803fec0fea8ffa03fe03fdc1fec07fa03fc81fe01fce853942f60175060d43ffd54320f36550922b680adc8b8a542a8bd6136f216d5414c2de9172c85ec53cb0a2642de22de91ffe84d9021f011550cd48cd6432f032fc0d380d27055da2f9c0bea05c442ec82e590bd8a6d24f988ada02b802dbc0b6a057105b7017954f8410051ffe855502bf2746857d41f31415ca2cc5190a96f54ef0a78453c829e803c4a9e5821a81c701c7ea74e53b22dea0e600752077d29d3822b038dc0e80a74e16f4872a074b81eb80f821fd243642359c1bfc0b9642fc298983c481c8816f4a9b905cb237ed1bfc86b006b381b900de206c814e201e38fe94233c57dc1005120c8fff42aa8116808b8040a029d02bec52f085914a2905f814d9aa6c50e920f6714c49fd287d38a6254be4241918cea99b42d00a6ad0c38a4f616f48fff42aa822580c648e1f4359035dc0da806f2147983ed915f48baf029c021fc4cb4319d5312298a0319238791c3e8710435801ac81ace06d10713038bc52e2870a064b8a5ec4bfc18714bcc319d1b1c86ca435801ad80e100e1e038b030590c64863146530186832043e9d15dc3059180c190251e60fb603a81fd2820c8827843d021ec404e201f08a90d77036a284c83c48289916f48c6747ffaa4a10e600752077d03d9c0f820fc607e7031dc1e6e8fa7426c810f808aa866a466b2335d0cbc0cbf0330832ec19f6069003400349c1a3c0d3f149c02e594ea20dfb437f21ac00d640708070f03838182c863243022265c097c293c07ab230ec51e63eda144c89fe04c3a12c149a42e5d49a43ffd0b2205300a990fff458f0a13d441ca4320802858942c52215c54743ffd14be0530057d0fb6851322de91ffea90b0318a38790d600d8e06fd82e59172e07220fe9211581c6e074003a483a5c1d5e075c074f21d1109b2043e022aa2c78509ea312029920e7851322de918ce8fff547b02e594ea20dfb46ff21ac01ace0708070f01b200e280c164319232980c808c36061ba8e1947921ac01b1c8ab20b228c4a144c8b7a4633a3ffd0e100e1e031922e9c1874061c030d03059194c0640438b21ad80d9428d70fe9210d40e380e3f072781ca81c8e872554668e5e851323ffd08ac0e3703a001d241d2e074443a321d4109b2043e0279027f80b22997616f48c6743d801f3050568d8e436421b290d600d67035b01c201c3c0dfe038b018c90c628b9645d3818684e6c305a16f48c6742ec81714509c2860144f01f3050568d8e436521ac00d6c0708070f01c580c64863142f00189450ec305a144c85bc47ffaa244510c8435038e038fc1c9e072a039b039d850a8391e144c85bc47ffa1cc00ea40efa07b381f041f8c0fce142a0f3785bd2319d50d485e003128a1d43fa48d8e436521ac00d6c0708070f01c58182c8632464706408513216f11ffe8456071b81d000e920e97075781d7050a81d12080289064318a38790d600d8e0fe92116808b8040a4fd30a2642de23ffd09f40e4e03a401dd00f5c07b047b703dd80f2c84d9021f07df00b888531058f200d83c701e25422c10051ffe8555044b013290992883710ff040144832a0a45056a81b421a810e410ec071c071f8393c0e540e5b5417018c51c3c8e1f435801ac81c4c0719036a09f7c265428990c5027da0e4d0e9b03961fd285bd236391b1e86ca435801ac80d6c0708070f01c680e2c063153ef8178060b41005120c8b7a4633a3ffd0aaa27ff435801b900de20708070f018c50bc00625060b217e40c808716435b01b283fa4845a022e010280a740b1e057da5148200a241916f48c6746c7038980e321fd2422d01170081427df13f4a17800c4a0c16432021c25163c06b2128a21bc8cefc3ffd0aaa0631470fa1ac8163c06e50379094510a742bee18ce860602fc819010c4a32ba163c053c0237013c0462408f7466f219c50cbc0cc6034b01a601a3e06a043c50401448322de91ffea47c42a4815b84bba264b03c489d4910ec278813cfa17640b8a26ee53d927e150df486fc435801ad00da20e161134897f8200a2de9112c26de537ba20680e10870a43580359c1af406d1036b01c400894097f4318a1804178e26ba08028b7a47ffa1554112c269a533529a403f0e85f80fc281c250e14a6de43590359c08140d77036a01c4010fe099645d706328200a241916f48c6747ffa1554112c05ec05eb02e59226a0dfb437f237f93f0a06b003590359c1aec0d9b06d3836d80e100d7b06cf836b81b7606c8036901c503fa4897e44bfa1168116c08b702050206810fe044a13ac8305d132c8c0604b721901186e139218ce860502fc826b90c80897a462718878391271d85bd2319d1ffe855505cb237ed0d600e07070f017e9191c18ca16f48c67539589cd43f0e060c460d22e590bf20dfb46ff21ac01ace0e1e038a018c5194c190216f487084384a1ac00d640dfb036a02e59099085d509950c67537ba1c210e12870a435801ac81ace0e26036a01c400994863142fca6f885bd29a910bb205c505eb09bb94e1e9f8546fba1bf11ace06b4038803859326c100518ce8fff42aa822584dbc840a137ba1c210e12870a435801ac81ace0e2606bb81b500e20087f0319218c509948c8e0312864085bd2319d0c188c1a45ff817800bf20631519f8640937209ba84dbe8e374dbd0a26426c013640e88079451689fd28633a3ffd0aaa063909601f85936c87f491b1c86b003840387916cc1005120c85bc47ffa1158116c045c03a001d241d2e0eaf03ae01d11087c04554fbe033590b888cbf0298817d41a4e0abe42d109ac80c1887084385238590d600d67035a037bc0e2006fc0318a16e10c4a0c4f16cd0b7a45ff817840bc00631470f21c410d600d6706f3837bc1bee0b1605b305b885bd299b44d3485ec05cb244d41bfc9f8506b381b21156428994cd48b97134807e144a4e1fd2471b81d1109b29a2616f48df7437e2359c0d680710070b25e18200a24190b788fff529387f4908ac045a022e01d000e920e97075781d701d3c8744520c210f8467a04554fbe01d4119ae85c442c8814c00cc20a7a3fab05e513352994932e41005120c8b7a45cb244d41bf69f8503580949c0e101fd2422d0117120c4857822ac3ffd0aaa08960fc3a17e00e1286b206bb81b5010fe132a3f0e85f8025a81c25262013260c1885e00c630906451322de918ce8fff42aa897b83f0a260442e282f580c0025df438421c250e1486b003590359c1b1c06d1036b0375c1bb60e2606bb81b380da807100319218c50c4a0bc705e3018a04c100554056ba11004c3089fb07aba1350163c04f0023703cf911ee84d8033824a9022a4100518ce8fff42aa822580c809fd24647030dc0814081a043f85a693432896e04cb097e8200a24190874087715af05e503c482de918ce8fff42aa897bd0e108709438528cf40d6006b206b3837ec1c4c06f6038802e590c64861a3375235018cf0b7a437d237dd0df886b006b381ad01bf60710070b0977c172c85ec031922e9c60d42f580c00183208028906451322de918ce8fff458b816580b2805b412d5a16840e600752075383be81ece07c107e303f381f6c85301189095681f4e8f474603817940c188708435801b001b740dce06ed815b10ad4a5534215029dc178c05e4023b0153113b60d1f43d62331809e0046e31110b7a52bba17b017ac0b96437f237f90d640d6706e781bb80d9006ec12c9894504a5c1fd2427d039380e90077403d703d9946241eca0802890652c38963108740877020612d287ffa15540aa824db4603a55387ffa155409f40e4e039401d200ee807ae07b703dd81ecc855402980954d4ab40c071e7d09064633a3ffd0aaa253c427d027ec1c9c072803a401dd00f5c0f6e07bb03d994624053003d92953c4ab40f3e4603818310e1086b006e70375c1bb605544aa70a2647ffa1360401aa133043d8809ceb4410050ad8856a42150a8f8200a2de91ffe8555044b018000c1887084358035e80dac0dd706ed815500ad8856a42150179009a8112616f4a50d128a094b83fa48d8e5293a1ac00e100e1e030622ffc0bc01aec0c610435038e038fc1c9e072a072f28c4872dc2de918ce8d8e46c7a1b21457406b003590359c0e100e1e0707037f80c188c1a430222e59174e0ca60c610456071b81d000e920e97074f28c483a8410051ffe8555044b02afc495e24ca127ba1c210d600d7a06c7037381bae0ddb0fe921550103424b1454781125180e15aa080289064633a1831180e0602126d8623c3566064047132389d0e2c86b0035901ad81c3c0d9f06dd8386c0d940630462ba7f49116c08b7040d012f04eb410051ffe8555044b01bf91bfc86b206b3835ec1b9e06ee036401bb03fa48554040d0112496941005120c8a2647ffa10d408740877038e038fc1c9e072a039b039d808180e5e4298092c50d60070803062301c0e4884d81006a21ecf64c37381bb64b4a0802890645bd217140c00060c438421c250e1486b003590359c1af40d8e036881b581bae0ddb071301c641aee06ce036a01c404928843a043b856c8200a2de918ce8fff42aa822583fa485540205020680ad4856c443f82f180bc804494657018c109a88640461b825f9191c096e132d2475421a838dc1c9c0730072ba166117141005120ca130119388e7d17b62437424901c701c9e0409020609195157e239c458da31485bd2225848b285c511ee818310bc023c74318a1c450d6806ba10cf0b7a5224238790e20871143580359c0d680dce06fd81c281bac0b96460d217500aa08aff0a910b7a4633a18c90c62a44103062904460d42de90e10870a519e81ac01ace0dce06fd81ba8483a2e5a0802890645bd28e9d157e23c8422d022d808b8049002050206847ec2418438421c29467a06b006b3837381bf606ea038802e590c64863142eb018680aa0a3c04313054885bd2319d0c188c1a5207018c90c628ba7064703298ce2c2de918ce8fff42aa838791c3e8710435801ac81ace0dfb0383038980de406f606fb82e5944de0bef05d3817500c088afe032aa31385bd2171447ba060c460d22ffc0bc205e00318a38791c3e8710435801ac81ace0de706f7837ec1c4c070406fb82c5845160b660d1405b885bd2319d1ffe8555038421c250e1486b003590359c1c4c06e5037501c400c648631431282f180c808550461b0a7683c4a2e285bd217840bc005524318a37590d681c4616f48fff42aa81c210e12870a470b21ac00d640d67035a037bc1bf606f6037501c400df805a80319218c50b708b66462782c3833a42e5a47388b1b11d088b8909f407484629045603a4a31483d803a6c0e588b8a46ba239745ed81ec01d368b8a120c8c6751b3a27ec0e9407b0431d03d990f64a38a519ea18000a8a619e1ffe85550306230690c0023784358035d81b360da703740381c1c3c0632430e030ec0bf4987229d5040145bd2357c1bbc0dfb05cb214d80c380632470fa1c450d6406b4037903758154c9c080aa10401444b08b890814081a074da3a790ea099e10ce0a3518200a2419112c04920204810300e588e5e472da678433820bdb0433a334860d28d21311e8c8e06fda8cf8319418000a8a2b5e16f48c674306230690c0419c945d3819010c648e2643580e1e85bd21c210e1486b006b3837ec0e200b96430e063285bd22a990aa4853602a286778172c99c909610dfb87ffa15540dea06fa46270b7a43e627e1517b606fa46fba1bf10d600d67035a037ec0e200e160319218c50c188c1a45d3817805cb41e25184c16a02dc428991ffe8adb113921464146e22c942360236d0e8c28991ffea2d4117e22b6c45fe22e243a003a5c44e61d16144c8724426c22cb851328b8d1c7e072a039b01cb11cb6872445ed8136045d484f0027901c990e4a9fb5470f266fc38848b9443202133109a87fa4eb4410014366120a1d0c1fd246c721b210d600d670384038781bfc1d070633a18310c64863146531aec84cba2af8200a8a4c48342de90d90a2ba46b3817b017ac5e3a1c7e072a44e504824513214580a320a37047ba337919be865e065f833980cf20cef1109a11f874f1fd286c721b210d9486b006b381ad80e100dfe038b0183144de306a4558a2aa03c522a1874301c88fe9436390d9086ca43580359c0d6c070806ff01c59145c28991ffea296456d81e151dbc04d944e50455422a221ec0888122a080289065146a10e810ec072c472da301c26d0135a1e2e9a070f190b7a4633a7e1c172c92f203062306917fe757e1ffe843e113d023dd0ce08661066b8115515b68642080084824513211b011b621d14280a1af826c084cc3f42213542270b7a4633a30180c02188b0c810b964300860c8513286f514760519051b889743b041229168e08c6125d05b00224056c8241216f10ffc2244473f03b9c16fe05c20783a16600b2c0eef477b210c041b08661033a019e03fe0048a4236023dd0ce28cc603500bcf8200212090b7887fe07ffa88a1115c08af022c83aed41d688f642cc0337d0ce28e9a465f833180adc04300298034bc1a3e06a002bd215311734053e179f21da1100a8891086084e211ee8cde466fa19c50cbc0cbf0663032ec0d200d27068f81a80441c84e21ef685980f9307d042cc0fe6822202d58250c3ffd15b6044408a5040042de21ff81ffe856e02980153114fc053c029f0203d3fe42011179f040042de21ff81ffea1d742b7010c011ee8cde466fa19c50cbc0cbf0663032ec0d200696034c0349c1a3e06a010f1229f80a78053e0407a7fc810f40532055d217305e7c16f10ffc054c45cd82f3d0b800bb602b9058482360236c43a483a643a807d142ca8fbe82cc016587cb41e200800848250e20203d10bc0460023e2337919be865e065f8339819de847e09048cbb4330219780cc20cee033a211f9080213886afa35990d6a86b006b381ad80e1007140380199a82360236c42b421a70245233990ce8865e0330833780cc01fdb08f904004513216f10ffc0fff45a3822f8429a9cdb023e2197819be8cbb0348032fc101e9ff20333033bc1a4e0d2f03510299d0b5c100109048a2642de21ff81ffe88f7466f2337d0ce0865e065f8198419760ce6033c833ec0d02069006a30199819de0d27069781a8819ae1ff210b281145088408870407a122914ce046005a38736c3fe0882f42af22bd9140c05d117dd048247ffa21ec087c089b0245225ed0aac33593fd28cbf06779ff08200212091ffe887a043d90108513216f10ffc0a1704cfa128513368b5742730a26466f033b808f885183fe104824513216f10ffc0fff444b8221c09148b470ff822aed0ab88501050302e785f742ee82ff484c0793c100130ee120a0800a11e1fff04824513284bc7ffc166078bc21e808c0045543352335919ae865e065f8198419cc0cef0338011e908f8846c028c07fc0245421ec117c045543352335d0cbc0661065d819c0101e88db08f50482451321229403e046c05ab011510cd49fe9432f014540cf21286080084824236010849b6c1ff81f3c85980fe307fe07ffa15b80f228788051323ffd3ff407604254883650a6083a61ffe8ef603ee03eec0fa4a0e7022aa115110f6807e1d7685961d3f0f2742cb0f1a8200216f10cd4865e065d81a580d30069c0407a15c80b888a7e046d82ed82c243b7906b41ff81a7e2f3e41a807224167090645bd2319d1ffe8b3e059f816840ea40f8607e303f3c0fd285ba500ea1be90df8887a043d810f80d6006b4101383cdd1bb60dfb070b011513f0e0440100f82e591f4e86000ad90f1f415d0cde0334823dd08d8111a0800848242de28255115c08af022c83ad81d76847a42cb0337919be8671474fa1978197e0cc6034e034bc1a3e057a42a622e68176e1712080084824513216f118cc87fe07ffa80750878087a043d810f815fe2027022a275a00880201f10160203d19768cbe433021978197e0661066d033780d1c0d26069f019a40d320691035501531088c9ff202f282edc14ee049c049d024fc08f488f7445d0277809e40bcf423222df8172e05cc055ba1688168c0576031b22c1d0c980622078b03c9d0f120f261021818311834a04c03d121e510bf26726144e8b7a43008301c172c87a9474f01e650a084c6218ce8fff42aa81c210e148e1643580359c0d680dd706ed837bc1c4c0710037e015500c80863042dd230dc16cc879e46038ad78241229f80882054c4d9b048a8200219a919ae865e0330832ec1a3c200e101f04004fd79f9982de2115519ae8661068f034fc0a988bb702de21ff8401a8b7e179f087a3ff7065e0347054c853f054c82de23ffd08aa9f7c03352335919ae865e065f819840d200d27068f015310a78053e0ff9017110b982aea08601d8209049f73144d0967130f076042cd0f278767a16687df416f139b0319a1ffe887b05a3822f84974331d0cc8069e3c5304004241219a919ae865e0330832ec19cc06700245223dd08f888d63fb7056e3fad0460101f053c3fab068e432f01a70f14c7df0f14c34782a642b6c088a1152120c9fb9144f09064513a319d0a0c0a0e0493a1901189c0c0606572251cc43c18705cb42419144e85040fdaa38790e2086b006b3836380dc4052942551f8887ff03ded0ae23e1e18ce86314319231380c501a6334a504824513232ed0cc0865e0330819a80ce8048a44a78111022a43ff834841f52180c32ba08008ce6433a219780cc2066a033001151110c203e08008482451321a711a76869e432f019840cc8066a033a0331c0914880f44a78110422a42558493c17e00bd8306a120c8c67459f02cfc2dc47a24182e8c1a4603817b07a741209144c869c469da19780cc2066a033a01155129e04a809150400451323ff81ffe9f0b42170217c101e8cbb465f21981198e865e065f819840cc8066a067f834980d34067a067d01a081a8e0674033f01a440d3c0aa703c907cd83c4e1e2b425f02f9c3e8e843e0262a2ae91576850102811d7682de22de91ffe9e8905cb217640c0005c44306214c4177e0ab743c2a16880bf20b774893982f8241228990b788c6643ff03ffd3e42887b021f0227c112e048a44bd8285c1336899f45dd017f912ec865025f517d4144f04824513a7c380914849402f287c550a4c1f170f148f278e8327528ea243ffd0c188c1a43010180017ce19e938070a2644a78221c453c1e48144c85bc45bd23ffd3d2a1ea24f67216883dca84a8043d811552dbc866a466b214c40a60065e065f81a400d380d27055381711157685d905f382e593dd60c1a42f60f278513a14981e4e8f1a42f601870e8341001090485bc47ffa7b242dbc8532029887b3d0cd4865e065d8333819cc069c0407a12290b888442053f812e411be10963092229a16f48f274d7722f580bd82e5a09048a264513a3ffd10f4043e0f58219780cd415e30eb42612409148a2e0673a19d5197e0cc60341033f812f6099f45fb017942fa81832080084824513232ec19cc0679067d81a041a8c080f424521108129e0a173aeb0b7a47ffa789c3c568be70f2387a11087c1e8905cb218000c188bd61e4f0b7a47ffa78943c4e1e2b45f38791c3d08843e0f4482e590c0050de16f48ba602fc01831180e1e5209048a2642de22de91ffe9e67432f019a819fe0d26022aa253c0a34048a433a219d50cc20cc6069d833f80d2404be0553813141574853102e2217643c902e5a09048a2642de22de918cc8ffe07ffa339819f60690034e01229097c0aa704a78115519ac8cbf03400349c1a6c0abb455d214c40a6005c442d2a17640c8a0b964262817e03c2c28990b788b7a463323ffd0950087b022aa19a919ac865e065f81a400d3806a8069382a9c15768aba42d1016900a62063642e2219300bb21c0345d30b96860ba301c3c3416f10bcc76be144e84da0f0d0a264513a31991ffe9dd644db01e15087c1e0942540140408aa866a466b219b10cbc0cbf066301a400d500d27068b82a9c3a320a3f4e910143034762aee09048a2642de23ffd3bd2048a44a78221c2bc68a170335233590cd8865e065f833180d020690034e01aa01a4e0d36068b82a9c3a320a3f4ebe213080bea099b44cfa2ee82e2416f11ffe8ce6433a219d50cbc06610663019a81a4c0d3b034902299154e1849429902ae90bea05e60b890482451323ffd3b5c894f0254028b809148ce64673a19d10cea865e065f81984198c066a069301a080cc00d3b067f01a48154e1db94226061250a6415c81575040042de23ffd114c887a021f0203d12f6099b425c82f382e243ffd3b38887b022aa19a919ac866c432f032fc198c069003540349c1a2e0aa70e8c874882b902aee09048a264eb4219a919ac866c432f032fc198c0ce6033c833ec0d02069006a301aa01a4e0d36068b81229154e1d1904438285c147e9d750ebe22f9c182e8bf604cfa13084bdc31991ffc0fff496822ae90c8a05300b4b0400463321ff81ffe843e0c9d225ec1336899f425c821180bfc865009430fff422a24bf0c24c289d3abc8526078ba4178311e5f4a0bf219023a468f174513a2de918ce905e0e9f26acd35dc9d4a04db0323c16ec8b5f0320238990d600e070e96868a0af6c289d18ce9ab34d77226d8191e74ae18ce8b7745bb2706c191e05b02c410a2745bd2319d20bc1be94d59a323c136c1d2b05bb2706c16be0640471321ac01c2e0c3f45d381758bffc319d0df48df6435801ac81c4c07040d2d06408e7e0f1782412289918cc8fff42d2012580c6c850c147f083b0a750a264d0a8c6685f7055e8513a2de909b40c07060ba183131028ba605df8b96851323ffd10f609ff05a38231c497417b097946bb90c648e1f438821ac81ace0df705bb22d7c0b607376144e8b7a498004178208a885a0e17071dc16ee8b7642d1016a416be0b5b02d8072a90c000ace056782e590aa09c31052f8175014de0c1a4292072e0398206320e681cd7848325a7c633c28990a0208be34cf0bdf154f0a26478d21d811e4e8f0e425482c6cc28c241918ce9cc845a7812640c8084e54d4c0e2684832249d1b1c86b0035f036d808d013961c3c8e1f435801ac81b1c0ddb071301c081c5e710e120c8a264633a1d8109e409e7078723c9d0c649a63070f219010d600b4f33db040144832289d16f48c674305218310c920522029201368136c06404b10238991c4e8714424c81ac00d640d6706db0381c1c3c06c106cf836ec0db21a28431901714386205d402728154113740a770214011d8097809d60793a289938fa89e61e1d0a26478d21d811e1e8592025498858200a2419144e8b7a4633a3ffd0aaa0896037d237d9355c06b00359035e81b1c0d9e036c036e81bae0ddb070d038980e320db70381038bc0aa8199a42910149009b41c43030526fd5084c044942510209d0b60041a020c8620509ca054402a2826e8172c84bc04eb02fbc18ac0cae0c810401448322de918ce86020300030380c808b964df622d3c124e85b00e188176115360a6f0c250ad68200a2de90834667e144e8c674e0da1be91bec86b00359038981c5e199a429201368136c1c1c4301030380c809aa5192f1c180c150b7745bb22d7cd52c100516f48fff42aa81be91bec9bf3435801ac80b4c0dde037901c100bf4982f42ea010a00a88082745738106457f42419144e8b7a4633a623c172c86404a3981c5916ee86b60255025580d94249e15ae85452df91bf042d806fb8c40c411532488544054d9a9e8633a1829192e665a08028a2745bd2319d1ffe8555044b030981dbe1ab344d78293c0a440524029301368136c0b77437d237d91bee86b003590359c0d800d8e036c037381bae0ddb070d038981afc0d97038201ae40d8805540d2d01901191c060a430002e59172e0c3e030f0175813741baa4980041150aa085460433a15a00a880418020c818a8126e186a04771a7d8dbc212501e1c9b5c078ba3ffd0adc0721374312d819ad0400451323ffd1e4e8f1a43c503c6c0f240785478f81d081dbc078642c8014c0087c1b8742170217c101e9015465da253c110e065e033508a782de26d692bc6866a466ba19780cc2069c068f01711176e15321ffe84554af1810f8986c2419144c8927424e016c036401b6c03b721d890ecc8e3a04f31b668200a6d9c11fe8480420c84698daf8906848323ffd0adc1b5a442d01d81090084a202390239c9694289913cc3c9e367c1b49078d212091ffe853003c503c6c0f100785478f81e19087c04554b6f219a9168e4bb208008482451323ffd115c04580743a10f813fc0455495984e08513212a0147c0742078d23b781ffe8530366b12e919cd078a0241216f11e4e8f1b03c401e481e3e05900245233990ce8865e033081a380d4c0d3b02a6218b9177617120cbc19aa144c84a907872289909e40f1a423081c84362c843036270fff43cc210f8d7b4100109048fff42b7014c00b22047c466f2337d0ce08671432f032fc0cc20cc606978335c1a3e057a457b2115508a8854c422c82d1c10f4043e021101dc080343c9d1ffe8592078ba15b808600455496c847c8d7183b7cd6ac2419144e8c674527812a812ac0c1a4493a3238ae6c289d0c040b5f0306216e10a4c09b606fb237dd0d640d67038201c4034b418ca120c8a274d5f86b2816ee8a4e0255025580c64892748940e1e8513a319d0df48df743580359c1c4c07100320218c90a4c623e144e8b7a4633a6acd149e0b77437d21ac01c4c0640464701868af5c2de90c188c1a4c4782e9cce4c289d0df48df743580359c1c4c07100ccd2149831941698144e8c674ae921901095405b02e3506fa46fb21ac00d640dde037912b983580db68200a2de914b40a5b072b03ded1f0c0f7e4d06855084832289d18ce89f704fd01ea10f788f66427c030ec138e863246dba1ac870fc289d13dc04f81e9f09064513a2de933e81a0905cb269c9149e04aa0ccd25730493c2419144e8b77437d251cd0d60052206c701b30124e85b0094d047c44972337d197e33be16f48e26438a21ac01ace0e1e06ff018c918742e5a16f48c6747ffa155418dc0602030522e9c2fd430dc320461e42e24289d0ffc0cba032e07f187ff0691c0ed48f9a459b07ec8d22216640b301dba0ecc859a0fa307fe0d1f03e790ae01f2a0ffc0571056f0fae82fb063682bc053582fa84c682fa85c48513216f118cc8fff44cda267d17740bfb02e2218d9173605cc055f232180c8a28fe18ce8fff42aa819242fd4319d0df407080ca502dd90c1886550302219011c1c86b21c4f060c426a21c210d601b5a195e5706144c8abf0cf6226bc09b00f16076f9a0784832289d0dd099f0331909064cfc8a2784832289d0ffc078e03c321e240f200f26074301e45180e19f40306241791bfc930846b3812a812ac5702120c8a274384255fd0d6004aa04ab03638493c1e380f1267a20bea2aea0b442aee144e99954527812a812ae0956074319b78374266fc375430d82bf42de918ce854505cb244d41bf686b003840183118348acf032485b882eb055085bd267240c1887084358037ec305e8545172d0b7a4633a18080c00064045cb21c511ace37fa0d7086b943580359c1bf60e260385199a8320216a016be16e2120c892746c721b210d9486b006b381ad80d7006e80384037f80e2c19a8076f99a08200a2de9112c0a5a052d8205c081c08670aa3199c303d0baf0413a15182a8444b01e4c0c67482f01831311e06020c8107900200a2de933148a5a052d81d300f90113d4c97176c871306408633a1ff831148c6f0320865d910b4197d03ad01e00261010540c9718308cbc83b7c1d0c192e208b1977076f905e87431308839081e2808028a2643ff0650432968741077d83bf80f008816040d861052afe192e023c012a40bca0c6747ffa225818348be70324817e416ee877146fba10f81ace0455435c819a919ac865e065f81a401a4e0aa7055d2297c10ce2a9a1d0c651618ce86fa038402ddd0c92306a2610157f02f28623cc0f4289d0a480526076f83b78c9b44b6422ac17305f7410011ffe887a043d985683ff03a182610157f0c98241783c8c1ff8322c1e46120c86e8437521ac01ace0d8e06fb82ddd16ec8b4f3097040147ffa15540df48df743580359c1bae0ddb03750155015ae9827421316a985132289d16f48c6747ffa1368136c127d078f83c6c0f24076043c2a12a4087c04554335233590cbc0cbf03480349c154e18f3030522f9c17de0649055d22e5916ee8a5f02a2837dd2dfa154217ec07fe0984041500f228400424122899144e85bc45bd231991ffe84da04db049f40c000c0e03c321e150e840f1b03c401d81172c843e025482e5c08aa866a466b21978197e0cbb067301a040d3806a806ad833bc0b8886364286062dc2d9204d04245211080a02080f445d824b90b440b4705bba3c691bec861e0359038bc64bc1001080285bc47ffa1554097205de0407a1050104e85460c5002dd90df48df743580359c1bae0ddb037501550304e842615ad09064513216a40b600652465783c9d0c340632470f2387d0d6006b206c7038bc124e8b4f192f0b7a4306230690c000bef172d072107931845833888f78513a286c2764189008dc05854c3988f787ffa155416ec86fa43580375c1bb605540ad518200cd505b016ed0cbb06730203d0882122a25ae337a0802986d055321078083813220802841a020c04c886cf036e80978275e08028fff42aa81c210e1486b006b38357c1bae0ddb03750155015ae855242a821098106c209e101e8cbb432f019a830921152185c0461023e22bd919be8cbf1a5f05b0124f0426104f040042412578c088440422e4e176c0bf103b7cc1f43afd28d489972bc90b7a4c10a21683066905e0553215490a8a171e05cb2175030541ff80eb4105402f298278633a3ffd0aaa0dd706ed838980aa817db0ad5040145bd22a990aa4854602a2903b8c0e981e832f069c846d88f783ff07918513a41782fa484da04db014982ffa181303a105f683c341209144c8c6647ffa16700b3c0ea6079b24c00087c076842548115519ac8cbf06938157115768a5f05f3815412e3c182a08008a2642de2319d1ffe8a56029603a5c1e5c9300021f01d9109520455466b232fc1a4e0aba42ae22f9c0b44060a45bba18080df4864043580e268633a37ed1bfc86b006b381be80e285c8216be1902144e8fff476f05f21087c17d244db0785832f0cde8633a18310c0006020320251f91ace1c520cd406740af1848a8200a2de91e3e179302a92154114be08360bdf21714bc6c1005120c8fff42aa822582f4c8749040d0246c2dbc85a205bba1be91bec86b00359035e81bae0ddb06fd81b94089205540af48a768200a289d16f48fff42aa84c2020a8082745cb257b5084c0600030625bb1136c055442fd2375d0d60381e16f48545081725d941ace0dfe172d090645132289d16f48c6747ffa15542eca0550452f817500a6c060a460d21808136c05240320238990d6006f5037d02ddd16ec85a202d4216c02dbc96d0048b85bf81d8c84a908ab0c67437421ba90d600d670713037dcb9041005120c8a2745bd2319d1ffe855502a20151827aa102e4b8f0359c0c18860a46b301ae40d8806d9036e01b780dd40ddf06f301c380e2005220292017500baa0ba7025e05c61154c863202d105c1416ee8827457381be91bec8419020c015f80d6006b202728375c1c4c071906cb826e80aa80640449b85bf116be0cae4b102128813ac315a18ce8708470b21ac00d680e26037e0190116be2dda18ce860205678190116ec91271c4d04004200a2de91ffe8be702ea04b41154c84420b828209d0828080f465da19810cbc0661069301a4496441005120c8896022d022d8081408ff10cf07222d8b0d670dd50b7a4633a1be90df886b0035a0376c1bf60e26070b015b120bc0b9645af8182917de190218ce8ad746eda1bb90d6006b2037d01c200dfc0e2705bba2dd920bc0b5f204d0482451323ffd2da015e3022aa12a009148ce6433aa1978198c0d260349147487ffa19a919ac865e065f81a401a4e51d2144c8887050b84b14af1c1005120c8b7a4633a5a5914b40a5b029703d781f0c07c503e4010381efc96a94301018200aa086e8437521ac01ace0d8e0713037dc124e864045a78b7784832319d2d3486b0037d02ddd16ec8b5f0b4ea1ac81b1e0e27208f089606bd81bb8b4bc22581af40ddb02248ad78b4885a340f6407d803eb127d8633a31fc1f8e0fcf24fb090645bd2319d2c8686100309018f018f60b8e02e4031bc18ec16530812057e02c1e16204b34a361d0d8886b206b3835b80d9c06e506fb84a8d2c248b77430401194093416634a2602a68096c20fa120c8481424021264224c962216ef040147ffa1554112c0d8646c3a1ac00d640d7a06eb8376c0dca05540b0922b5d081011261ffe8555044b010c820ae86b146b321ac81ace0d7b037701bb02546844902aa01820b16c2de918ce88960af7217c40be40be6063f017180c70162c42190415d1abe86b1435801ac80e100d7b03770182908920a9f15af09064812057e02c1e16174b102126408ca0b774b09237d90d641b96120c8fff42aa8249d1b1c86b0037a81be80b502dde090286c446b381c280bca182a08028fff42aa943684832581009028d86436221ac01ace0d8e06fb8249d169c2dde08028906446701198104e892742a3036390aa286b0057b81be85bbc24191abe8d6643580359c1b0c06fa036401205202c2dde0f124c0216f4905e05cb2180030542de90a6c0a9b05cb2180056bc3b7cae3456fc5134319d1ffe85550306241a90c040d67032021b980dd40e26453b015410d600acf037d0b7684832319d169c05a60493a19010d9486b60e2d0b5b02a20ad682f282f9c60d41c881e4c56f6144e84f6028709d7832c06368364092784a78221c22a4100516f493ee0abaa296814b6052e039483a580e980eee07ad83d780f8407c507bf256102b4285b00ac08241918ce8d8e07130249d0c808b4f08a30b778513a319d1ffe8b76437d237d91bee86b003590359c0da20ddb071301b500dd4097f056b215a90c80855142a8211000c0a085a09a2a10f0087c0f2f450704ca85af81808272615aa0d6006e8227b09064633a1c211c2c86b0035a036381c4c06fc20970b4f0c81040144832289d16f48c6747ffa15542aa28c7e03ac017180c70112c43eb24f0d22ec07084384a1c2909ec0b7745bb21ac00d640d6705ad816c01abe06c006c701b940dec06ea0a21a249d20ae50ea120c8a274633a539513ee09fb03a502468091c063a03d9245d827208b7745bb213d809f209ef05ad854dd0e10870a43580359c1abe105727df0b7a47ffa155429568d67035e01b541bdc070502d4246b529f8060c4567818000ad215080a8ea415d1abe86b5435801ad80dd007000a5005508200a2de90aa486e84374a1ac00d640d5f06b7836781bbc0dfb03790209d12ee0ae705cb210b1174e05d4047d0afe8200a102010cc08ce02a921ba11bac86b0035a01b000d8a08ef11fd0fff42aa82f6820bc85fa46fda37fd0d6006b406cd81bc41c2e06f0031002b9c29d48a6e04670afe87ffa1554112c087f04b704c88633a52301d3c117605bba2dd9293e14ab46b381b200da406d503828383c0e28097f0a58a2f6817ae105e46fda1bf90d6006b206cd81b0429900c17432a86048200a2419144e8c6747ffa15540c92064042fd219580b6205ae097ca249d09ec0a4704f781264093404c848c1a25b9081023be18ce860c460d241a90caa064920f50b7a46b301ba81bfc1057082f01549154c860c460d217840ba82e5a120c8a27438421c290d600d6706af83638261e9057027b027bc291e8916024c846488c1c241923588947124f0e86268f148446b3837f820bc060c430101800a3f4319d1bee071405bba2dd916be46be16f486ea06ff04178172c8c1a4a398175016ec8acf0aa10aa70ab90c67437d21bf10d6006b40713038580c808bef1835040144832515c1dbe0e860a2fa1040092409260737039dca16c3c581d0c145b4793133183c483c980f188790268f0a27426d026d80a4c0745039203cf80f4c07a403b901e8093ec289d13de04e446db236dd0d6006b206af8361c918c1005120c8fff42aa8209d11de1179424c823382d442d3808100546239105e50c190a760413a15182a8c241927d8885a0a120503509240e5b4200a2419144e9347421d021d810ee040c27bf040145bd2319d14b40a5b029703d781efc87a042a8a301c0dd086ea49c981ac01ace056a4713037dc0e140b5f05bba4d2c60bc45d816ee8b7643c622419144e8c6749c8216c009ec052104f784d1d13f6091a079f2301c26d004d6426a2223c27de8d6703850183117ae105e44bd21bf90d64367e232446b21d4e077e2663040144832289d279e881f0208010e810ec08770249039b808180e5b43922301c26d01393026b2135515ae8a1b02a2825e91b3e86d043590359c0dfc105e205d137c076f84e30278613c649c823a581ddc0f5b277b07b103bc81d389dec2de918ce85c9063f018e0252044b2120c93ac03d903df80f44917605bba2dd9261e8d6703640423d20bc9258492904935208c41d608028b7a4633a3ffd27208a5a052d814b81ebc07a0460384e4c15ae8440022404d15087c0f2f489f2359c1bee070a083aa2ddd0c92305e18ce8ddb49aa06ee8980242490dc48d67261f040144832104808b408b603ac01d151d3c88ff4603836190d8886b006b3837ec0e144d8a144e84f60290827bc1d0c4da608008482451323ffd0804087a045321155129e04a80223212290cd28cbf19cf078926c306d646d721ac00d640708037f041783064100516f48c6749a52256812b60eff03b921de9180e04d4436b236b90d6006b2037d01c201c4e0b7745bb2305d16be06490c81133e03eb03df88dec415026104cea09048a2648f922299129e04a80976066a83c80415026100f1608bb0415c20bc0b764822a16c00dd48d6720d50d670e1509064633a2cf80e640f8608bb0b77851323199147e865202800636820023ffd10f4082e022aa157119ac8cbf1a4f05bc47ffa1711154e0b9f02e90aba8483237ed1bfc86b006b3836580d900937124f06b20da911f9216906160b890a27426d026d83ca4141096ec20d853b4289d18ce8dfe482da359c0cb40cb6038a0640882a0416c20ae105e2073087a08ab06640d3d047009430906436404b98493c1ff80d280d4605ff056685bd22f6c17ac0f7b172d0cbf0677892e824521978673421ec22ac19783474115510f6122a120c8a274371037dc0a52893616ef113c432a860c84c7897e870b214a50d68371a180c1352254819c2197e1a020cbc1a6208c016960d601c221b8e86b61bf50a8f15ad096f13370fff4453219a919ac865e065f81a401a4e0aa715770626062708ef8335213410cbc1a060d6007080c190df6437e21ac80d680704070b017e860d42b9c57d4319d192c064a05bba402060d43359197e1a1a0cbc0cfb0340825ec4cdc2419144e8c6742d8812940c808529471321ac03704198466bc3ffd0aaa06c806fb81c141c1e070a05bb22ddd0bf409064305218110b600acf0493a2d3824c210240aa5070a49468359c85a424190e10870a470b21ac01ace06b406af81b100dd406fc082b8120516ec8b7744a39120848322de918ce924d448f0494821688d6706fb8383c0e14071405bb22ddd0b6005b10320216980c921258082f018290c0885e102e2849840aa4921c09010fff42aa8415d10cc0d5f435801b900dd00a760aa10dfb438021ac00d6c0d86035a90938483247e5128e0d6706fb8b7684832319d243491f946b381b201bee0705038501c5016ec8b77459f8249d09320b4f032022d7c0b5c06550918241791bf68700435801ad81b0c06b5082b84818200a2de91ffe85550305217e90b8a05d4090f2415d109c0d5f4358a1ac00d6406e806e7815202a841205154c86c5435a0dd6848322de918ce8fff42aa842d11ace06c806fb81c140e14071405bb22ddd167e0927424c82d3c11fe864046c321b150caa06b0035a0357c1bf60dd6082b84178154c860a42ea05fa8200a35980d8806ea06ff0415c20bc442a080289064513a319d1ffe855508b1213d813de0f1603c481e380f200f2608bb02dd916ee91c7447d8251c23248d67036401c5020d4892745ed04179169e0b4e06fda1bf90c8086b00359016b80dc806e80360823bd08100857053b05518483247002306849908d62249d1ace1b22120c8c67448b11b484832319d22ec0b7645bba2cfc234a891604a3816c423588d67038501c500c80864902f28c1a8200a35981afe06ea06ff045e520ae465e0802890648c98460d0932047e0493a36390d9086b006b381af80dd00dfe082f02a9915ee083b08d308fa2323118c0803040148c1a23ec230a8d67036101ba81bfc105e02a92215c161e23be0bca41aa085226ba22f28d670835241791bf68700435801ad81b0c06b522ef0d6603620415c47f42de90df48df7437e21ac01ace06b406af837ec0dd40e16082b844b020bc060c460d22a990aa485e102ea11358200a2419144e8b7a4633a44dd14b40a5b07af03e180f8a07c808a3844f91ace06c80371037dc0e28092745bb22ddd169e0936032021958294c13a44ddc4515227e37de120c8b7645bba12940b62113c46b381ba80bca1542144e8c67437101c50226c14a60bca444e192c190216f486fa437e21ac00d680dfb070b044b05cb41050407c2de918ce85f102f90c1783580d8e835806fa8200a3ffd0aaa04660232829d888a41005120c8fff42aa81264124e8d8e435801bd40b508af70467044182a8c100521f2110546b3835980d8806ea085a2415c154c85524240a20ec10ae209e120c8b7a4633a1b881bee070a084902dd90c188b3f02f903c9883541001090489064513a2de918ce8fff424702478093810cb05bb22ddd128e04a502d8842d11ace06e2038501c500a52860c464b017c820f48640456d81ce81d6e07ba07c701f9808a4866a466b21978197e0cbb067301a5019de0d270245242cc218e203e1bee90ac46b3811c885a41001120c8a2747ffa251c094a10b446b381b881bee070a0294a2ddd183484fe02d102f9c125c8416157d0d6621290fff441f842b016ec85b003ec22b6c850410050df48df743580359c1abe06c403750415c104e8481441d8aa68483216a4128e054102b322fd80c188708438521ac01ace0d5f03620415c24042419144e907e18cf09064513a2de918ce86e206fb81c280e280b774306230690c9205f2032a841e820f8106a44fb813f0294c1e99180e1f62120c8c674247016c00fb01902120c8a274633a1b200dc407140493a19010a0c05100a5305ac0c6d09064633a1b201bee070a038a0249d16ec8b77430622d3c0caa190216f48bd705ed0b9684832319d1bf690501bfd0401421902198413c241918ce8d5f46b321ac01ace06fa036401c5016ec8b7745af816c00c808b4f124f040145bd21549154c854502a3040b91ace0d6606ff0209d14de2e5a0802902402a922a990a8c102e46b3835980d880827441d84818633a37dc0e14071405bb22ddd16be0acf032021924305424190dd086ea46eb21ac01ace06b406c7037dc0d8a0b7645bba12050b600499124f0400424121e200f140ede02452203d0ce886610cc10a27465d0183116ee8e16435a06fc82002120919760ce60407a3d680f80122a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17169 21264 == neg 8 ||| pos 20 ||| neg 43 ||| neg 52 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| neg 43 ||| neg 52 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17169 21264 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 9 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 10 0 (by decide))⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| neg 43 ||| neg 52 ||| pos 84)) (b8 : f 8 = true) (b20 : f 20 = false) (b43 : f 43 = true) (b52 : f 52 = true) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 87, 105, 168] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| neg 43 ||| neg 52 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 105/2=52 by decide, show 105%2=1 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (51, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 51 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b43 b52 b84
