import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 738254851)))) (.fork (.fork (leaf 4496384003) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147))))) (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835))) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12644987756547) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 39033669476355))) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623))))) (.fork (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852274697) (leaf 79791760605869319544422404)))) (.fork (.fork (leaf 110511187370119) (.fork (leaf 110511187370117) (leaf 118480929112868742923075716))) (.fork (leaf 118482109776547054372307076) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 42332338626565))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 95118293049477) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 120295719821861886777966726) (.fork (leaf 1187857) (leaf 9346855575561))) (.fork (leaf 18143082831885) (.fork (leaf 26939175854093) (leaf 26939175854089))))) (.fork (.fork (.fork (leaf 18143082815497) (leaf 26939175837705)) (.fork (leaf 44533509398537) (.fork (leaf 82208726765350394861289480) (leaf 82209907356971112272592904)))) (.fork (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))) (.fork (leaf 82209907429036952849055752) (.fork (leaf 1204243) (leaf 14844816416771)))))) (.fork (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 29139004465157) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371656237074) (leaf 83418980840614172431630340))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 30238247673863) (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279848181778) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717087114120544390) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 48929945346069) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 101715094462601))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 6107160603)) (.fork (leaf 1812094987) (.fork (leaf 3959644171) (leaf 6107127819)))) (.fork (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555))) (.fork (leaf 10537361547) (.fork (leaf 10671579283) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (leaf 52231030431771)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895)))) (.fork (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342732817) (leaf 35736342700049)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 1351717))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 55528894275589) (leaf 88253503491431971867082756)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 99517413499013)))) (.fork (.fork (leaf 125905692565637) (.fork (leaf 126945623585576177102004386) (leaf 126945623585573977877397636))) (.fork (leaf 1368103) (.fork (leaf 30239724199943) (leaf 56628540203047)))))) (.fork (.fork (.fork (.fork (leaf 56628003266567) (leaf 56628540137479)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 127005338427527)))) (.fork (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 130303739125925))) (.fork (leaf 103915460059277) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 25841409253391) (.fork (leaf 34637770743823) (leaf 61026049810447))) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403384971431) (.fork (leaf 105015105904783) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 35737416622097)) (.fork (leaf 35737416605713) (.fork (leaf 132504104607919) (leaf 132504104607917)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 64324987412517) (leaf 64324987412501)) (.fork (leaf 31339638464533) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 65424767508503) (.fork (leaf 65424633258007) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 135802505322647))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))))) (.fork (.fork (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836))) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192))) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))) (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 12953559201) (.fork (leaf 12953526449) (leaf 12953526433))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953460897) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))))) (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042086981) (leaf 46734412128261)))) (.fork (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377182341)))))) (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151028807)))) (.fork (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559))))) (.fork (.fork (.fork (leaf 127007486189767) (leaf 113812943986823)) (.fork (leaf 127008023060679) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)))) (.fork (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (leaf 48933166964805) (.fork (leaf 57729259987013) (leaf 57730333745223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 48933166964745) (leaf 57730333745221)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581))) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 59929625469003)))))) (.fork (.fork (.fork (.fork (leaf 51132458688525) (leaf 59928551710733)) (.fork (leaf 59929625501773) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676))) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61029271330891) (.fork (leaf 52232104534031) (leaf 52232104501263)))) (.fork (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 1712209))) (.fork (leaf 44535523155985) (.fork (leaf 44535388905489) (leaf 123709085573321))))) (.fork (.fork (.fork (leaf 132505178595529) (leaf 132506252353743)) (.fork (leaf 132506252353737) (.fork (leaf 140244250453817950360633488) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 48933972254741)))))) (.fork (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206611) (leaf 134704470319253))) (.fork (leaf 134705007206597) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426865737)))) (.fork (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (leaf 103972048137830297584173128) (.fork (leaf 103971162662587912732344344) (leaf 103972048137830297584173080))))) (.fork (.fork (.fork (leaf 103972048137830297584074776) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136903762043033) (leaf 123709622493385))) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)) (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 123710025179297) (leaf 123710025113761)) (.fork (leaf 123709890961569) (.fork (leaf 123709622460577) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7718346851) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15772442819) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (.fork (leaf 66527500738633) (leaf 108807751488355205487820840))) (.fork (leaf 108807456308923179341512744) (.fork (leaf 136905372803303) (leaf 132506789404873))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 136905372803273) (.fork (leaf 147498100627510491568734376) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031))) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217))) (.fork (leaf 132507192107185) (.fork (leaf 132507192074449) (leaf 132507192074417)))) (.fork (.fork (leaf 132507057856721) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533)))) (.fork (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))))) (.fork (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))) (.fork (.fork (leaf 66528440393833) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 66528306077785) (leaf 66528305946681))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554745))) (.fork (leaf 136905775456441) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))))) (.fork (.fork (.fork (leaf 16980599019) (leaf 16980599003)) (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816731)))) (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607277) (.fork (leaf 70926889607261) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))) (.fork (leaf 70927023825007) (.fork (leaf 70927023824991) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))))) (.fork (.fork (.fork (leaf 70926889590849) (leaf 116061638510497148659695712)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956250817)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4260103))))) (.fork (.fork (.fork (leaf 4276487) (leaf 4309255)) (.fork (leaf 4227337) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4227349) (leaf 4243733)))))) (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))))) (.fork (.fork (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4325663) (.fork (leaf 4227365) (leaf 4243749))) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4325685) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4325687) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))) (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939))) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4309327) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417))) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243805) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4260207) (.fork (leaf 4243829) (leaf 4211063))) (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217)))))) (.fork (.fork (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4325761) (.fork (leaf 4407683) (leaf 4432411))) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473223) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))))) (.fork (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))) (.fork (.fork (leaf 4489629) (.fork (leaf 4538781) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))) (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))) (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))))) (.fork (.fork (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4424137)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (.fork (leaf 4489681) (leaf 4407763))) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424157)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465))) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))))) (.fork (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317)))) (.fork (.fork (leaf 4473319) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))))) (.fork (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4424181))) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4555261)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))) (.fork (leaf 4522495) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11678081070) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 1597451)))) (.fork (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925259) (leaf 16107044875)) (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11678146606))) (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10939990040))) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))) (.fork (leaf 13423108168) (.fork (leaf 13825761358) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 1335403) (leaf 1925283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044899) (leaf 16107462768)) (.fork (leaf 1335411) (.fork (leaf 16644333688) (leaf 94569274638376)))) (.fork (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736)))) (.fork (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536))) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))) (.fork (leaf 117659287601196) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 14698266670))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 16308879406)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180)))) (.fork (.fork (leaf 117659824472116) (.fork (leaf 12080341044) (leaf 14698315828))) (.fork (leaf 131953475846196) (.fork (leaf 13087719478) (leaf 117659958689846))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1597627) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14228611156))) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027))) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 16644595832) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 13825171534)))))) (.fork (.fork (.fork (.fork (leaf 14698528846) (leaf 123159127523406)) (.fork (leaf 13825302606) (.fork (leaf 15772270670) (leaf 131955220676686)))) (.fork (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 136353267253326))) (.fork (leaf 117661971955796) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 131955623329876)) (.fork (leaf 14228021332) (.fork (leaf 16309190740) (leaf 136353669906516)))) (.fork (.fork (leaf 14362042454) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 131955757547606))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680)))) (.fork (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 942171))))) (.fork (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 136354475212896))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235)))))) (.fork (.fork (.fork (.fork (leaf 16644923512) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 38924746820) (leaf 39193231434))) (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))))) (.fork (.fork (.fork (leaf 39864483934) (.fork (leaf 5702213) (leaf 5784249))) (.fork (leaf 48189956681) (.fork (leaf 48995361355) (leaf 49800766029)))) (.fork (.fork (leaf 6161127) (.fork (leaf 51277341265) (leaf 6267475))) (.fork (leaf 113) (.fork (leaf 97) (leaf 76))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x194f0c9b86122c99084d00c24228691ffc64dd327121284c99084d10269028bc143e0a26051503c6d14368cba039601e441d2e650c074b01e300f0c0eeb077503c381e3c0e5a078d01e201e1e5bdc442b01128c52e8789502c832f90cc0856a2fe8081d5197e0661034c833bb0f0439681dd40eeb07ffa1e300f088f0743c301e381e1c0f1e078d01e400f100e960787993c0c9e80789456702158161638fa2fbcdd2c82b509c283f965f48b6ef08fb4633a2edc1e2ee4e503c4a15a84e86270a083522c5aef9c3ffd159c0856b99b0a1b47ff01ca01dbe8cbac72f08eb050da3ff8c9b08cba1e3764d6439664d287ff039ec1ffc0f1b450da1d991e1c0e97072d03c681dd6079104a397def20ac286911d604a1324f221580e58078c07ff03c6d1e1e0a1b4c24232e81dd464b6474f81ec81ed592ce0f1c0790074b64b283c3028691436e450429002698134e0789477581e440ad464a6427864a287ffa8164c41e8566bf8564a02fa45fc287ffa159b111c61210e58078e17f02286d1974078c077503c3c1d2c0a1b43c3191410a4009a604d383c781dd607912deda28690b5c8c664278191d50c02060203a203b180f6c0f8b03f499085160c64784565815a4c2fa1f521ffee18d4567617eb23618bd5c4306223058317eb8bf8e0e970397618d87ffa2b2c0acc0ace322fa1e251cde872e6fd70100511f6886a021b5ff7b22ca2c18161662eb6ff482b2efe143a5cc8a8618a311197f1f0c6c3ffd15960ace2ff6878983c70286d0b5c8c6643ff1905d16ce05b40300018040c040e8603a201d841d8c078203db03e2c0fd20fdf02d8016c80fe2e435458319084c82c3b9a1436e43007732251cc1d39056c842a010450d23ffd09e0641a03f022c580b120f9b43ed22b380a5046d123848a8b87ffb8bd515960566056701f51bfa03e6e0ffc085630bc62978787e41284a3983ad8dc20acbad310eea039603a5816bc8c6743ff18e5d11d663eb43020302818f40c7b074503b1c0fe4e3fd4565815a8c5eae3fc0f9d63fbc7ed63f81fff0fff702d81f39159c62e840bb0fff717aa1598159c0faa43e731b613f968d9f46bb01bf8cc843ffdc73862f5456581598159c0f1e0c242100511f68eeb31e9a103010d40436048b0245c080c0408039b239bd337e19d72f91de87b1e1a1d501eac0f7f07b921ee9340619a34360a1b091ef48d73035e02d181b3c0e0ab7bb0401447db8ebd114e08aa0244812281d5c8eab71db01d69168c0a6f15ff0dfb437f235cc1aec0e260707838eccc6c23ed18cee39d42cc03e590fa09f664703a38291ae606bc06b9037bc1c1c06f408350614dadd23eea77681e264020e39931745f4987ffa2b3afa4c286d0ffc635731c481d080ec0077244a395ba80ffc56b130c4a3e9d15978c16bef60eeb07ffb8d80c6308acb02b302b381e3c637e47355f3b850db8d6d128e3dc64a3898dd91ccc0752c1d763713075a3a6d1d5ca743295d0401447da286d10d4086b021b010201cbc8e6f504a22fbc2858211d05078500c2df69459099d0fff474503b1cc6108566c60b0e8f076f01da40e538cf6130c63206fbd8100511f68a1b47ffb8c6115960566056718d1510d404360394a1cd91cde8947bfef633b319c83a3c1dce0771076b03b780ed20ed753b3876c83a5183ac765c100511f68a1b47ffa2a68111409473075a206c0912048a075f03b1c0812090e0755a3ab9296c8e2646b98362c1bd60def044381530ce4c1ff80e84076003b938c64c6308acbc31307feadd50e5a31828bf8130908a1b465d03a5c1436e30803b32251caec60a1b44a3983adaeaf7f1e1dce8faa42b4e0eb855701e441436e2ff4c24232e97f043bac3090afe047870286d8a980766474b83c68ad317fba143488eb02509885509e00e5a17f02286d76a60791078f03c68c5ce6122161786321e1c0e97311598a71130c62a4442702158c52e8cbb465f21981198e865e065f819840cc8066c0679033e80d040d1a0347034b81abc0d6b034c833b80d0006b406a581e4039020eeb03c4a1e200ad4366e138509d0cb7c69fcb05ad22d6dc5668bb7083521c210d78071e2db58e71478b58a750d7806f403840d6051c4c8d73071d16dac1e2c8b0a0e44b85c81e0edda61e2f2fd8236881e40ba70078943c4015ab119c1c5263cd886014368790313da28ff14a410010852084f1015078443c4a1e2008008fff42b503bacc31e8b0a3119a10a4109e46ba478b23c5d1014887f13a0abf9d1c0e843906b983c1d1c1c106abf9d07881ee21863d16140eeb0200228690b5c8b5e463323ffdc466842904278202919768cbe43302331d0cbc0cbf0330819900cd80d17068d034b81ad60cf6067f01a1019dc0680035a0352c39020784478ba1e251e2cb66e03c5221fc5fced3bd021c080c912d6092a05058e561a65a85196e3ca132112be56a804fda156816d4864102f4819180b740aa64527988d420d40b73429d623183842ea6ede7cbf608da3884e0a908de7437a235cc0d780d9ebf9f0a1b429002698134e6218077581e40c432840047ffb7fa50852084f03c223c1d1014887f021cafe7afe3dfc2a36982c2c0f21861e6c8c0790c4255defbe4d184857f021e440800e19a2e97210a4109e080a465da32f90cc086624663a1978197e06610663019900cd80cf2067d01a081a340d2e069d833f80d08068a034801a640d5c0cee034001ad00d0c0d4b30d1a2ab8c34a0f1e07758f710c38e04b6072d01e20c3be61a0078703a5f0aac23e914348ffe07ffa10e4a77a887e0242227dc4f328976501e817a812acd90142cc81618c31e8f1a03c923c381d2e5c4d42f10789850d216b918cc8ffe07ffa261810fe2fe769de880c912d60a0b2996a1319099089db02348257cb8f285f202ad02da90a6c0636430d017a4139684d465eb23218154c8a5602c30396b0c7c7759ad327c0abf8e078a472d60558797a3cfd1f2c8fd74fb32178ae2f42158aa10619643a06194b0c72395c1e3c0a1b70c723bb9134f85361d2f863610ad6f72c30a6122143484a12369e18783ff183ac3b94286910ad81321434e0e83076a12841e1e078a43c86173b03c0f9b9cdd2d8240fc0dd3a02c487da865da19780d500d5e02ef0c56b0b68784847d23ffd087253bd6202207c820023ffd10fe614b30a7221580852084f0405232f90cc0afe7465f8198408720699067707c081e3c201c077581e441e340f0e03c401e251e0e8792478ba17887cf1769ab7b00791078f605e8200228690b5c84f0308c17ef4aa0c46af2fe434340a9a256e722ea17e000cd88cda466da19b90cbc0cbf03308331819d6067a033f033fc1a140d1f06b3035b819be0cf3067d834181a3c06b6067381aa40d600d1b023c3846412d639bc5ca381078135409666b728174462bd5b207ffc1001143485ae463323ffd0852084f0405232ed197c86604663abf9d0cbc0cbf03308199008722032468d034b81abc0cfe034201a000d680d4b05058ea1512d61c81026434cb50be205f22e3cb1b2516d4863642ad016f016ec0646154d5f7b03b32286d128f7fba0b181f82155c60b1456d9837cc1c438f5bdf10a1b44a382c7aff741001143485ae42509833d148c0a4703df03ce9c1a446af0543982dc3dc42158c0aa8b1b0f7160cc442b0a42f02ac28691436afd8236881e40c17a852004d396f6109e05d38305f9751f02542c6cbf5c3cae0f220f1e305b07fbcbe8e8ef2b7a30b1b33c30a1a4278174e0521642c7be8f0a1a450db826d0a405ffa425083c3cc1500790c149085603c881e25be91812a1e2cdbd843c882869c00e04f0302537eb8c0044ebe08008a1b42d738225148e07be07bb23ce9c11e076a44a397efeff75823110ac46af4b6f07b84cf0a2c583de428690b5c8c667035218000f0407e907ef816c018d407da43d0381b90942607707cda6785162c1f8214348fff429402158bcf4399d501b37ed513ee7f7a14368ee644a397deeff74286dc0a8893e04a381d99c0b0e05a453d82158c0ba0f1e301f83baede8c3ed9c00e8176162c1f864038df48c07f0791078f1812033c41e2614348f177002212840f220f1e30211812302551b4409e15bae33c4077ac00746d3042b17d1d8da20ef22f315f10858b82c5850fc8a1a4278180dc0f90c6d3042b077648da35b1608008a1a42d7231990ffc600703cf380090852084f0405232ed197c86604663a1978197e06610332019b019e40d2e03550357819ec0cfe034201ab019dc0680069581ad01a960a970e40880ac3912afe769de880c912d60a0b026437e35172e0be643288d9784b343ffd0a500856bf615f7bbfdf46df8c570a1a6fd70e675bf7a45d4101b37eac0a297e1a14368520072d5ff3839d25831168c1aa21bdf0e9717f037dec0e5807666370cca0aff497f09162c5fae0f2d0fff42b317e007374d4d117ec019b119b4866e432f032fc198c0ceb068f835981adc0cf3067d834181a3c0d2f035b0346c3e04d6c83bad0aae4ecf1fcb78910d9e071d07f2c4e828e0b46bd5d9f8fe68fff83ff03ff834941f855cc207ec874b839680f111aea0ed4858c0f7908fa47ffa35190d489f5c432f0198408705fd20ffc0cda5ccda32fc1aac2f5e8da22fd84e1b0fff425c010e6291416b91ffeb99d4336233690cbc0cbf065d833fc1a0e069406ab8355812d60a972fcb221e8bf1a8b9b05b52295abd4c10010b5c87fe07ffa202932920a5702aa29f38ca5428690b5c87fe04c7a1319172e050617cd066c466da19780cc20d6603581c89850d214603902b9ba4d928d6683b32163078bc10010b5c8c6643ff16fccbeb086010301016c018d4062a46af2357d0d64865e065f819901976069406978355819d40a9705eb811e10fc08b1602c483e6d0fb4d4fa12dba20f84054100111f48fff6fa4b5abcb9eeb8df423c235190d48883a0234019780cc2066cad8d0789458b0f17850d37c99127c04a10515828b85fc0d7a86f9eb5d8c765d7cb8be7287542f8907ba847db7ccd09140eae5b57a29ee035d78e18dc245ba477303b7a2a84100511f6881602060245c0e880e6f62abdf1eaf7b2bf811cb57c7620d4873a4707a58311aec1be2bd0cf3e61dd65f0e43aa03e2c0f74c6df6f8937988ba6e46d117ec5f10850db60dc76b56f6dba7115aa1e345f084276179e8bdf4c579bdf15efc23688bf60bdfcdf0103c8177e2f7c43b186d5e8a7bbcc107d407575e39ae9b97be41d5d78e21d2e0a1b6c1b8766af0e0bf8111f68a1a45af2319dbda685960597839e81df60f7f03e827d991c0e87044705a35cc1aec0d7a070701bf01c5428d305ff22ffd1e7e8bea02f401344733a8b735ccda2e2c4b60da421434dec0426881348ba6e0eeb072d17b0c1d2e5e38535e267a833fe0bfe4f1c862b0ce3c1d500f74a7f51e770a1a42d723ffd8da22fd82f4d239a80ea807ba4d50a67a84fea26bc453d82ff91e7685e805ef0e6757336866c4294814a80cbc0b6a62eaa33fc1a0e087a025801325131e850e050f1540112d69dd4021c40e88200a23edbcd68816040b810d010d604060204039bdbd065e8c6dedb74e22ab41cd9337e19d72f43223ac41fc1cea1436872944a3de7c850da13b0bcf4072944a3979e07b8c946f44c3160a850d213c2de9c286d128e5e702b8ea1d1945eaa4434964173e850d2776409dc09df236845818200b796d10340eae5b57a29ecbcc084ec22bca286909e16f46bcbcdd38b7a30a1b4747a251e035c28690b5c8fff6f1d23bd933d419ff13fa89af117fc8eef42f402f780bec399d5ccda19b10cbc0d072dfa214a00a52052a077ba2da98baa9aa90258021e835e404c9478322878ea3d78d03c5577f41436876c44a3930e2ba3c286918ce99ea0cff82ff9315819c742fb0e68c0c8094a0071fa1af80da41fcb1b4d22d69168c1ed5427611c9c90e684f023620edb850d23ff81ffe8744076301e081f1607e907ed21f514fea26bc4cf5067fc0f4085e805ff262b009a2399d62ea02fa80bec39a30336270011e6c865e02cc810e40d284b8a1dd6078a6dedb74e034141e260f14dbdb4cff974e020d41e260e109fcb05adab4ec5ad42ab8aa0c39ba6a68819b119b48cdb433721978197e06610663032ec19d60cff068f835981adc0cf3067d834181a3c0d2f035b0339c0d600d1b0787175c80f205d50077596f45ba741c812edb87f2c1ffe8789478ba3c594e82dda613952382d1e0e8d7306bd010e41c1c0e3a071515b0017fc8bff5035078487ffa36790da086d25046035cc0d7806be071301c201c7e0bfe45ffa1e1110fe56c823fa8b5eaec3176711c0e8e0b46b9835e81c740e2a05ff375f85ffc2d7916b68b5a53a082cfc168e05a4083b2715d8dba86bc06bb035cc0de206f40713837fc32bc1a2645ff22dac17bd751a7270dc4d4713238a91ae60d7a070595cbc5ad4319d17b60bda0320217d016bc8b7348b881c2116b486bc02d2107682d723199176e5d514300818080f045d5b07cda4e290bc40bbf02f081c211fce9171035e03159161406d003f021f693f969d066b1287e04585816101fce87da45df017804d5411714e835d4e6e9c03baededc3bac0f12906a438421af00da01fcbb9a91a0a0f9d0401447d23ffd15340b3e448d0121110fc0abf4533015212758152a16141fd03fbd0b0badd70a1a426881348145e0a1f0513028a8ba580791078f03baedee416b918ccdcf645e5173f5ba4a0788ba17040042d7231991ffe8b0b1c7d218040c040c0602d90d8240c54847846af21ac10cbc0661065d819c019d60cdb1af5820295054086f102708db8775839681e1c0791078f01e111e0e8e97078d01e250ad4270a0fe597352dbbc7f951a568661035201e40b7f29dd9b99b078e2e60a1e441dd60f1e03c223c1d1cb40e9703c803c381e3407882e692e4a80f12856a138507f2cb9a839386e26b72891c4c8e2a4533035cc1af40e3a070582d69167e5b6b2e650f16847db72b0633c1e290ad227f56df1a2edc16165c6f2df98a8a820023ffd16140a572e040202940948cbe443f5c0aae35229980f100791047da319d1e3c0eeb03c223c1d1cb40e9703c803c381e345c6f03c4a15a84e141fcb2e51241a9177e05e10384245c40d780b5b45ad21c7898143c5e08028b5e47ffa2a687270a8f66e26a38991c4e8e2a435e035cc1aec0d7a037881bd01c7406c406df01c001c16054842a522d6910545b6b0d15814c91e2e8bda02e48130911f68a1b47ffa2a680a000501024622cf80b4816b208008fff44378c7104064880a423481269197c8cbf19ed040045858e37dad5e083e08f15bfb2dfcb711d161407880775839680f12856a078f01e441e3571661c0e8e0b46b9835e81c1d620e0f088f07474b83c381e2e8f16538507f2cb112a74145df817848b8c82303f96100c45ada2fb817d69c6a080088fa42d723ffdb8105c22432f032ec19d6069806ab835981014886f2e180121110fc204e6df1233690b640cbf0697a97682d721ff81ffe8456047923399197e0ccb0679834bc1aac04125cd90813c2aa423e91ffc0fff4336019c81a5c0d3f023c223c9b826887e044708128154ea7ce71c10400447d23ffd67fc886f101922029125c0cbe455da32fc34cc21ecb800865e0336019c808f08468179535eb866701a601aae331058f0dbe2858596fcc543c69280f105be4472b83bd934141dea080088fa47ffa1a451a4c8d275b2ea19780cc20cc606758336c0ce80478441d35b68d250396903ac31990ffc0abb42af219445f3c7f2c5ad43c3c1ffc5bd82de98f1b826807c090f1c079007755508872d01cb040205bc30f2508fb4633a38390e108d73035e0381c0da0071e0246219011676da321e1c5bbd43c603a580f0c0eeaaf510a1b5b5083ffdb7688acb02b302b387a120f1a7b8f0a1a43c41662509a204d2050f8289814540e96078d03ba80f1807862dc5a178881e89e49204c21e251c1c8e0f438421e381d2e07900783a2ab81ae60d76035e0381c0e400e4a036801c78b71cd9671afdb755850da1d9909e95be21436878e074b81e400f088f0753fa81e29b3288a36051d013d009e409e703b323c2d1e14db6503c4a15a851ec86bc03840e4d91c4c8e2a46b9835e81c160b5a45adb5cbc78bc23ed18ce8b3a059d819010b4c123214f65af0443b821ec10fc31c42cc503c591e2e88fb45af2319db112db1345a382d3c0b4859b1435e035dc0d8006c20364037e80e100e362d9c8190117b60c1e2cab231791c8c8c3b057b835e816e685784579a1b8014be05c90233212402614100511f488fb47ffa22281c748e3f46b981af80dbc0e260369012312e2a891a040581211663aace9442f833ad0a54045805ed018400cbc0bfb462f2332815f40af702bf0104915e6842644a581240099425fe08028c676d3b16ac470e286bc06bb837f81c6c5af346b98381c0b588599059d96be80c809615471da35d80dac049e5367811c839b2cc7611f6861c05f716a18195c848c4fe20e4a8633a38e80e48e1ba1e2edae546932d7ed0cc20584066d83c5967fcd8896d5f38e48200223e911f68c6747ffb66541e2cd8896cd336af871c833fe43362336971e6865e065f811a408ec0cbb06758332c19e6080a42422247d103c052a020922468a124859904a583268b1a2048c42d216ac4301a16b218ce841a029a011a8b43c5a5142d2169d8b5568d73071d01c9070dc8b3a05ed830780b58864c535587048200a23e916bc8c67436f0381c0e3205ac42cc82ce870e286bc06bb837f8081cda860320238ed1aec06d613678121119d68676432f032fc0cd8067206678cff911dca5c74437022ac095c39b72d380b73847da2d790c380bee062f232b90c200aea039322dcd0b008afe46bd024d80bb40dc7133f0e0e4384235cc0d780e0714ea38718200a319d11140c3b05f59695070e28640435e038e91c768d7706bf81b081c6c0d7306bb0103910bc0c5e4703838980dc405ac45fda266d0aec097b08330bdb060f09f9c62f4100511f68c676cd8a1af01aee07080207368ec09188b3b021d0232c708e849445a3836991b548d73035f038e81c8f669e18ce888a06cf2367d0da48d7306bb01af80e4006c60371038fc08885a25432f019b00ce433fe4477221b8115659a8b38305ae45af233381a8c25c74257012c6b96c100511f6888a0495166c50d780d770384038d8081cd9fc4437010e867fc848c4336236791b3e865e06b9835d8199c067a070381b180dc425c7424d21110095c0b3f04cfa16b117dc5856080288fb45af36789115608cb0417023b90918867246cf2367d0da4865e06b9835d80d7c067a036f039281c7e049a5cdb81309167e24cf16e708fb42d722d7918ced9c1459f82d1c169e049a467b233dd0cf88cbf0330833181a8e0668034d0971d157e84b105ef02da95cc005ba024622dcd09288c3b06d3231791ae60c1e330708fb45af2e11c09188d9e46cfa35cc1aec06de070383928736e05ac45b9a58551876b04211f68c674368038280e3c0722024622cec0b588b470e6d5956acd0a32ed520c865e0234b89eaccd214d008d425c65b00219c930935eba0800b8e404052cff908b06bce0b095bc28e4e856a03c4b663ca9f61d9a1e2eb8c1078b216106bf75bc20b08812a0f180e9603c303c681dd446d12ca822edc0bc440f44f24902611c1c8e0f438421e381d2e079003c4a2ab81ae60d76035e154206eaa8e070390039280da0071e0783b659c0eccd698959f08fb450da319d0b080f16478ba9d0517ec05fc2cab016b116740b3b0320212310c380a17195d0a1b4633a2d1c169e06404280b8b6878781e38b0040e5a047d2286914368ffe07ffb61ed09d80a3f051b028e809e804f204f381cb01e368e9703c803a580f18078603b323c2d1e14d7a82a8403c1db10485661cdd35418a9a22fd82368819b119b48cdb433721978197e06610663032ec199c0ceb033d033fc1acc0ccb0679834bc19ce0d1b035c025acb04e07846c7a81e250ad428f6435e01c20726c8e2a46bd0382c16b48b5b459f81664b1f859010242211a40a08126a14348fff421c022b809f4247e11f48a1a443d821f863884cbc427d04848200223e911f68a1a463323ffdb0140f17478b36225b1908877043d821f86388080a5c54a1211103c052a022c0233c123404fa048fae6c808248599031b2252c193458d1024621690093ca7190b590fff454d022281b3cae6046b982fcc1b0e06de4be508fa450d363080908892a028258b48200228690b5c8fff421c022b809f408ee5cd9011a87f4e080a54518d6285b5423ed143485ae45af231991ffe84691c79a23b90934841a029a01081096208ab059f8168016d4863642dd014a40c8205e904fb0e1c50a3286bc0643036581bfc0708071b0155911cc0b734437030ec708e0c5e42c02123115d439291b3d28f653a0a1af01c16870806bd038a9c9b43ffd0f1485690cff867a88d748ace3dab0e9707ff01cb01e368790074b01e300f0c57a82a8403c1db06647274565815a40ad42fd8236881e290f12b9ba6868154180cd88cda466da19b90cbc0cbf0330833181976067e067f834281acc0d2f069f0346c0d70096b2c28143443b3410010b5c8fff6c1b160281e2c8f175c6081e1110fe58272c14826a816d485292c18160987306d7d94201014d0083c054461c8a10e0d1f4251e370c286913bc09dbb0090a1b449f01289bc0c286918cc8fff6a802141808704ad00c6d3f2a02f8898fac078a1a8200228690b5c8c6647ff021fc730684c845cf817c816d48966431b2305c4eac883f04fb026e909b8845a05bd017040a88161a140e087f1cb42e60d12bce3921ffe85840294096dd6c7a8a676b370a1a450f580083c815420f8141e401ffed5080f8101e290acc39ba6368819b10cbc0cbb033f01e49afae57e442f1103d16eaa8e0e478523c2d0f12858406b983c5d1e2c8719061f1fcf850db1c9d0ad40f07478523c2d0f129fa5450781e1110fe39835f950966820d03c1d14368f0a4785a13f8af9a078942b5017893bf414d04b6e0f16430915f0981e88e0e46b983c5d0e320c3e0c610401450dad6b53f4a8719438d238d9141e050906b9835d80d780d72036e036f8a1b2840e44b7810e812ae25fe0b5c8fff5b1ea2a1d17364b8616ece66e1434893e0250828ac145c18484200a23ed1ffed7422bbb22b2c159c577c6ba315d8caf1a574744530229c0912048a075f03b1c1d568eca42f140648200a23ed1436840c048b0245c0e800e8a0203012180e6c87464737b5c750bc404f404d3ba92877381da40ee20ed6076f03b2deb5d5da40ee00ee703b481dc41dac0729076f03b2c1d1e076c42b48a6d5b4d55d18aec65760474503b1c8dc23eaa1cae074a23708ef68200a23edae9c8a7b2ba995d5d0818091703a0406ba370930e10fa00f5aad310401447da206c09140ebe80d708fb4d2503968ae8e848902450dabc75751b8664f439fc0ebc07c2236c87d282d7231991ffe8aae02b315cc5178e05e405e5039fc0ebc0efe07e583f7818d607706a7c570cab8415ca83b342d1c0b491b76133e8b6a45f5b9deab8483bacae468e8a076381f390ad5327a1436d71b2b892269cae3a3dc4993d07442a84072e847da122409140ebe0755a3b297cde856a02f13d048633b5c390c7c0740ae192878072d13279ad30856a1eaf4ad314370a7b2b7f218000e880ec603c101ed80fd20ee66b4c4c32850db54203e040766656983c7ab7bc3c6ab7943bac0f220f1a072d03a5c98708f0eaa0f25b7501b014d071c8204e40951dd9ad8b058c1f7f04016b73160c8eecd6c78537987c8200223e9143485ae463321ff81ffe8b9b02ef2259916ee0b7a02de02dd80804041e023c223b9161456cc421c011810908d5002b5084dc87ffa68f90aac9c92aa010439ad810b0b6c7b0cee6b6b0fff6b5a02a2d8d9e852a8bab08fa450d2319910fe3dbd6b4f827dc09f80484431b33b9d0b40f6fa0b5c8fff63658a8a83ff11b843b9419c90ce8865e0663035181a4e1dd98d9f0a1a46332c71040648504023481465093489f620ef08fa450d214380a220a0b1cf80484843fd3bd850da15a8aa4484ec051f028d8147404f404f3013c41dd40e960200223e914348fff6aad2134409a40a2e05178287c144c07844783a1e290f1c0f1e03c403c3c0f18079003c4a1e180f248f0a4785b56481e2ed6534eeca17701a8c8d4743522352d0cbc0cbf0330819900cd8069106b5833d80d3206ac067701ad0198e54a54437810e06388080a4242214d011ac049a42d02f938200223e91ffec870078b358410804087b029a158a8ac6086190258958c80908843819ff219b119b48cdb432f032fc0cc20689034c01a8419e60d260358027290a888629426cc9e28675b488c33b423e91ffeacc16b0b010e04022151211f487fe07ffa11f811ac4aea6b0a158580a888691432f019e80d300d4606ab812690b400be72904a15402af43ffd0a52e42e0c3204b102102e3702734100111f488fb463323ffdabb8892a023f021f8ab36886e04378202919768cbe43302331d0cbc0cbf03308199019bc0d5e06b5833d80d3206b406a581178a986d5e01c6821860138c0636424d33251167e059902d62381d0e088d7306bb036781b4e048c4463049486332299c0c32492ea8cb040042d7231994064559b6ada0202959829015465da32f90cc08619032f032fc0cc20cf206af019c40d140d6f067701ad00c5288d70304013991396863645cf81364194c891f459f816640b588e0746b9836781b571cb211f48fff440f014a85b268a67030c815110d2286924693a1978197e0cc60338033ac0d120ccb03588235c0908862944e5a22d809b0104a0800b3fe433621978197638d544052299c103cb64e0b5c8b5e46332319d0ffc0fff4214010a8111e044917b7a32ed197c86604663a1978197e06610332019a81a5c06aa06af035ac1ade06b406a58b0f13bb20b9605af818648d92862942a1018180c10063645eb8326817be0556465321664167e05ac4703a1c111ae60d760707038e80e420b73432022f68326423e914348c6647ffa1e180f14878e078781e300f20078943c923c291e16c6fe2369953155ede8428065da32f90cc08662432f032fc0cc20cc6068d035781ad60cfe034501a6419dc06b4034307fa0390246c942a012f58aa540484427d0146514140636459bcc94850d231990a08051944fb018d97386c92e09650a1b6a84a1340134e09a6074b01e180f180eea03c801e381ffed51463958f7387ffb54400f14d50d99ad078a47ffb54290f128f07638f8784aa628789878f5507825c4872877554fb8683a1a110cbc0cbf0336019daa31c23e914348510050584f7044dc1e1aa7cd53a07ffc1e3aa65410011ffed4d12a712197819760ceb0ff40e6e919b48cbf06979539c0abc85340405221bea6a410011ffe887b18e215350405428691ffe866c06970a171127e04a00ff4219d9197e06a22a69ac710401c852a0aa90ffe02d10abe834c21a650cbc0cbf0336019d83fd0a172a1b88c472a13952900f1153128da732861d2d52fa19f40d0e04dba26e90c1412aa0f128f0f03c61529c8da6078a6a56221fc0f2008fb6650a7764109c0428198f280c912545194091907846a5487766426d1c2466381f820f14d470a8bb2f731e2f08fb448502468a8d0878945dd017701d2c0f0f03c801001080288fa450d216b916bc8fff45b5235190d488d4b432f019840cc8066c0348833b8198e2f6f2a35b51c114940a4e07bf01ee97ce246d342422813909a20a2a0437021bc1e76a7f2440521af00a680dfa1c89b21b0160e3dde1434c709426881e115fa83c5e14348f07426946fe874b01e20a8c81e2630a818daa8b7518a3fd09bfa1e1e078a43c6151740f212886143484d1909d0a1a450da21380850042a078781e300f20078a57b7a405519768cbe43302331d127e087e032f032fc0cc2066403360357819ec06b406a594ef439020f07478ba1400a85c8a06296ea233c08e2049a4785a2cfc09dc31e6078b22cec118c184c0b590a1b4290b4ee51bb68d73035e035ca9df4100511f68a1a450da2d79176e0bf602fe149f51214091a29d994fe90a440a4a052703a981efc0f8b03dd23dc9a55a88cf2a019288509a204d20517028a81e54c870028003ddd0a42c86c4d438dda847d228695eded34f43302198419dc04844282532b874b14fdda7ac1e260f128f0f0200a28691436878c03c801e29944284d10269028b814540f076438014001e2c8521459d823180dd88dda46eda35cc1aec06bc06b90369c1b3453af023e223d90844103a14348a1b4427010a0085453b946b9835c81e1e078c03c52bdbd202a8cbb449f821f80cbc066c29de83c1d0a00052146eda1af01b35444614348fff4269010e444d423ed14368d970376011f10922148614368a06028d03a5a9d6c1184087412521e1e07896987a233c0f18534f03c5228690f204a21426881348145c0a2f0513028a890e0078802002286d18ce888a03c223c1d1e2c8f17450b0283c167608c6023803c2da6de8402043d92ba910dc04945c23a36991b4e86d446d5235cc1aec06bc035f035c81b1606dc037081b901be60dfb071d01b301b9e0dfa038b0391c088851480c81040069ada19780cd8069129b002029202a8cbe5027221f8197e086e067b0e369c23c3ffd103c086f02950c27d714c100111f48fff465d833ac10148484440f021bc5c52887e0533b8d5847d221385ede84280215032ed197c86604663a1978197e06610332033e81a3406a606af033d819dc06b406a587fa0090887900e4081e2914348c66443f012690b4006366994a13ba988d18cd7de213221ef484711e9d0a1a69912134409a40a2602248ce643c2428690b5c8c6647ffacc790a32843904fb0322c0c8804a90316218a50a8405c205b5218641e2e84711e1752ad078781e300f200a1a696e81e2994428a2a02002286914368b5e6510a134409a40a2e0517828980f088f0764380283c1e2c8f174785a2cec118c08f646cba1b311b348d7306bb01af01b3c0dab06d381c84211884944326221b808740b87150a142215be8840205cb2e29850d221385ede84280215023dd0f148cbb43302331d202a8d974366219780cc20664049f821f81ae60d760336035780d680d4b06d387204a57231e6078b22cec118c049444370226909a233fb0f090a1a450da28a813be04ee198f23c291e16886e0231014248dba125208028a1a42d722d791ffe85220525029381efc0f8b03dd34a001eee8b07029414a195ede842a065da19810cc48cc7432f01984198c0664066f01a440d380d5e035a034dc1a960a864e408722514ce0ad704efb2d0850d32885721484d10517028a9ae7c231890d8a92811ed07880633b468519340c6e074b03c3c11f68a1a450da2d790f20078c03c521e25a3bc4a21426881348145c0a2f051501e111e0ec870050b03c591e2e8b4729260123121188d9f435e035d81aee06c206cd036dc0d8c06e207250d360133e8cae45d58d37d0c40047012d5040144950237ca3f8d23f1a4d9490d08420846a2cd0401444501039405a10ba08028a1b46cba36691ae606bc06b9036781b56072407050cc5d96040cae42d6213f8081c8c2e0310016641e14881e0785b47fd0a68521f46a32351d0cbc0cbf033601a46905c3199a41205446908018d90c10062946af21ac10cbc0661065d8333819d60cdb724f0d6646b3a1978197e066c034c81a89ac2c31990d2286924693a1978197e0cc606b301ad80d6332760800a032150a080a8200a2d7911ee8d974366236691ae60d76035e035c81b160dab036d01b841bf6072406bf0cc5d96040cae420732bd00c40046416fa225a8171405c404cda12f820cc21380850042a047da286d5ede8cbb43302331d0cbc066103320337819e40d5e067701ad01a9651940246224a80b4c0a1703c6023e93fd0203202422286918cc87900e40818d9a362b9b24515022ac63cc047c445fa365d0c100d730314a1c915bcc31990c6c88fa449501698406404845cd92cc7911560877023e2365d1ae60dab2426049e847db45881d2c0f0f28c7221381e2ed19402462237c0b4808f74c254d8c86cf21b411ae606bc06cb835de888c1e2511f68a1a43c801e300f14ca214268813480f088f07478bb45e4091885a4046f945c59b1886bc036103669a6fc286d18ce8d9e4369235cc0d7c06ec071fa8578200a237c0b484d8c435e035dc1b34349b047ba103908424b0244cfa36bd1af4371e11f68a1b4633a1468a1ee048c46cf21b410da48d73035e01af81b0e0d97036c01b780dcc06ec06fb8381c0e400d7706e5038fc0c808e96a25d0a1b45078135816bc8b4f032622e1c5be885d405d582ea8099c896e689b823d90b028aeb0ad9040142be011c0081cd130030b2119288a4255c118e26fa08028a1a4787944480f20078c03c521e25944284d10269028b814540f07643803c591e2e961513c4816b10c988c2612fcad26d08c8057c023e220a85794213811ee847c4200a28690f20078c03c4abdbd197686604663a19780cc2066406af01ad01a961c81078ba11c408e00f0b4207213b808c831e61e2d08fb450d2286d1ffe850a049b83a581e1e50e34427023dd1b3486bc286c81e300f08878a43c4a3c1d09a31c7e1434879003c601e110f1487894268ca21874b03c3c0f19434618ce8d8a06dd036fc0e3c096f032022f6d288c1e42865434391a1e865e065f833ac19b532ca14348a1b45af3407509a204d22849a2fd80bf81e490f5b81e2016e68e0e4707a1c210e12870a46b9835d80d780d7a035f01b041b2e0da603760381c0e4006c6036501b581b6c06e20374837581bcc06fe0381039280da00dba038f0372c1bec0d7b1a6c01e111e0e87925a17a14680a144e5267df500283c45085863323ffd087033fe4336233690cbc0cbf06b3033cdcdc410011014887b95d50a1b43c934141169e50742729341eca036851a27968f07850da319d18dc06540318a9ad90a003c1e11f6890a049d8169809384ccc1a4d823d9a0d4ccda1e0f0c674320238e91c76871e471f238fd1ae60d76035e035e80d7c06de03760381c1c4c0719036301b581b6c06e20381035dc1b7606d21abd8784847da286d18ced023448501e111e0e850a2815133309b1886bc06bb836dc1c6c0631431933e14a01805214324819016d880e3a471da38f91c7e8d7306bb035e80d7c06de070381b180dac06e206dd81b49abdc319d18dc0bee280aa1af06d8ab871699d0a1b672933b68a038ce78450b0784a7fb878aa75dd003a66613dc80c62863267be13e16719c2d7918ce8708071b018c50c648ca7061b8d2685b9c319d0dd88dde46b981af81c7407060320219202d653b6a73c423ed14368c6742d633ba909240b3b0655014240ad825b468b508fb450db386c9ca4cf9e45fb017f09c3a8e0e4707a1c210e12870a46b9835d80d780d7a035f01b041b2e0da6036f01bb01c0e07200363036d80dc406e906eb01bf80e040dba038f0372c1bec0d7b03c413f340a42849102804f8e850da146811f68a1b5a6c13ef80b58ceea424902498142c047c44b7821380983335a08028c6745a7819580c808b4e432621e49183c0c1f05df031680ad809ab27d00e6219f4c84700207225a808c204ce424a210e84b741005111408f75a4d81605108e10ba08e234df13ad4eeb45a781e4911f68a1b4633b3e3518dc06540318a1c714d6c86be0248814000d9c4da908f94f69266613dc80c62863267c282d390f113df214368c674380a1c091ae60d760376038ec9944148611f68a1b42bf023d9092205214376235cc1c1c0e3a527f0a1b4633a1c651c6c8d73035e038e81bb633250c810401450da14680f104f2d27a821af01c0c0e0a038f02d3999ac884e27aa823dd08f8a92d423801184505e1c661b2e86ce46b981af81c1cdb1a16bc8c6746bb836681b6e0708071b018c50c64cf454647cf0e8633a19011c748e3b471f238fd1ae60d7606bd01af80dbc06ec0703838980d8c06d60371037580e040dbb036902d39187c4e5373110b5e4633b3c580c80a6b6071d238ed0e3c86314319235cc1aec06bc036f038981bac070205a72a2f9187c0bda02e40a341cc442d7917b64f08435e01c201c6c0631431921838517c0b7345a72175871861c061bae0e06038901c500e440b4e45fda1931183e060e2779818c50e32a7e706b98e621996206e40374011c41356275a11f68c3b02bf017e1099836d413f92124047b41e2276ec319d1c14071e52530a1a4633224fc10fc204e664d019b10c6c865e02d0201583c933b689d9139e216bc8c6742cf016b11c0e8e0a4705a35cc0d780d7a0707038d81c54063143192323c0c1c20b217f708fb4633b3aed19544e950318a38d90e3886bc035f038280d9c34040b5908fb450db3a980b588e07470521c191ae606bc035f01b241c1c0e3a06cd038d81bbc0631549f814851874049168b508fb450da1248124e052143762376d1ae606bc0364838381c740d9a071b018c5527e0c3a68b50401447da286d18ce851a0655028580c628719438d238d90e388d7306bb01af00d7c0d72036e036f81c1406ce04b7816b10924047c442701088081c989099ad08fb450da319d0c80b456071d238ed0e3c8e3e471fa35cc1aec06bc06bd01af81b2e06de03760381c1c4c0719036301b581b6c06e206eb035dc1b7606d202d6218c509240927047b21485139e050c44c3357b847da319d1ffe8a9a0246236791b3e86d04369235cc1aec06bc035f036381b2e0dff070381c640d9407020384038fc9c3a4e3103c9218c50c64b66c149f938cc994616b218ce8654169d04014633a203c08140f8e4318a18c99c44865405a7219010afc0c1e060f8233847b4319d0b588648032024b81a46c1e2081e81e4a11f6892a04851372d17ec05fc03c9223ed14368b5e42f002ef80f100b7347072383d0e1087094385235cc1aec06bc06bd01af81b0e0d8e06cb81b780dd80ddf06fb837fc1c0e06c6036b039281b74071e06fb035ec69b04ddb02d6337b10a34093702854dac8200a319d1ffe8a9a26c62127918dc0cae42370237c167c8c5a020722b6808c8047c4415057a847da286d18ce8b4f02d2016981276049c056d019010a4288f65a4d8192413fe2633119d08fb43c921e209b8a893b024e4d07847da286d9b30851a049b814289b7826c346b9b48d8633b36a00b5886480325018c90e32871a438e235cc1aec06be036e01b101b7c06ce04b78944411ee884e99ad0e074382238291ae60d76035e038e81b1e0d9a071b023d96936063143192d9b0183e233a14368c6766c5231b89b1886bc071b018c90c90064902d624bb8290c3828231c16b29aac884e26b0a10051ffe8a9a2691211b89ae48719438d238d90e388d7306bb01af00d7c0d720380038280d9c040e42d62521823e42d7918ce8fff454d018c50c648c3706538d26816e68e0e46b98365c1bfe0e07023e2d2102d64319d1ffe8a9a0320333301c74847c46b9837fc1c0e0719690d08fb450da2d7918ceccd6425c01e209a44849c046f0237c126c4d35435e01c601c6c0631669981901188c8e3a471da38f90bac0d7306bb035e80dd80e260371036ec0a42b4da9a470a1b46edcd25850da2d7918ce86314319230dc194e349a05b9a38390e108d73035e01bb06d8a0521427f4ce185af2319d1ffe8a9a26838d2351ae60d7206c5836ac1c1c0e3a024f2190169b086cc46cd21b391aec06bc035f01c001c14071c02d6218c5998018ca11f68b4f02d20169812740a1b4633b333011ee88f65a4d8213899ac84b8266d04ae90c8084fe071d238ed0e3c8d7306bb01af00d820d8e038c836d80dc406e90717835dc1b9407081a268d37c135604e8050d23c291e16878445038276810ff32fa1436ccd5028082f6d357521c8783c286d18ce8649060f0307c0a4288ce46ed235d86c7c286d18ce8d9746cd21b391ae606bc035f038e81bb6071c1a038640859f230dcfd3532bc3fd0e606080088fa465d833ac10149fe802422a171116c138e19b51fe873750b5e45d785f88675a19d919de865e065f833180cd8068403408113112d612eb71c90648167d06490c811dd994434c38077581e4664e5325031b43c38991661221acc8d6a432f019900cd806785fc30a1a42d723ffd0c1009f60314a32390c3205e916d50788263f83c7899000789450da4ec50d784c8144d3bda094a03c48a35d8f96850da28f8146c09e6027883c7a63c41c7a61d4319d1e34078948d502d6916b694ca0a6b21af00da00dba06df837181c0c0e1f038901c7898748bbf02f0841a91c1c8e0f4385235cc1aec06be06c70365c0db00de70365037981af6105b2629825bca7b4100511f68c6756a21311c09188b4e4249032ac08f488ea442511b88200a23ed18ce890a02d3012700c80847a459d023391016082f053d05498633a9b7883b43ffd14f60ace078703c680f2247be078f123d91dd40e96078781ff81dd64b804427010a008542f6f465da32f90cc086624663a1978197e06610663019900cd80cde067d034680d22069c03530357819fc0684034c833b80d0006b4069b8352c98103c7e0b480b4720970788047da286d979684ec051f028d809e809e6027881e290f24879003c701e180f180f0a4785a7fa0390246c958f303c5d0a800f1653a0a381d0e088e0a4705a35cc1aec06bc06bd035c81b160d9e06d581b841bf60e3a037e036681c544bd603c232c0508e04b021731847a850d2319909a2087f0503814655fce89f61019218d90be4a722978884d003c801e380f0c078c23f7878aa481028690b5c8c6647ffa1e29974284d1043f81e400f1c078603c601e495fce9fe80e40810e44064896b050581321098c85f102f90259916d486364277014a40bd20c0e028ca170913ec12a60f20078e257023c5d11f48a1a42d723ffd0f0c078c03c227fa039020ad725c312d610a500b0718f322a1913be0a6705b52182415cc8571424708bb850d23ffd097004d2021c8c38c44d42869959e84d0026881348145c0a2f050f828981454078603c801e380f18078a43ff12b81188e487025b503c7d96712d62080288fb45af2292814960a4e07bd23ddd4e828e074382235cc1aec0d9e06fd81bf0524c486c09190f17447da286d111407844783a3c594e828e074382238291ae60d76035e035c81b160d9e06d58369c0d840d9a1a6c0a5ec09188b3b046301400092888f6423e210e808e010ba08008401447da286d18ce8fff451b028e80f100784478b23c5d4e828e074382238291c168d7306bb01af01af40d7206c5836781b5606e106fd838e81b4e06fc06cd038a89602841a0405811c09604048c448d02cec118c0494423d221b808420846150a0267d10148bee02950bc990c8086414f67044152f7040145af2319d081c8464257a0b7d1170c05c405c3817f915ec8bee2c1b08fb45af2222817560ba702ea02ea8133e8444449b12c2847d216b95982b3fe45af812c40cd8865e06758e469c6cc286d16bc984843c4079243d6e117105b9a1c210d7806d0038f12b4909e81e4a920436490f45285e1fff079003c521e380f184a22251291b4c8da2363d65240e6e90cd88cda466da19b90cbc0cbf033083318197606700675819e80cfc0cff0683834280d120d3606b30332c1a0c068c0697834e81aac0d3e068d81ae03f928400447d228690b5c8ffe07ffa14d00a7c0a67040522da9161e8ad70437929380908887e254121458143c051214052e9a0125c08da427112a1d15bc059a02092f3a90ab0815e1ffe85564553a17a40ab0f3aa143485ae463323ffd94ca8511028a0a02974d008da44b58e5a009644a6d02ab217a416f606364573a326c1174d7f218cc8fff456f016680824863642540326dafe4286918cc8fff652da2b780b340412431b212a0129ecb0e143485ae463323ffd0aac85ea02f482dec0c6c8ae74507022e813f614660b5c8fff459b022dc0aac8b7b15cf0400450d216b91ffc0fff449f81280144e1fe84fc8033ad0cec865e065f833280cd806820697034ec1a7e06aa2076a14d00a7c0a670405280c816d48b0f42262e9a00ab20aa753e70815d3ef41ff80f5449071ecf07860200228690b5c8c6647ffb1b4c8da2363d6368124710cbc0cbb0667019c019d6067a068501a600d420d5b06b3035b83fd01c811cdd2336919b6866e465f81984198c0ccb066f833cc1a1e0d2f0350035381ab406b603580346c937a8a1e02890277c09dc06260627927710804087b029a022fc0a88852905b53278963c2c92e054d81538191c18da11f48fff42422a66d08700a9b123f0400447d216b918cc8fff44052236810de052a02a22299c50140b6a424232720082485c24247017a493802a9e080085ae463323ffd103e0b7e1cd9015510c6c8aaf02ac0ca68200223e9143485ae463323ff81ffec95924c401211117c087e24d00202971aa886f02950104914ce0b6a45bf017000aac862942ce219180c68051942820c36847d228690b5c8c6647ffa14d00a88852905b5324b80c6cc98d0314a19100a328a0b024b012644e5ae36611f485ae42e701744841e2afe080085ae463323ffd0870497a0405222fc10f62c661cd902da9183639c40c6d08fa450d216b918cc8fff42950151114ce0b6a64b401049091c091b02ab214650bd20b7b08c786368200223e9143485ae463323ffd103e0b7e02e00e6c80aac8629431b224780ca01466080088fa450d216b91ffec93d0242210e009f449490405214a8116c041242a2212a1388416b91ffe887b029a0b1985336854445b522a6c0a9c3fa743040c8e850d216b918cc8fff443f124b50a680544429482da963c28a9b02a7124b828e618da17bea72208008a1a42d723ffd1014b8d54437814a814ce2cd405b5226a811b404a803050a0290a1c137208008a1a47ff03ffd0cd80d2e069f8a171127e04a00ff427e400cec8cbf034c81a886b0a080a5019014a86346113214368f6e6386213d0134e08fb4633a1780177c40f448b881c2116b48b5b435e01b400e3d1f021e1e0400450d2286d0ffc0fff643a213b0147c04f404f3013c41dd448b74214010a81dd60e9603c801e380f0c078c03c401e291e3e8f0b43c92202919768cbe43302331d0cbc0cbf0330819901abc0684034001ad01a961c8118f303c591e2ea74153952382d1ae60d7a0707038e81c540bff45ff22f7840d407844268821fc140e04c84e6c2fe7874b028690ffc489b426881348145c07844783a3bac0f20078e03c301e300f10078a478fa1e4951ecc870035e03c590e1039364715235e81c1627411e2f0c6743ff03ffd1dd6079003c701e180f18078803c523c7d1e14879263688bf608da00f16478ba9d054e548e0b46b9835e81c1c0e3a071502ffd17fca06a03c23175010fe4809421c83c1d17b60bda0320217d08b8c3bae438c3cdd8b6c3ffe0f1121aa1ffe852805838d73dc8542cec118c2bca143487fe074b01e401dd4078e03c301e300f148f1f642d2134009a2472703c2321343c951b4c8fde47271e2421e490d780d7706cd037281b9e0708242581e11661c3c5e11be3c5e08028a1a4633221fc904a884e17b7a10a0663c8448047ba11f1197c866050192233c197e06610505833d80d080680035a118cd09348f17425702cfc0b40047009be22d690c6c840e4703a190408c20d734d870b5e4633a3ffd8da245d4236803c591e2ea74153952382d1ae60d7a06cf038e81c5445b305ffa2ff91e149b602404a10e41e0e8bdb05ed019010be82dce16bcafe70226219b119b4866e432f032fc198c0ceb067f8341c1acc0cf3067d834180d6c0d1b0ff411fc41e0e896b05ed0e6405b9c286913e6fc6614348a1b47ffa269c3bac9f02443f810e4663c2fe7022631b448ba843df4336233690cdcc6d0032f032fc198c0f16478ba33ac1a0e0d660679833ec1a0c06b6068d89d053fd040604703a1c111c1489f306b9835d80d780f0a46b9036780dc80dce06cd45b393c0224ed3c542edc1e1e476a077583c781d2c47b442ee01e380f0d1eb60ffc0788077503c7d0f24c7234268472782002100511f488fb450d21ff81ffe8790077501e300f10078a478fb1c255e7e84d0026881348145c0a2f050f828981a8c8d4743522352d789087844783a1978197e0661033201af04118066c06b5833d80d3206ac067701ad0198e0d7706cd037281b9e070817b78e4d91c4c8e2a46b9835e81b5606ee23960cff910de0438040521211083405340495010395f141232080088fa450d2286d0ffc0fff451f013d009e20e96077581e401dd4078e078f01e180f18078803c523c7d0f248f0b6391abcfd09a204d205170287c1a8c8d4743522352d0f088f07432f032fc0cc2066410460a3d90cd80cf606770331c0d782f6f03840e4d91c4c8e2a46b9835e81b560e0b05ad22cfc8e5833fe4437810e01014af3609092a241e2f0794479d210e410febcd6789086bc0384038da37d41ff80f104708238e8f1f843f810e598f43a581e3c0a1b47ffb1c19134e470903c701e400f0c078c03c5277593e04887f021c8cc7a1efc3ffd1ed445b61e4f0c478dff0a1b427a470087758f1210d780708071b11be81d2c078e03c801e180f1846de0f250b5e4319218c58dcc46ef05ad22d6d75308e3a46b98389905ac319d1c0e8e0b46b9835e81c740e2a03202323c5ffc319d0ca80ca705ad240205ff42ab80f111b6634143dca8da6776611f68c6746cf038e8825c1e4636a41f85168c198f62c10b5aa363184886a5abf697ec51abe364516e47ffc16b91ffe8a8a5b15a2a2d14d44b867376315e0d22b525507905690775828698d7c84d1078f03c681e1d175e1ffec6b3456746baa35b8a1b878d03c381e3cf23a3ecc93ce4705228f8a13518ad14f646a50787c629847d23ffd0d228d26432f0198419d60cdb0ff4058589c2410011434884e0214010a80f200eea03c703c3c1e340f0e078f01e181d2c078c04052a6e120ce1549065da32f90cc08cc7427601458143c0512032f032fc0cc206640336033e80d040d2e067f01a100d440d6f0340034ac0d680d4b054b918c1130c466f047da1e493d1ec0f41e8207bd1092411f2143485ae463323ff81ffe89df0277119888c66464c57f3a7b648c887c0a0b5c8c6647ff03ffd12cc85d105af82e7c12ac465004b5813211116043e02d091665194c052850df0fff421c825d90988bf9e0b5c8c6647ff03ffd8c662fe74f6c918ed77648b5f04ab025d912f4898b05eb018d9185eda1216bc8f0744b591734131c8b7345ef02f682ff43ffd0872088b25771dd60eeda12d80bd027993e4f1a0a03e645baa30fa13b01e3c45ba453d83a581dd4078c03c701e1a2aac3c788b748a7b0775028691e1c079003c703c680f0c0e9603c61155520ce154917ec028ac0a2c0a1e02891175d130c45d41ccea19b119b48cdb432f032fc0cc20cbb0675819e819fe0d07034a01a841aae0d66067d834181a4c0d3e22ec917b80f24c0f4117aaffa8f81416b916bc8fff4eec916e01e0e9f0204b59173416e685ba05ed02da90bfc8bde02642263910f405d222eaa14a82a243ffd08707a2a0f08a9a61e2f45b508010d2e4697a1978197e0ceb066d07fa1ccec2d791ffe8a9a05f5017f917fc942c05ed82ea83146985c45a502d2c1ae61c7f06cb815300ac8b4d12d711a0a7b8d0b073ebb454b4583c5b4821cc3df9b41880a874b45a58200a23ed143688ca047b211f108e00471046f8103909ac048c420a027f84df41e300ffc0f1f450d315b509d809df0277115e40f148f0e03b32286d128e458122c603c681e3c0f17478b23c291e169c084465011c62bd42d7918ce8604060501f850f508b46023882d690b00a7e81c0f0e72439d21cc11cbe8b4602388232a2b7c612c47b4100511f68a1b44530229c1d5c8e8f43ad22d18128e08f64c258b5a874b81e181dd7156608028a1b45af3155d1e1c0a4b0293039a81efe0f8603e303b591ef499ea04a387750543e3cee0f14878803c883c7a2a9c3c681e1ca6e21e1c0e5a078d0286d33d419ff0f242251c3b35151c0f180786074b45238200223e9143485ae47ffa10c810cc086704830241c0898866c466d2336d0cbc0cbf0330835181acc0d060697835681a4c06b00eec909ad390229c6218502a290a50352c42e80315d0c5089df1837451814350a1a4583113e1159644fd6280914108a0e450a22870bf745fb045120227312190a250482143484a00513828ae2304100111f484320433c4f583ff03d9d0ad21eb20ffc0fce42b48f9f83ff03afd0ad21d5a1434c42c539110f8822741ff83494c42c475fa15a875543a588858072c89cb0fff4567011310cd88cda466da1978197e066106a3034bc1a4c426b429401ce10b1239ce14348fff622a911a40f0c44d84289013c087e88ace17ee811395fb10482890c448c61fa23ffd893e290b62552197819d60694069b035181acc0a97056b881cc11f485ae47ffa12113fbc0896500ca24ac0930092f022c8295c8862847842cd0339919d48cbf03320332c1a5e0d3a035001ac8872e0ae64e44a2da90c480b9779d50400447d219b00ce408964479211e108b208af041d024ac8084100111f48a1a428a07205772e8d66435a235a90cbc06610332019c80cc006780479211e11074092b6b19044e466da198419ce43f461ff4412850d23ffd159c044e57ee8bf600cd88cda466db04810cbc0cbf03308145013ee09f3027e033fc0d280d660683034bc1ab406b00edc012d8152e31e62185271b850d23ffd094004a10513828ac87e88ace03c30bf7488b82fd8209033fe8200276e03fd0afdd1b34a33ad10764e1a11f48a1a463323ffd164e0b2b047f81204886407ca456711114089c84a103b7216303ee416b91ffe866c466d2336d0cbc0cbf0330835181a5e0d260eec900dd154e8a8a42f5014a816d48a6a200d0b160fb90fff452b8116411e498730ae50a1a47ffa159888488a2b0278011394e450fd287f2044e43362336919b6a722032f032fc0cc20cbb034c034bc19ce43fb03c3110380f9443f4447921f250b1243fc0f9108fa463323ffd0b204405459382cac0edcc314154f43fe87e90a1a44fb8e7c053841c6e1d413a8384792a421115e7f7a1cd68b161ce70a1a449f81280094243f11dbda2c580b203b6e080088fa5391011310864087b21f481e1a1f1c23e918cc8b2705958d8d07dde9c625fbb023a09420e8e42c60759847d2286918cc8fff5b231064113d605120513814500a1c09f704f9813f05fc0c37b456581598159c201c03ff10ef08786078103da01f100fdc43ba1fcd0f1e1e8483c381dd643bd61dc0fd7a1dc3d1c83ff0f4bc3f941ff81e3e8401450da3ffd153442be42f110e691cf4075c03e827d991e96c38b4703a1c111c1489e706b9835d80d780d72070701bc00de80e360c29a18c91054061203088532872d03a5c7cf0f23a1ffc0fff42f50253c155692f508250cda466da32fc0cc20cdf0673b9dd850da2d790fa09f6647a5a381d1c1489e706b981af01c1c06f4071b015210c64853834c7044e43362336919b6866e432f032fc0cc20cc6065d833380ce00ceb033d033fc1a0e0d0a03448347c0d280698069b035181acc0d6e06658337c19e60d06068f034bc1a7406a006a70356819ce0d26069f01aa41a3642bd216ca8070080088fa450da16b918cc87fe07ffb0bb809a8430d459302c9c0b280b2b073b01cf01d6e0efa03d803df81f940fce43f4012040f948fd647a5300dd154e856a02f10279c0bd005ea1f3c02da97cec0b9603b730c51864808ee456f8104052d416b9863c8a6b02e9017401394236e08008fff455d22aed17bc083a05fd2202942200a571f5d04004479211e10820080a441d020f9fd0c31990c6c872c861105ae54bf0fff8200223e90b5c8ffe07ffa12110b40087e024d2e73917be05f205b5212d80bd4294304bba20290b8005c102340155911760ad702c402b982ce4100111f487fe044f0227c08a00e4f03a401d401d4c0eb6075d83afd0ec40eaa43b2223b80ad405e207472f9e1f3b50b5d4038bf820ffc2fe04d2510b300fe80f8e07eb83dbc1e0c0fe643f83d0683c530b1c858a8e7a0cf10f968733067887abc396833c4367b43e601de81ee407ce1ee1bdc6850da1ff81ffc41f6215122c980e780eb7077d01ec01efc0fc647e503f390fd00fd647cfa3d29806ec18602b48279c0bd019ff0cf5103d07cf103ce080088fa463321ff81ffc0fff431b2326884fc889e044f8114009040e4f03a401d401d4c0eb6075d23aec1d7e876203b221d5911dc05690747309380b220eaf4cff867a80a5040f40b6fa1664d794100111f485ae47ffb093484d20484454b909ad0a540529100c8202916d48a6a054522e5c173605cc842105ae61290fff8200223e90b5c87fe07ff03ffd08600867072701ca80e620e67073b839ed1cfc0741474383a2d1cdc8569212701ce10a5005544543a2a2d0bd4804a0b1d08ca0b5c87fe07ff03ffd160c42274295014a40a500541029f02da984608430072701ca80e620e67073b839ed1cfc0741474383a2d1cdc873842b4867fc355307e2080088fa4242280641014c2290d361fc982d722e7dcee4100111f485ae47ff03ffd841c04844b6fa2a5c0b388ade02aa217a809740b6a42090da1c4032080a453501511172e0b9b0653224b82104100111f487fe07ff03ffd08600867072701ca80e620e67073b839ed1cfc0741474383a2d1cdc8aa742b4867fc0b3219ea207a1af28200223e90b5c8c6647ffa3a5883d4843204338241c0c6cc0e5713b08fa42d7231990ffc0fff60eca2c9c0b280b2b201bb02cc838885ea1b1ea29f817768b97157508fa463323ff80908863642d0021f80934c1b31b1eb072c8388859c536b41bf82d721ff81ffe8529053f02eed172ea7220b5c8fff4543a155914ce68fe08008fff429402a1d107c080a446d2c399096cba371e752271c264c10010b5c8ffe07ffb066c161e852820d101511107c0a67040522da90bd4094f02ab215b82e1416b914fe29c85d1b82f7c096c39c816d5040047ff03ffd4dac0468023b016701014852a0209212e82ab43ffd7d048a7b0567103d5160c415a60ad906148306c1031fad0ffe1c6f0e7b87ff03ffd82c40fdb47b70bf6082ca044e43362336919b6866e432f032fc0cc20cc6065d833ac1a0e0d660679833ec1a0c0d2f035b034981a36406014782299e09fc2869094236360ee92fe0458b816440f0c415c137d8edb9c610a1aa087076487ff104f81fb6876407eb03a2c1edc2fd820a781139829d04826c6d048a0b5c8fff4227219b119b48cdb432f032fc0cc206940683034bc1a4c3bb245cd0804c543c3ff88206410e209cae37473dcbf810b5c8fff42c881e185fb041220227219b119b48cdb609021978197e0661034a034181a5e0d261dd922e68150e85283fd90a1a42508766820023ffd0cd88cda466da1978197e0661065d81a501a0c0d2f06930eec915168a8a4295029a84054100111f48a1a47ff0227c08a00eba42c883a390942194d11df08fa450d231991ffc0fff459382cac1f8c858e02c883eb90edc8528025093c4874b40e98f460b5e8633a6bc938cc8bfa432401844ce3c3ff81ffe8692034f1fc783c883c781dd6072c81c70bdf0533855e83c403c6808008c6647ffb0199176e409203c3011390cd88cda466da19b90cbc0cbf03308331819760ceb067f8341c0d28069806a30359819e60cfb0683034bc0d6c0d26068d902a16c7ac0b32030012d851e0a9c6025e2299c0c6c854445ef814a80a9c1f7a0abd0400447d231991ffe8b27059582a9d0a54053e0405221edfd0c2d790ffc0ffe204f21cf01d6e07b007e323f3980f43f5a0ffc2fe05dd922e580f248f1f45af217801cb40f0e03c523a5d3fbc2869127c0a2b20468792843fb0b6a04221e180f181fe8585b233ad10fe065e033633fe85af21ff81ffc40772036a1cf01d6e07b007e323f391f3e85e005df27f783ff03ff80e64075103d8a3d9d0f5885e005df015a4832c1ff81e3e8ffe072d03c381e368e9753710e5a074bc05e850d2286d127c04a17a9d0a1a443fc05da02d87929ff9a2879f8cc61217df207860227219b119b48cdb433721978197e06610663032ec19ac0ceb033d033fc1a0e0d0a034481a500d3006a106a30355c1acc0ccb0679833ec1a0c0d2f035b0339c1a4c0d3e068dc032847d231991ffe8b2705958aaa8200223e9143485ae46332fed909d80516050f0ffa97fe61dd6145c812d816d4a9c604bb212f114ce094b200ca2c9c16563fa149e41f7a8200223e918ccafe0431b22f7c5390048460068202910f63a7f74d9040047ff03ffd0a54081f02530a7086d0e0a87448fa6a6079d48599059f82c3d11d626aa02d62e2d11c0e86bc06b981c201c6c0e3a149fb5938200216b910fe3e8804052e9a016d485f11f9504c98200223e9143485ae463323ffd0f180a9717f02eec916be3fba5fe781211087c3f2a1f96813250c6c8b9e05cb82f584f92097a44052255913bce982080088fa463323ff81ffe847e1fe0820290a5427ce1b43818d90be005a179d50c6647ffa21e8096004c95f968690dd32c7758096c04bc42f43fa882d72fd4c3bac28b9025b02da9538c0976425e22e580bd03f9d1fd38bf811e1cfd5214348c6645338fe840c6c8bdf773508fa46332165016562aee080088fa42d7231991ffebf824533821ec10fc080a42950207c0a888b971fc622c9c16562a9e11f48a1a463323ffd0c6c8484448fa2a7c15748c9e77310400447d2286d1ffe878c17f022a5c7ecc0484500ca24bc1256052a09e42207c094c368702cc823b809a83f5444e581da51eb49a8a04a3815a445e82d6e080088fa423f011010804083a04ab271b87eb888ae11dd0a1b5faa21da50f388f5a47ada13d04220a34e4d781e2a080088fa42d7231991ffebf2403c602a5c7764bf3a421f021e874ae04844405214a82dda855453e7012380c6c841242f8025c8735c263a11f48a1a463323ffd7e543f2d031b22f5825d48b3706430121114161466143485f0028304c98200216b9096005d205cd89f24405423e918cc8fff443f8fc65164e0594059582a9d15768a7e6c770400447d228690b5c8c6647ffafc301014be8842888282c0a0c3e90090908fa450d216b918cc8fff42950e9a016d48a6702f889f25173604c94b6c014440a0c0484431b27249990c2869127c093f0250014600a200a2b03c33ef082f8896683c63ee6820023ffd1a8c8d4b432f019901a5c0cc713da8aa7863323ff81ffe9fe857ec033ad0cec8cee4677a19e10cbc0cbf0330833180cc8066c034101a441a5c068a034c81a881ade0d0b034081a581ad4044c5f60221fc30debbb2454b814a86d0e27ce031b217c1b42416b918cc8fff425b025d9538c04bc431b217a00bd40c9a05b522e583bac2fe04787010010b5c8b5e4633a3ffd4d78078a453382f7c401cb0b64253010440b9804d4065329d18167e0ab60d4502a9d0b3205ac54baa381d0d780d730384038d81c740b7352f20632831b2724817ac39b246472155912f48b7f73c505ae47ffa14d074d40b6a5d41139a8c242100111f48e961f392241c100c0807047f0120198ec286d147ef21a143684f40944a2699a01cf9b57f041ea81efc7fa20802be0d11f70a1a5ee2a35190d488d4b432f019840cc8066c067901a0819dc0cc71f19224f8094004a1028c0144034a83e441f2a0f9491ed607e83fd10778077d1fe887ffaf9150acc3dc403c40f92d7c783e5a0f1287860ff421ec01fac85e27b4f1a4a7c850f6607e51fe89f1f03d5c1f2c0f7279f307881f1daf5a87ebcf8d43fd089ea039901d446d341eb20e780eb703d83c4f87ffa1e18089c889645658159810ee3e1f1f0ea2c980e780eb7077d01ec01efc0fca03e523e7d40389d9e0f9ca05b790b0f1e100e0f4241dd63e051f0b2f7747cb43c387a0cbe121ee1bcf98200a23ed143685e21f05bd5184530229c47b4286d147e052004a38f5081d1e8f6e143688eb1efca14700a3c0a3f029001288128c393013550e4c5e83423ed14368c675ee32f7747b9089ee027c03dbd1eb485e21ef581e71134c81de080088fa47ffa10f810f40484440527f8c08ac091f42a9025e9129604a6353104004200a23ed18ce8b2e02cc039e80eb81f6643e82381d1ae60d7206f782b29158e8bef029c83cfd081c887a22d30e5a074bbc8e87abbd199ede215a83c4c286d127c052004a389aa876bc17c9ce74e949d15428697a70893e0250012840a3005100d2a0f4bc1dd60f1e03c4a1e490bc4078607ffaf5bd0acc07881eb503c381436bd9f439e03adc0edc84f413bca2698944c2d7918cc8c674ff4233ad0cec8cef433c21978197e0cc60332019b00d040d6f0340835a80898a00e443f8a8e5096c0b96025e2a7180bd006364eeb0326817be0bff471321c511c548d73035e035e81c1c0e3a071b0382c16e6864045ad21838167e0c5e46170ca69eb621d501eac6a867ad4f5861d1ef52211f68a1b4633a31fc1cf4075c024403b7909e8496611f68a1b4633af55109ec0e6603a90243c1eb48769427a050a5134c5c36080288fb450daf52d114c08a70747a13d07a0823da1436bd46427a01ca46d341db27a7a3d421b4d09de43b64100511f6840602430ea48737c286d134c0e5a1b4d04a243b643ffd0f0c3cf70227222590acc0877100e0f4b9790a1f3a1dd60b5e4633af47d0bcc0bce05e781f310fe08fa642f102fe91c4c8d7306f79fdf9e848f46c1fae0f6f7a0d0f0e1e593d1887cb3cf99e8aa3e590bc4f39e1d2e0a1b5e85214700a3c052004a381288128c26a30394a0a2872d3c8e83aa03d584db83e3a1f3c8eca76b50d9746cd21b391ae606bc035f038e81c14071c05adaea605ad41cd81d56ea8a0cd88cda433721978197e0cc6065d833fc1a0e0d0a034c035981a0cf23618cc8d6606b7281f8200a23ed14368b5e4633a2c98165c0598063f839e80eb80f7f0244031dc1f2c8fd74fb32a1e1793c0e07470521480146e09a61cdd022591ae606bc092c81f4110ee0d72036481b680dc806e806f7838381c5c06f4071b0614d158ea11d0b0602dcd0c6286324423831190c2204b40473a712850da28f8147e0f1a0200a2d79794e8a4a052581d501eaca1ca0f180e97072d03c381ffe87895e472159850b8866c466d219b90cbc0cbf0663032ec19fe0d07068501a601acc0d060687834bc1a36f14a6d341e2a1a1e0d2f068d81e2540383c850775bc52829023db8200a23ed14368b5e4633a3ffd15340b720603818100c780c7a063d83a281d8e0b6e05b7831bc18ec07f442f1031790e32871a471b238dd1ae60d76035e035e81b3c07100378038781c14071406f507f2c0bdc0b5b45ad22ffd17f489a602fc22d2c0ac0048c42a42152916764eb21e3c078803c63c4e9b4d0f9f87ffaeedd155c0566078d0f1183c9423ed1c149dd20bc43bfa07870286d0b5c8b5e4633a3ffd1cb43c044290026983bac8e97094481d9910fe3c1f05b5216e80bd43be204bd23c290b82055642cc82d6d1c0e8e0a46b981af01c1c0e3a071b02dcd0c628632461b9a5a850d216b90be23c0d07852f059143c09db1e0984c982d72e8a977c605d20785a2afd3f2c8b3f092d8e3682002286913bc3a2a5df1812c01354080a425328588200a23ed77be88a60453822a8101c040904858243943e4100114348a1b42d72319909d804f204f383c2d1e14bbe205b52ef8c096c29c604bb218d9094c0a0a04052146510f60a6b736b095f74550fff42f5025384bd428694144277903b32ef5051e0bbb044ed827781e16a77e1e150b5e46332319d172c3bbe025b01e11538c04bc5452218d90bd006bc064d02ffd0e100e36071322dcd0c648d7303071983850d226187760887f02f882878774c13261e340e97072d03c384ece1e2a0b5cba391fff05ae47ffa261810fe3a2a5d292ee9816d485ea1d22097a82d722d79172c05f102e906899157e8d73059f8383816b4a39416e70abf5cda8194828cc22590cd88cda466da19b90cbc0cbf03308331819d60cff034a035181acc0cf3067d834181a3c0d2f035b034f80d600d1b054b8ed49176e3b541dbd078994860ed783c8861210bc40bbf02f083bac1e3c3b6f07c703b284038ed8a14349c8103c403a5c1e340e5a1db1aea31160c0b1b050f0722478b43a5c16bc8b734707235cc1c0e1f661dac03dbc1f5687464ecf1c81072d0ea9575aeea32143687fe753d08fa450d231991ffebab44503028780a223ad7025b0a71809788976431b217a80aa40a0e05050121112343a59048faece81e3cec8a11f68a1b4633a1ff818f40c7b074503b1c0fe487a143e723ea9197409a61469aeb781c4c8e2a46b9835e81b3c0e0b024627f2cc4d4286d0ffc3a9e047da286d0ffc3ab71d8383e691eae0f8f43bd03e580e6c0eab03cf2269817de208c1469a12311c4c888606b981b700dc2096e133d07fe1d6f03c7d1ffc3afe5d63a255938dc08ae161d0401447da286d75e0881a024481228101c0e9b475723b291d3c89a602793a92850daeba11cae0ef2077d83bbd1dec89a64feb0a1b5d7223979134c82521436a07544d301e701e7c8f3f4ecf0b0602c802c7c16363ac703ba280d87dbc100111f48a1a463323ffd141605060242218d9166e0bd606472e6c912f48aab440fb9a5847d2286918cc8fff54e3012f112ec863642f501548141c06500242218a9123eba5973c5075407ab0a3e0d50c286d0ffc3aa443aa03d581f0c07c443e303dc919741aa142c802c7c1dacba851f1d1dd640eb0e5a078f3aa19b4d0f8f850da1ff8753a8cba1e3f07fe1d4c8f1f835e01b40fe5c3c69d4a4319d0c628632432a28bf877583a5dd46c2d7945e822f5518422dad0d4c1e441e1c078943c529d9d40b2859003b32286909e0e5a6096c7f9a0b5c8fff42f5368882d723199517228f0425b02e5c538c04bc44bb218d912ac84da047d23ffd0abc8abf454f81680123e12121ffe8a67637f04b002f884c987ffa17a8129e25ea18cc8fff42f8017c4745618da08008c6643ff07f2514d4083e029a1ce582002e9547ffc286973c2319a0978897642a938b5850d231990cd88cda433721978197e0cc606b3034181a36051944c381419cefc10010b5c8c6647ffa253c0b82080a42ab220fc190c39b50c6d0b6a49e01a41850d216b918cc8fff42f9017c40c6c8b6a45eb013f00a523a040a330b3725d508fa450d216b918cc8fff42b30a17110fe066c466d219b90cbc0cbf0663033ac1a0e0d660679833ec1a0c0d1e069781ad81a3606b81d0181211141616d842f9017c40c6c8b6a45eb013f012f4851942e0832182ab428690b5c8c6643ff03ff81ffe89f71cf821444390204c94327017c40cb28b6a46430190812f485c10aad0400450d231991ffe85194e4901418123e863645eb0e6b012f48c8e440f826d84ab41418131429c60c6d05ba16e7046011dd08fa42d723ff81ffe85d202e88151115148ca64295014a0125c046004770b0f8200216b9194c8abf42e8020f829b416b916ec0b7a12ef0b0a39130c2f0c530a1a430c0282813948629428ca26bc26a421fdcac4e46431643ffd0acca172736418da17b404ac09850c6643270327855fc28691ffe8b3704fd091f82e902e6c2a243ffd08700b3702ab2247d191c852c02d722dfcd214319d0bec19c7432022f6872d438ea1ffe938839c70fff4336233690cbc0cbf034a034bc152e05544437810e0f31c286918cc8c6745ef017d00990864042833397847da319d127606560a1905681f2f087f1cb5a85c847d23ffd10fe285c4336233690cdc865e065f8331819d60cff0683835981a5e0d1b035c0121112d63947421c07205cb444af833644bd05ffc720428cc286918cc87fe07ff03ffd140e39474264213190c9c06594321032180be2095e14518556847d228690b5c8c6647ffa1319131e850e0505814180be20484431b22da9392405e906070c8e850d231991ffe8a07026421465098c85f202f8825780c6c99491451819181916155a51ec99c005af22ff917fe8bda05f58b7393518f6f850da3ff81f8e8fd744a389aa876f42c2dc7d435cc1c0e16b2080088fa42d723ffd0a540529040522da910f604b1044ba1081087008d6090905ae4633218600c32063646070b6a87ffa2a1d1514b62b42948177010f60897454f322e850d29c88150e86914693a1978198c0ceb06a3035980d621fe8137f2776439020a2a63cd0a1a427809c886b9635fb6c7b0eda42c48edb8200228691ffe866c5c54a197810fc0504065d819e80cfc068906ad820290a54df8a1ffe886e0437810e1c4dc12382ce4d975b15c3a2d162e39ce1a2c8cc60cd30b3f093505ae4667035183f86108208008cbb06a3020293bb29f2608008a1a42d723ffd0cd80d5e142e28139145e086f0314a20290c144e7625e82fee09423b6e1436b68b435e01c885148b78642d202d3c2118850105ed830783264207c48fc100114348fff4269025d90978881f02f40247d0b320a9f52eb0400447d219b119b6865e0330832ec19d60ce704052a02c242419c823c42da90a52678208008a1a4405280c919768cbe433021989198e892a049f81978197e06610663019900cd80672067d034380d22069c06b5833d819fc068a034c81ab80d680d3706a58dae109a004d105178287c144c0a2a044701e441e3c386d5fc10c67438f0392c6f0419021dd6201003c40286d16bcb84903c923c6870b28a3f072d03a5c0f088f0e03c529fd50ad205e005df04eac5b9ce1381e1c0e9705af239680f1485690aa484eac3ec422e516e70a1b44a389aa86fde85690ed90aae1c208792850da14001676049442d6259c86d3c23ed1436b7e41c11228fc147404f404f3813c80ecc8f0a4785a39681d2e0784478d03c3808d22092024d223b909188b3f04558116816b48f16438222cec1aec0da7092908fb45af2dfbc1e34381042f002ef81cb40e9703c223c1d1e1c0b7348b8882480e108b5b5386048c874b83c38080288fb45af2e00110d60e5e43972910d51ec92c8035e01c201c6c37f20c631076435e01c201c6c063143c2223ed16bca092024623c1d4e640b5b42cf0db103ed023f416e70a1b428e01478128c094713518df601dbc0729074788f88767415a81cb4df6a0b5c849a42d00dc2514ce368702a222e6c27343c681e1cdf561436894713518769847da286d6f02377a5bd8228d8147404f404f3813c80ecc8f0a4785a3a5c0f128469024d223b9167e05a0078badc251156045a05cb03c596e2c8b5e42f002fd80c5c0b734707a4ee91aec161547250cae847da286d16bcb79942f002ef80bf80e9703c223c1d16e68e0e4384235cc0d7806de037601b402118848c428101485132c13061d2e07844783a1e2550d486bc06bb836680e100e361bb7a3c5d527eb60d471da16101aec0766436334d8850da392c53ca8a16030e1f83850da14700a3c0a3f04a30251c4d461d9a0f088a1b5ba98dd546ee084f4027901d991e16846908f136d4063323ffd1d2e0f0743c4aa1a90d780e360319218186eb8049a42d002b5c1e2e86365b06a16680a5015c6119e0f17545f2d7a46db28766445588f685db8d8f43c4c100511f68a1b45af23a5c1e0e87895b942178017ec0bbe02fe02dcd1c1c8e0f4384235cc1aec06bc036c01b780e400db6037101b400918850002612dcc0662e859e09dd21931105c04de12b70401450da28d813ce04f204cfa256d101625aa11f68a1b5b7e213d009e407664785a161008d20f17478b2126911dc8b3f02d0022ac6e128b961b8821af00da00e0a024622cec2d642d791bf40708071b0dc1c16e6861018bd04b2030d04e682d7230b818b6061c02732585409648b9b02e902bd9149e15120b5c8c6647ffadb5050d486bc071b018c90c62860606170db80093485a0078ba18d9187c28be5b06a16681e1685ba06472139916d4855105cf817482af4233c6dac0766447b222ac6db228be1e2f05ba0308812a9917c16106c1a3c5e18ce8d9746cd21b391ae606bc035f038381c740e0a038a0d1e80e38293f68e9071c527f347a53cb0c6747132389d1c548d7306bb035e81c74070003770382c6cf21902370036830fc80dacd4020bf820f220f1e072d03a5db574d9b8755c3bac0f10369717f023c386d488fd743e8215a445e87d9a0f248a1b5b4fa251c4d541d9a0f1485691b4d255242756795633d413ab0cc3275f850da13b0147e079257f023c681e1cda3e34143e5a6d1a85e2537129ba0f090b470b590b5e545f22dada0042de84bd416b90ba005cc0a8905a1194d0cbb4330219780cc2066c0677058583fd0a33a0ffc366e1f350a1b4633a3ffd15340a16032a030dc0a4285ac5a000140059f42ab83494677a18ce8c1e11fab400850d224fc3fd0a0320675a19d90cbc0cbf03360335c0880cffa08d2126a080088fa450d23ffd0d228d264693aa0f10cbc06610663028a819760cdb033a011e16b4e880a4495821bd9ff423ed1436b64218cf07fe07ff069606c741fb216b68b5a53c021428142c412e15168a8a4533a89c850da3ff819740cb71fb70ffe14180fdb87ffa1a450d24865e065f840191a5e086f02950aa78200228691ffeb61d42ee077651a96afd8433201348198e29230405214a8543c10010b5c8fff4545a2a290a5428ed44052174019768660432f019841abc06b40e408c57878b21e490c628c3b68010a1a4673a33a90cc20664066d81ac850b88a2f0c5504784210219c90cbc333a09a8272a08008fff4348a34991a4e865e03308331819760ceb066d819d008f0b5eb040529bf1ad3c23e96b6e3ffe11f48a1a47ffa1e400f1c35b403c929c8850b884d21ae58d7350d228d27432f0331819760ceb033a011e16b9e35b70200220296b4e887e4f930a67029a28ed938c2a25c5454100111f48fff42ee0776552480d4643522352d0cbc06610332019c80d220cee0663811e1150e852a0405221ec08d0138367fd0632545f218180c22061007852975078b4286909e009de03c923c290c2418ca080088fa4348a349d0cbc0cc6065d833ac0ce8080a424221158479416b91ffeafd8142e22da919b49fde45bb25d8850d213c013bc09db03f121e913f2c3d3e09088456101504a80825040047ffa2a2d4e969ed61ffe887b029a0cbcd9ff42d790ad40bfe45ffa2a5917d6532e080288fb450da23ac680634d81a78a1468141e050a1a3b21231123435694427023dd08f8847066370f0f03c4a3ffd159c0e9603c603ba808008a1a42d722d791ffeb52357ef81e400f248f0b439601e380f0c078a4319218c5517c8c3b1a00018440b9005ba05c583c591e148bfb429402768132e04c00783a134808722fd80fc802da917360a671a9c82029094cd4ca08008402043d87f0967fc9fe849c5866c820022029543488ba0ff4271a02094100111f485ae4218810c81d0c1a5967fd065e06759fe883c80d469188e351d03c521e19987423e9120c331c1cdd0400447d216b96a16843102190219c0e7c0480073723a2d67fca8be4336216e998ac286916bc8fff43c921e380f0c078a43192a2f90c22061002e402e2c1e148f1645fda14a0132e04c00783a1348087209f3185b0a0f0613ea3c2080288fb450da148569b48beb1a700d141091884910280023d908f8896e0211011c412d4266a52f63c5e0802888a047bad26c108c10ba17f6935a133d0401447da222869a204444207224d9a4dc10050842042411ef08fb444502428126c093a02208d20c69828d7303608365c11eeb49b085d0401450da2d791ffe8a9a06b9037cc1c1c0724020722b68195cb49b4366236691aec06bc037e01c001c3c0ddb070501c500a4285ac45fda2cf908c834a245c5817182bd42d791ffe8a9a05b9a17b90bb2097e25ff2f9508030b5e47ffa2a681716061005fda389d1c548d7606bd01c001c160b3e0b590fff454d0365c1bfe0e07038c823d90b58863245778b3e8200a1b850dc48d7306bb0365c0d7408f752f088f686dd037181bb60714686b0e3a4898347283202d198319423ed1c768e3f46bb01af80d94070203690d169169c048c424905ac85af2319d0c1c06480647816b117f68b4e45f581c0916e68d761c1f0401447b211f1084423aa0e02870246b9835d81c0e1c570b5908fb45a70d0d8246423ed14368b5e4633a18c90c62b4141a0f82dcd0c1c0b8b0320297c01c748e3b4246235cc1aec06ec070381c080a428b4e049385ac850da2fb8142c340545fda4d68290c23ed14368c674290a14000a0204fe024621901135605a605f707ec8093c899f4237096a847da286d1214050a1a09a237808dc34140623225a817dc267e493c2d7a08028b5e447ba23d9104e040e44230267d17d60b735a0001844467418c90c92148663c6286e092423da0ad413b1435e28a485af21c210854286908988a2e112f084e0215010a01dd633c945db83a580f0c2fe059f6216300b220e7303f129c017b7c1ff81e3eb3d3435e035dc1b340e36047ba11f1080288fb45af21e201e2e872c17e28237c08e007924207218c9517c846105c5897c0246428690e58331d598f224fc09a40a2f050f828981454ce4e1434b3241991228b8145e0a1f0513028a8673ab3b0458f016440b1807ae073981d640fac87e257b7a32ed0cc08cc7432f019840cc8ce821ffc0e7b075d01ec420928fbb5416832ed0cc08cc742c503f6d0cbc0661033201f611abc06b406a5b1e687ff03c6d1d2c078619aea1e219cb4190431b4ce010d78072c047d231995ede8cbe4330232fc0cc20699067701ad00908892a078ba3c1d5982908c453381904663418da080288fb45af235dc1b340708047ba11f11e2e872c0783a237c08e02f6f5660a1039197686604663a2e5808c20464032f019840cc80b73424623c591abc06b406a582f6863cc079242f025f08200a23e918cc87fe07ffa1d040f88079a47dfa420919768cbe4330219890cbc0cbf0330833180d380cf6067701ad01a6e0484456b824a8665e86bc06bb8366811ee847c4467811c01156049a420721680118e0464031b21e990fb2859a029401830573c23ed1ffe8a9a044501b401be40e0a08462123115ac5ae60a041486143484d203c3332085eb0556874b01cb05fcebdbe0e5840560e58cc3608c2103a19340bdf0d2029e5850da376d3e0419780d3006a106a30a6885b541a600d42a66e1e1e0fff58e1221b810de0438021c8c71066040ffe03c4abda078dc28691ffeb2f1449f87fa1089020324675a19d90a68065e065f81a440d3206a202a222a794cdc1e38143485ae47ffacb09109c2f6f4214032ed0cc086624663a1e400cbc066106630199019bc0691034e035780d680d3706a58720415ae32cd429402c1c63cc8a8644ef8299c11760b6a43048ae68783a100550d48f16435e035dc1b3408f7423e211c0ac5427eccaac100108028a1a42d722d7918cc8fff58ee228bc143e0a26051501e406444865e066f033e81a1c069106af035ac649e080a5019232f90cc086624663a24a8197e066106630199019ec0cfe034501a640d68068606a58c7984e30845e1928aa1a91e2c86bc06bb836681bf40708038601c5864cc0b6a4259016e80a520b7342a222fac14cc326e02072119011ec847c4467811c41054049a4785a168009c884e6431b213511894064102f4826b8191c8c2b02cc8af6847da11c012ce08f645db22318187e2e60091905ae463323ffd172c0b5f0533812a80a888a4f054f0c8f91576855e4238016800b9c08f6431b218a5119406081e150ffe15100798847d23ffd0834053402a22293c0a520528054f012a808bc322e45cb0c9005e54121212540f074200a2d794fe48f16435e035dc0e100e17020722dcd17b404ac02e5218180c2809bb1e1505ae43ff02da91a8e8cbf034c81a880d580abb42af2a66d0b402f9e08008401447d216b918cc87fe07ffa32ec199c0ceb033d01a601a8c0d5706b3020290908841a029a024a81e0ea7f2435e035dc1b34070802072c7c416d4852902a221a491a4e8cbf066301ad80d6231e6078b2119011ec88cf024d2168017ce063642af217a4181cbdd216bc8fff45cb0c78516e68a9e02a22349d198c06b118f2a2c1ce44c3c5914bec06a17dc0a16133d08fa42d722aed0abc892e4f890400447d216b90ffc0fff4fc10226d50781f900242219b11014865e029a033380d300d5702a222a781576855e4497016803f4e108210f6087e40652fe057b40c2798dec15110a9c157a0f200a1a47ff03ffd0f1c310e03c4ac68109401fe84675a33b90cbc0661033601a441a5c0d3f033001a905ede2718422622c1c401c852a02a2215644f9c9c7208008a1a4783ac54910f6087e18bb02029202a8cbb465f219810cc4865e065f81984198c066c0679034b80d3806710345033b80d0c044e446b8aae5109c06bc06bb8366811eeaa8f4238814480a1c04fa0785aa9f109a8061913970a1a42d7231991ffe881e0215014a85fb0285c541e09c610a88866c466d2336d14cc0a6702ac81570156e065e065f8198416d48d6606b70332c1a5e06b60358016e83902312553e7028780c4ca07e08008a1a450da16b91ffeafe7044d2bdbc0cd88cda466da9c895fb0283c032f032fc0cc20b07066703598199606b6035803c59390231230405220780a5427c945330299c16d485ba1892a277c09dc3118478523c2d08e008ca0507823d93094a1565fde86bc5d1105ae420d014d058cc054445b52293c172c3118180d21af17f7c2869143689df027703c291e1684fe0507811c43f781486080085ae463323ffd09700789585b0c38c5fce089a57b7819b119b48cdb57ec0a0f00cbc0cbf0330833ac19fe069806b3033cc1a0c0d3e025b0a7180c6cb0e60405214d058cc054445b522f7c157e855e42d001538d0dc16b952862a1b16d50400450d231991ffe887b043f0c3185fb0285c541e0a8690cd88cda466da686d0a24065e065f8198417ac28f0465d833ac0d300d660679834f80c6caa1b10150a1a4427010a85ede9015465da198113ee065e0330833c819dc2ab9435e035dc1b34aa3e08008a1a42500289c3fd08ceb4677233bd0cbc06610663019b00d040691033001a045ede04b602262803912ecaa3942088299c2a24286909a40a2e05178287c144c0a2a03c4a1e400f1c0401447d216b918cc87fe07ffac0d910ee087b0447821f85440ad9f435e035dc1b3407081832a20780a542f26420722d7c14ce047002a2223d90d228692445581978197e0ceb06b3035b819e60d2f06ab01211123e8b37031b22f5c185e0bdf02aa22ad86534100114368b5e4633ab3051014901545cb032ed0cc0891a05b9a19780cc20bda0679033b860848d9e46cfa1b4941188d7306bb01af81b0e06de0376038980dc40e3f17c822fed17dc099750af08fb5512212311b5688df02d2035cc11ec8e070455816b10b32247e0800afee1660a2e5814ce3007044ba19b119b48cdb539121978197e06610583832ec199c0d66035b034980d60080a42a221068149e301a435e0bfbc783c10050b5c8b5e46bb836680e100e17020722dcd1e0e8f16425602f6808c805ca447b21818119e20140c53040144270bdbd19768660432f019841abc0d6b035a03c1d5fde86bc06bb8366811ee847c4238811c01e16840e430c8119055f6315e5d32286e08008402040f010a80f12af264533a7c9865da19810cbc06610336033b83fd0226a1ffc3c6e1ffc2fd41e371dd946a5a7d710cc80cc75edf0fff4fae221bc08707de61ffea7f517b403c3c1d2c072c077501e300f0c078a42b30bdb10d780d7706cd01001080288fa450d23ffd0f1285dc03c701e403bb28d4646a3a1a911a96865e065f819840cc8066c0348835ac19ec06990356033b80d680cc70ff4072045ede285c42690287c144c0a2a17b9a21bc0870088e0405212110834053402072be4d0b40049a4467823dd104e23da18cc87fe179f0fff850daa3350a340a161288a2fcd7304100514368c6643ff03ffd0a0004610290a23d908f888cf08c801050093489be02d003c290c6c8be70304015790aa20550191d08975660a21ec103cbc9a080084280215080a83c701e180f1487905ecf2c43537f08fa47ffabcfd5eb486a44437010e008720661067701211125427f21e0f0a1a579fa35190d48865e0330819b019dc06b4155c87fa039022f44444d2225d09700a1f0513028a80f1285dc02152c61850d2aae43fd0089a42690f078eec878985f3818d90abc855102a802a78191c8c4e150f08d609350400450d216b9148c0a47029201e5109a42a2e449f87fa10cec8cbf034c81a894cdc23e90b5c8c6747ff03ffd1e3c079103c403c1d1dd62d9317148b10c0f12842a02950b9650b742ead03c92a2f90d7806d006d7038280e28071e176b22dd816f42ee7044ba19b119b4865e065f819c019d6067a033f034280d120d4606ad8332c1a5e06a00259010490aac85990247016b109088b3f05a3812690c8088da43208a0610b3888ba09a908fb443b8aae552f60ceb4246242310cbc091a0320833280cd806910697034fc4f4c28d1150f08fb5769a21dd6e2c23e918cc8ffe044ba9f250cd88cda466da1978197e06610338033ac0cf4067e0344835181ab60d6606b7034bc1a4c0d3e025909e7815168b0f5400012111254280a4846224b811b48641140c218d9138c329a14368bba173103c595cec089753e4a19b119b48cdb453301978197e066106b30332c0d6c06b0174421af00da00ddb070501c500e3c0722158ea14280b48052142d62a79509fc059905f703c2928f82fee080285ae45af235dc1b34070803860103916e6847005f58259c176c88f64617022ac0c5285c008250401447da286d16bc887716cfa1af01aee0d9a03840b3a5081c8b7342850285808e00beb1730023d9118c1232160e293815170c6746cf21b491ae606be0713038fd66ac100511f48a1b42d721ff816d48d4646a3a1a910cbc0cbf0330819b019e406910354019c419fc068a06770225d409c2064144b2b47d096428f9046b812111e2c86bc05dda2a1d1aee0d9a06e501ba81896040e5547a139808e008460785a23d9141e04e8446509ab82d723ffd176e294003c4a10a80a542e1c05b5235190cbc066c0348ad1f8200a16e85ba4089753e4a19b119b48cdb432f032fc0cc20ceb033d0359819960d2f0693034f80d600a8b56f7a311c160e0f1656fa2b7e10d780d7706cd0103908e008f6445582328082484a81e1506d006ed81c881c96ac9e16bc8b7345e3238391ae6386a11f488fb450da2d791ffc07924587a2ef850000b734242238390e10892a1405235cc0d78108c44678365c0db006de036802f6c0a0208f6424621188092088f611f68b5e443b8b6d80f248bbe05b9a383d0e108d76035e01b580da02ab954bd8123119d6908c448d019780c820cca033601a441a5c0d3f02a22a31c545c100516bcad9f435e035dc1b3406fa06ff01c20081c8b734238029d80ba808f642c0a22ac0ad888ca0785212a00c14281b137706d006d70376c0e442ab954bd833ad0cf0865e0332035781ad4ac7611f68a1b47ffa28d809e804f104f301e491e168f0a568d22edc5a6c85ba02960b5100f12842a166a0225d10ee2d6e435e01b401b5c2ab954bd833ad0918865e048d033280d220d2e069f8151159d42a2e080288fb45af2319d1aee06fa06ff01c20081c8b7344b3811c014ec0beb02ea0267d0b02858243712371d0ad88b4702d2035d81af40adb06cf838ec1b5e048c43202a891123406410675a1978199406910697034fc4e78a8c70a8908fb4633a15a820d491aa138502d6916b6870845a3816900d78048c438f154082d723ffd16d48d4646a521978198c066c034881a701a6e0ad7168f81e250ad411aa13a082d6d1e2c8599060b0295c11742b9e1ffe842a02950225d51f215120b5c8fff562181e250854052a166a0225d409c0877168002da951f20d4646a3a1978197e06910338833f80d1405444543a235c09640c4b09cd08fb42dd02ee859d286bc0368036b85572a97b0675a33b90918865e033082468199406910697034fc0d48271842a229f55463c100516bc8c6746bb81c200e18040e45b9a259c14ec0beb04cfa2ed90dc286e2461f835cc1aec0e26071d873685fdc16b918cc8fff43362336919b6865e065f819841a8c0d6606a701ac016d49dd90254018280b84aad40c530400450da16b918ccac61432f032ec19d60689034c0351810148b6a443d816e81e3c079103c403c1d1dd62c9b427a013c40f248f0b563301e250ad411fe48d502d69106c041c041b82cfc09cc9396464f8abf964b8b26158cca9fe59201e4a1ffe8bb714a001e25085005340294a7c6847d2286d0b5c8ffe07ffaa2f90d780ddb03910a2910ad407894214014d00a520897466d2336d197e06610687834bc1a4c0d3e02a222a1d16f40b7605bb82c3d0aac8ade059b01664137604844785224a809fc27c3084622f6c32643ffd085005340294877653e3419a80cd80cf2068701a441a5c069c069d835781ad60788050daad65146c04f40278827981e3c07910783a3bac0f248f0b47852afd8581e0897561e210a00f12856a147b246a80d780b5a45ada5328a6b410010b5c8b5e46332319d0ffc0fff44052215d197c86604663a32fc0cc20664034c81ab00d680d4b05b5277640b74060a0316218a50a800c2e030c02f9c0c6c8abf4320817a4167e0c8e42cc816b11c0e8d730707038e80e480b73432022fac657410010b5c8c6647ffa21ec10fc080a480aa32f90cc08cc7465f819840cc80671067f01a280d680d4b046b812c816d484e6430501861430c10010b5c8c6647ff03ffd176e2bd3443d821f810149015465f21981198e9c6e065f819840cc80671067f01a280d680d4b046b812c816d484e64305018600c5886364587217a4166e05290aad040042d722d7918cc87fe07ff03ffd1114089755cc21af01bfc0708070d841a80f1284280405232f90cc08cc7465f819840cc80699035101ab00d680d4b05b5216e80a52060a05e3218b10c528beb02ea02ea817560540030c02f9c0c6c8abf42f482cfc0b44855642c1224a80b32047002d62381d1ae60d8b0370811104cfc100111f68c674368038280e3c0e4b15bc01231125405a402d622d690ad40bf603c4a10a010149015465f271b8197e0f164338833f80d140b3a046b812c809cc864046170cae8633aadc10850078942b502d6916b68b472a81040042d721ff810148857465f2331d197e0664034c81ab01a960b6a4305018b10c5285400583818601e2c8be7059d8ab3055fc100111f685ae45af23ffd55968bb7077583c780f220f0754a001e2555f408974427010a010148cbe43302331d197e06610332033d80d680d4b05b5216e80a522b0d435e01b401bb60e0a03910392c564e0b73470721c291ae606be06cb835ec11eeaa8f046f8405555a4123214368b5e45f582ef80ba80792558ea14280b480cae53cb08fb450da31992118848c4320816780a040bdb0326218d90a4286060507818a50c303c2e08028b5e46bb836680e102a8f047ba11f116e690154467811c0177c280a020721e49150c846405838f1682002286d0b5c8b5e463323ffd111e087b040521981198e86610332033b80d680d4b155ca2da90d7805ba029481ba80e10054445b9aa3454faa0bbe02ea02eac16f6063643c9218a50c300f0b4507811c44ebc18600bd218da11f688f7423e2233c0924049a459f85ac8200223e90b5caa85044ba813810f6080a43302331d0cc2066406770352c09088b6a42dd03bad55bc1b401b5ca89211f485ae45af23ffd1e3c07910783aa2590d780d7706cd037281b9e0708145f02dcd0f248beb1547a416c0f12a718429487764160e0544478b2156451a28aa742f402df816f6048e05fda26ec1c548f0a46bd01bb93c4c10051ffe88f7423e211c01156040e448fa1190166c3c5a109c0f1e03c883c1d1dd62a7c03c4a15a851fa4ec60800840142d723ffd0850080a465f219810cc48cc7465f81984198c0664067f01a280d680686069b8352c09640ad705b5216e80a522a4f435e035dc1b3428be047ba11f10f2488cf0238811c011560f0b42072139108c804d4478b21828160e2b9a18cc8fff4368038280e282a4242d20a7950b588c9a02cc818d90bd2155a11f68b5e4246242314fe48bdb024802fed503c11f20b5c8ceb4677233bd0cbc0661066301a080d48068114a20b6a844d219b119b4865e065f81a600d420d6606978a5d94cdc23e911f68877043f2a0983c42a1a85a302fbc0ad2142c50430bdf53a705ae54cb216c40b640b6615030f07847d223ed19768660432f019840cd80cee044ba813810ee048454bd824682464100114348c6643ff03ffd09a404390227219b119b48cdb432f032fc0cc20cbb0675833fc0d3006a106a30359819e60d060693034f8536607860405212d8538c063654ed0a6f078fc23ed14368c674368038280e3c05ac432021678231c850a091907fe05ef8a74c1e3e8eeb14df8789859d05ac847d23ff81ffe852a053381511150e9dd90587aa7080908887e02d00abf850d23ffd09f80bd609790a1a47ffa27dd02fc15a82354273d24b30eeb14dc89fd43c54a5000f12878a42b4867a827567d46080088fa43ff010c810ce072a03a0a12005342a9400735aa6881cdc856905a3067a8275671de14cea66e4fea0e6e54cda299c1cd6856a232d0c6647ff02aed0abc86510b450400447d228690b5c8fff54be210100862043204330219c0e7c0e86072da225d09a4066c466d21978197e0d460683034bc16d485ea09dd897783c32977850da142811be05a4093d0f0f52df087e20fd0e0a038a016b117f68b3f05ef0aba8200228690b5c8c6647ffaa561178e0bca05e581e6509a404390227219b119b4865e065f832ec1a0c0d2f0405225dd082215521e0e8400450d216b91ffe84d2021c89d78089c866c466d21978197e0cbb067f83418101484b614a181e405b5412d81ffe85ea04a7897782b5279785af2319d0c628632461d818704bc82dce080086914349234990cbc0cbf0330832ec19d60cf3066da8fc8633a18c50afc061c0aa005ac837e235d83664237c0b482bfe0a68040043ff03ffd51da8bba053f077651a8c86a446a5a19780cc206640336034b80d540d2b06638202910de0897547c87f9547dc16303e4ca4200f9285890f910b1b058b07d6847d232ed0cc0865e0330819c819dc08f244570484835e28f69032080a93e702f5c2aa41565433c3dc9162c3dea18ce8714038f02ff917fe8bee39b50a1a42d72a2c47ffc1001143485ae47ffa9ef816d485290545a1a450d248d264693aa0f10cbc0cbf033083318145e0cbb06978336c0d62062c440522dec10dea34617de056917fd28c91fff04c044cb8bfb9019044e850da319d133ca7ca0a43089753e9855482d723ffd112ea04e02ac81551154e8b7e4fbd06480c810b5e4384038d816e68c3b0c630a1a47ffa1348087205ea0227219b15152336a09a404390fae0113916d4866c466d217a80cbc0cbf067f83418096c9e6650e0286e080085ae47ffa32ec1a8c080a42960b6a82d723ffd0a52053e029a287f829a27be847d223ed14368c674368037181bb60714038f0a1a8409c08974242221dc1234048c4285014850a02064045f702fed12fc267a4f7c2daa1ffc20101fb721c2110a28791279e38da1ffc0f7f07e3a3e591fae856a41890e6a13768f8e8705286e93e7063685ad22d6d20ec850a4f01086e1019224a93f9416b916d48d46432f034b84f9ca0a20c6c85e9059b8c8e82f482cdc2ab43ffd4dfc844e44379f82822c09b78290a1404320423ed14368c6747ffa1b401bb60e0a038a01c780a4285000280812310c80892a02d202fb8406405ac45fda11390b3205e8066d24f042ab43ffd0d228d26432f0198419d60cdb137f0113911369412021c201982c607e286b9835c820743ff81f768b1a1dbf067e0344a70e83ff03ffd0cd80d2e03550225d17ae9ed217de0569158d0ca60c6d0beb06cba4ec05b9c10490d108cc60ccd05ae46332319d4e1e89ca463583268185c0b6a4318a16e80e3299854fcf045611dd05ae463323ffd10fc049a42d002abc4f9c055445e3863687ffa2cd8116e0aa7448fa156419e68897465f8cda85b9a15a4cffc15a417de19ea17fd0a1b46df8376c0e28108c45ed8140409828bfb44cb852186b98dfb85af21c651c6c8d73035e038380e280b7345f58bfb8200223e91ffc048442ce233b915bc066102091874844ba9f390ab20a974537234a9197e1a4218cc8fff42aa23228553c14052f1c3ffd10de052a044ba42382a242e7c2104286d09fc0c1f0290a1428846410011ffe8d4646a5a19780cc80691066382a2d0a54202a0ab215520b5c87fe07ff03ffd16be0a6702a221a49197e0d2f0350035580b389c460b5c8ffe07ffa2de816ec041242ab22b782ce43ffd17bc055805fda17a02aa43ffd087212f211f68c6749d8a46a820d49264435e02d6d16b4849c036801c782732865620970401450da13f8119408f6423e2464d08440957081d118e42d31399850da9dbd3f2c850809e80e36847da4ec50bc411aa035e02d6d16b49076449d816988c74319d3f2c8e36435e038280e280b5b49ba8b5a850da67fc340619ea13afa14803f96960f331b105839c1040047ffa35191a96865e0332019b0198e4e7e0800887a044da19b119b6865e03308341c19ce04c6420f047882002339c1a4c0478441f0a8a82d722e6c0b98272a1c0ea7061c170b5a45ada1690168e58560b482d6a1ffc0fff433601a441a5c0d3f044ba2a1d0b380559154f0e0b51ca045c51af40e2a47e905ae455fa2e7c9cb4319d1c0e0e2605ad22d6d17fc8cab02d2161583362336d0cbc066106a30349938c41670553c306c316452808b8c44c06d5c16b91ffe9dd9054522a2d14ce4b86135613a217ae155a14ce2daa0c3404b213951dd9151706bc02cf108c8368282310d78070820d50d7306bd038381c740e2a083520838663a4e6ceecc23e940fe3ffe10de813a08008fff4ff7a14a04018886f021c07e404d74880a466da14d00cc20d264b6f0c6747b927e640bc4054846f3a1bd11ae606bc071d038280e28107645ad22d6d17fe85a627cd0fff456581598159c0f7242f11aa182d723ffd0b08052812e022a2d16ee306a1ffe843804570247d19e68cbf066d03398112e88ee443b8233c24f423ed14368c6746cf038e809188a170c8105690cf50bff87ffa11391136886f401d0a1b4633a1c651c6c8d73035e038e81bb646560c64864c438d235d8390c286d0a38051e051f81288128c0788047d22d7918cc8fff454d0991d164c0b2702ca02ca81656073c075b81df00f600f7b03f203f3c3f968d9e436821b451ae606bc06bd0377c1c4c06fa0384037b80a980feb533422c7c0b1c0b5602d4016a80f94856c07d721fe11fde8ace07f7214a01ff607f647fd01ff01fee0ff603fd03fcc1fe40fea4298217800b8c2ffe1ffea66207972996d15960ace4145265e45df08f6d0b5293e216bc8b7342f0262b850d216b916bc8fff4269010e4089c866c466d21978197e0d46069782aa90bd005ea05b522e5816e685e04be90b5e5264a2b2c0ad20b5602d4815a84c5c85e005df02dcd1c1e870846bb01af01bcc06fe0368039681e1c978a08028fff454d02bcd391415e24a962560531225c885af27f2d0da086bc038402dcd17b497c2080288fb45af2319d1e1c2603421a021ac122e2432130682dcd1c1c870846b981af00dbc0719038f013050c628bdb12c586408633a2f6817f684c1436f236f91ae60d76071d01c692f3c2d794bea0b734707a1c211aec06bc06f301bf80da0978a1ffe8a9a0445021d911ec2f692f9c97c0fe5c3c692f8c21d82614820518ce8d9e4369235cc0d7c0e26038c838fc17f686324318a329c0c1c190217dc19021e349782104e103a080288fb4fe5a229c11540409053b82bfc3ad432fc08700b3606978556822d023c90ce48ce6433a21978197e0cc6065d834d81a740d274b810f0e4b7d087b4b830400423c223c9150e846a4097046a0841040052de8fff878d25ac82c2014a04b6e8ad7029a07f4457343ffd0b080528150f0401457f21601109629de1ffe8a4f0294015e07d7c100511f6a5a30318a1c651ae60d9e06fd8396928b4286916bc8c6747ffa963816e6a44e070721c211ae606bc071301c640da0071e05fda18c9194e0640460f0307d2bcc96291ae60d9e4103061c0e750a1a45af2319d1ffe8e26038c818c91716061103080183817f68ca70320238fd0d7c06d212b787f2d08600e4f072b01cc80e68072e472fa9594739428691ffe889e072701d240ea20ea7074d21d390eb084d2021c8277813e6058446b30b5e4633a3d5c1f2c24fa46cf21b410da48d73035e01af81c4c07190384038fc0c64863145b9a2e2c0c1c243317f70b5e45b58944c1e1c2545072d252f847da2d7918ce8fff454d02cbc0c7224ca0318a1c650e348e3646b9835d80d780dfb070f01c500bdc0fba45fda2eb857f42d7918cea51d42eb030dc1876075a0fe5a36790da48d73035f038980e320e3f05fda18c9191e1902080288fb4318a1c651ae60d9e06fd87f2d114e08aa49a10f1a0787250a8200a3ffd1534088a0260a1301105621da080288fb5275210d010d624fb0318a1c650e348d7306bb038e80e480dbe126784c1861d873a875581cd8fe5c2d791b3c8d9f4369235cc1aec06be071301c641c940e3f0318a933c0bac2fee16bc8c67526ca35cc1c4c07190318a1758186e0c3b05fda2f6c0c808e3f435f01b480eb47f2e080288fb46cf037ec3f9688a704550934118761d6a0b001d6a18ce8bf305ed81901186e32ba18763eea080288fb45af23ffd44788a7b056708b8c468e0f0e1227a21ac490a249c45cb02dac47d6a4af4fb32381d1c168d7306bd01b701c54206512df040145af2222847b6a3f44204838990e288d73035e0362c0db806e1071b0111012de863145f5817644cfc100516bc8fff454d02228473ca36e51ca07da117b41f660713a1c5147b68d76035e020380d880dbe071b021d8098485c80c650401447da2d7918ce8fff454d022280bc00bbe05b9a45c41c1c8e0f438427d981ae60d76035e0361c0db006de0373038980d8c0db6037101ba40da00dba038f07f2d12dc896f44530229c08a8080e0204821d80888245602ff2130917dc095b43202307c2704319d17e40bdb04cfa190112d48c3a314b0e5a48350b5e4633a3ffd15340b734707235cc0e1c071902f72323c31942d7918cea428121907da017fc8bff45b9a2f6c1c1c870846b981af00e32071e0318a329c32042d791c4c8e2746b9835d81c1c0dbe05b9a25fd171c130618cea3f447132389d0e288d7306bb01af01c740dbe071b013050c628bdb47eb0b5e51d0a2e5816d60bbe11f5a90313ecc8e0a4705a1af01af40e36071523498200a319d1ffe8a9a044508f6d101c23f447132389d0e288d7306bb01af01c7406c406df038d810ec06324318a1305191e0c370c810b5e4633a2ff917fe85f402eb02f6c0c62a1120c8123e111f388f711c9c8f6e143484d1026903a681e4ca0923f970c6747ffa2a680c7212d93ecd23d60fe5a36791ae60e26038ca0998200a23ed0b5c8fff444f0229c1154074903a883a9c0ebc0ec6074d210e4089c9f5c066d22da9197e052902f5034bc0aac859911d782ff91c4c87144715235cc0d780d7a0380838d81c16063145aba30dc18762d3a16bc85f405d7017580c628719471b235cc0d780dfb0380838280b020b4e16af0b5e51b888d801434a36e42dd08e503ecc22c60fe5a39381d3484d2471b0b5e47052382d0d780d7a071b038a9173c100511f685ae47ffa8b183f96889e0453022a80e920751075381d781d8c0eae474d2879108722110022727d700eb08cdb45b5216100a50066105339fce91b088db9469c8d62080288fb45af22dcd22e20e0e4fb3035cc458c0e260fe5a22981154879216bc85e005b9a45c40e109f66035e01b41040c80d822743ffd1534088a0fb422f681c4e8d760362036f810ec13063ed08bda02560389d2764130217fc85d60c630b5e47ffa2a6845e81f661188a2dac177c0bea1172a38991c4e871446b9835d80d780d9e036e037ac1bde0e3a036201b641b7c0e360319218c5186e0c3b02ec81760462a054c07af0100518ce8fff454d022280c809fcb46478307c101c0409043b05aa5341e895b0261096e8200a23ed10d404360ac90b5e5184a178016e68708435e01b401e1c82061e1c0b5e4633a3ffd153422f547132389d0e28a11006b9835d80d780e0e071d01c001c6c0b73431921838cdc4848c633c2d791c0e8e0a4705a35cc0d780d7a0707038d81c5422e505b9a17800c648b8b17ff0bbe05f50bfe858b816a01f740b5e516aa1780177c0b73438421af00da0075a039d03d78fe5c3d7816bca2b303ad01ce83f968d9e5163235cc1c4c071905ff217d00bac1af018bf0b5e4633a36791b3e86d05046035cc1aec06bc071301c640e22070805ff22ffd0bf08b7345c58329c62fc10051ffe8a9a0445089bc0e74229e4713235cc1b160d9e0379037ac1bde1fcb42a60102444e2853c0443a2fbc5634100511f68c6745ff22fbc0bec22820c5606adc0c808e3a471da38fd1ae60d76035f01c641b6c06e9071781b4818be8c464fe5a229c08a80409025a04e88200a3ffd1534088a0707a1c211aec06bc0363037980df006d0037b07f2d0a980409044392ec8379037bc9764100511f68b5e45b582fa817fc8e264713a1c511ae60d76035e0362c1b3c06dc0370837ac1bde0e3a039201b100db20dbe071b0895110d404361595040145af2319d1ffe8a9a044507f2d0a98080e020482b191594887602ec01768110e8cae062fa266d0c808c1f04b72323c12b6130a080288fb500e0831042e485e21101a2458080c0408111822ab90b9c2d791114222445b5886a417fc85d610c9a18c51c6e8d7a06c3085b85af2222844288719471b238dd1ae606bc06bd038380e280d8606f502dcd17fe85c632c10b5e4633a18c90c62a20d05ff287745ffc2d791c4c87145088035cc0d7806f2070701bd043d22dce080288fb45af285cd155c219444530229c11540489040701024438421e4471321c5142200d73035e01bc81c1c06f4071b02dcd0c64863145c7818380a90a18c430e0a7a85af2319d17fc8bff50ed018c90c628b8b06478329cce1c2d7918ce8fff454d01c650e348e3646b9835d80d780e0e0388038e80df80700070502dcd40d405ec05c5817180bf0857a0655a0a385af22dac43520bfe45ffa17d0175c05d60318a1c650e348e3646b9835d80d780dfb0380838381c740e1e07050160440e40b4e0d178b5785af2319d1ffe8a9a07132389d0e288d7306bb01af01c7406f0037a038d80c648631461b817600c808548460f0532878720a285af22eb80bac054a4318a37a91af438de16bc8fff454d038991c4e87144715235cc1aec06bc06bd01c041c1c0700037a038d81c160b3e0319218c516ae8b4e461d82be833902dce41fa85be1eae0eab039b20a29098085a90bc40f570755a0a2847da319d427484f803a903d5d0c740f5b47ad2857542208bea029c188a87ffa2a6817fc8bff45f50852d1ae60d87036c01b781bce070e038c818c90c20061202f726254a8ac100516bc8d7206f98383816e68a5b0308018c90e348e3746bb035e80df80dea054b270142a441005111420a24407010241d568eae43ac2675c337e8492080288fb444502458080c0408039b239c91cde99d70cdf8178810b6841e17fea11b4c562323c1c1ca1110c650bea029c056485af2319d17fc8bff42fb0671d171606404319238e91ae61c6616bc8e26438a235cc0d780e0e071b02dcd0c2018ca16bc8a9642a52296c0a7019d505b9a671c25b6383a1114831a080288fb444502b6c41e489160203010200e6c873a50648e6f8200a23ed18ce8fff454d0222841a284f803a903d5d0c740f5e47ad2178841620a6f05a3083611ae60d8b06f5837bc41a8854c0b0621090443c3ffd15340dff0703a0a386f9837ec0ad82bfe0802888a10512203808120eab475721d690bc419d70cdf829bc10b6152a16bc8f964fb3217881c0e8e0a4705a35cc0d780d7a0707038d81c5406324318a2ff917fe8b8b02eb0b7387ffa2a6817de0bfe4a01826791c4e8e2a4c45215841aec0d7a03800382c167c2d5e3f968d9e4368235cc0d780e26038c81c2038ce0c6745ff218c90c628ca735e10401503d88fb85af21b41411886bc02f002ef8bdbc36790da086d246b981af00d7c0e260384038fc17fca06a17ff0e97072d1fcb82272226d0870087e0909086a043581cd91cde8bef0a01899e83c4a67f43c542cd8e2ac2d7918ce9f6805b9a4e4817fc8bff42fa1cda85af2319d17dc0beb0c54064085f58bfe847d23ffd10de204e024222cd8116e247e0fe88b170fc307ce458f87f483c4a2c7c3c9416b918cc87fe07ffa2a9d0aa8859a05e382df85ebc3ffd0acc087e112f041010150400447d280f410148429022c823c90ce48ce6432f032fc19d60cf3402d08fa465da19810cbc06610679033b900b433693fbc8cbf06799fe38200223e91ffe886f021c101086b9235cc360c23e9143485ae43ff03ffd1116043e024222cd83fc68aaa4553a27dc13f405be17af201707cf22c583f141001313223ea163e7ece3fc612120cf4126a0ba210820a507fbe17342daa367412120f248b171e2f04004fc81f7a8200216b91ffe844e4fae019b119b48cdb432f032fc0cc20cbb034a0332c1a5e0d260545a2a1d17341fea05b522dd816f40554454ba14d010148412422c87fb01f6e85890fc5058e058b87d687f3a2c5c3f0423e93ea6286a12ac25da0b5c9c5218cd0fff421c02cd8115e247e2c183efa080088fa43362336d0cbc0661065d833ac19ce0484423c223c908d00459101508af11e506120c610d26150f0566043f889b847da7e6850dc3ff81ffe85444545214a0587c35d86cfc29ac5b5423e93f04089b4242219b111ac6532080286ec46eda35cc0d780d7206cd0103908c823da162e1f2611f68a1b4633a14000a02048c4320230e817dc0cae424e18a585cf8be783080b73847da286d09fc1f96438ca38d91ae606bc06cf0376c0a4284a23ed30ffe07b9215a83e0c319d0c628632461d0187834d6696a11f48a1a465da19810cbc06610336033b80908893f043f089b87ff069283e8c2fb86574100119d68cee432f019840cd80660044da21ec4054100111f48a1a46a321a911a96865e0330819900cd80cee0663812111014893f021e089b84a3048c85ed017805ffc23ed18ce859605970b578f1c817f917fe8bef02f007a282940a8b847d228691a8c86a4432f019840cd80cee0227224fc0940121208008a1a47ff03ffd3dac842802150202919768cbe43302331d0cbc0cbf0330819900cd80682068d034b81a7e0d5e0342033b80d000d2b035a0352c152e07900f8b077583bb684b602f407c9d087204bc42aa22aa913ee04fc39e305ae45af23ffd3c720b7345cb02fa816d48bfe429482ea8154c8f0742cc82f6c16b6913030b908fa450d216b916bc8fff4f80a10e00872088b0242225ac141604c6426422f78173e0b6a42dd02dcd3c7897fc143708fa450d2286d3db20484448d012803de41ee0451f07bd00f249dd93ddd1c664e5e9cb585af22edc3ddc1e8c0f2505ae463323ffd39021c920553a2aa90a52054205b52315d0c588c2f0643863687ffa2ff917fe85f605f5017a033be70021434893f021f089a83c8028690b5c8b5e47ffa79203caa9e8f42cc87ac109400438022725bb50cd88cda4294814a00cbc0cbf034a035181a5e0a9705b522aa9172c05e805b9a7ad817fe85e00f250a1b451f01e491e2c85e003081c668200223e90b5c8ffe07ffa7a282dda852a0294814a03d20866c466da19780cc20cbb0667033ac1a8c0d26069f0202909088b6a443d029a8096004204b6c211a0172e0b0f1515186f08990b5e43c926bc9177c05e016e70400447d22869143685ae47ffa21bc08721e63432f019b00d2216160e71a61bc09088510033b233b919de8cbf0330833180d080660035201a041014896b02642131917bc04b0041f82da90a52054445db85ff05ff4100111f48a1a465d833ac0cf40cff06838355c10148484443d024fc141673c216bc8fff4eeb0776d0bd01df70f1a210e43c720b7345f502ff9177c1e4a16bc8fff4eea077583bb685e80efb878d108721e3905b9a2fa817fc8baa0e2c18a385af22e1817b40bfe45f78f26847d228690b5c8b5e47ffa785d0cbc066c0341034b8089c893f05138121119dc8cef4330833180d480681034b012d8152e04bc02aa214a416d48b960efc0b73847d228690b5c8b5e463323ff81ffe8ceb067f81a501a8c0484425b02a5c127e044e466d232fc1a0c0d2f035002aa90aa88529029402da90b388b96032302dcd09780bda1e0f0a1a42d722d7918cc8fff4250010e0089c866c466d21978197e069406a3035981a5e0a970555215510b320b370294818d916d48c9a05cb07001170c2dce0bfc8bef0f0905ae42ee02ee85b54286d134c1e1214348a1b463323ffd3af889a70783a10e43b7084a004fb811390cd88cda433721978197e0cc6034a035981a5e0d1b054b872040a329c9202830690c555423e9143485ae47ffa76600908893f021f058591416066c466d219b90cbc0cbf06630341c0d280d4606b3034bc0d400d1b054b872040a329cf744b9817a8098c84c845cf8b6a82d7231991ffc0fff4675a33b919de865e0330833180cd806910697034fc0d480696022622a5c30de852a0b76a15511914059c42f502c1c16d485dc151708fa450d231991ffc0fff4ea3a24fc094005100242233ad0cec8cee4677a1978197e06610663019b00d220d2e069f81a100cc006a4034081a58152e1d544223061bd0a5416ed42aa232280b3885e8058382ffd176e2a2e080085ae47ffa113110de04390405225ac098c84b0041f82da917744e6a080088fa42d723ffd3a2e847e021c011390cd88cda466da19b90cbc0cbf03308331819760cce033801a501a8c0d4f06b3034bc1a4c0d1b054b8720439240aaa4b76a17a00a54052902ff22ffd10148b6a45ef02edc10f40a6a025802a29174c8420458581864236423e914349ce34336233690cdc865e065f8331819d6067a067f8341c0d280d5706b3034bc0d400d1b024222a5c3902043e05058146539e01cf742f4017f917bc04c844b9896b863323ff81ffe92ea42aa219180a50167208008c6643ff03ffd0872194944b581319099084b0020f02f990ca2126a1ffe889b49cf186f850da735d147c07894835062b0bfdc2f6c32042078207410e44b5c725139a81cb739850a1b45af2319d20d41caf4d5ba6bc9397a09a7032402d6916940640471d235cc0e1c1c9e0d17961f87cf272fc397a724e16bc8b8727250a1b4633a6add35e489a703241c9c8623872bc3c4c319d16b68b5a4e04019201696593614368b5e4633a41a837da9ab743240269c39380b5a4e0402d280c808e3a46b9838ac18548b8b05c798278633a381d0e088d7306bb038e81c3c1a620c811c5c0f131c7816b508fa450d231991ffe8b37048f018d90a0c1466105e14c60b5c8c6643162315d0c120c0f05b5230bc31b428693416319a18ce8deb46f7235cc1af40e07071f14ac85a307c9850da2d79134c0bef02ff22ff931468b8605d50b73850d23ffd087004fa059b0117048fc4e2c665417809c946bc90c64871a471b235d80d780e0a05ad22d281696715e20d410454e2882d69168c3c5e11f696ae18cf0a1a44fb822bcd3842f2854bc100511f68a1b45af2319d1ffe8a9a04450381d0e089ab206b9835d81b160d9e036d01b900dd00deb06f7838b81c74072406e7038580e42054c0cc6a28dc147609a60e0e82fe937e484210443a24d8081c8b4b020a0209c314684e10537814e013560b73425a013a00bd80622065706408200a23ed16bc8c6742fb02fa80bf4064045b9a6fc10b3c048c45a58702c0b948a8e052f061c0563c100516bc841433330b5b45ad22d28d54c211c14de040e456d0209c2bd423ed14368b5e4633a62b016e686404a50038fd16b686be0251025180da412320ac885382e170c6745fd21930cc4c100514368b5e4633a3ffd1534088a030303bac356e84d00290028dc14760a3e04d30269c16b68e074382238291ae60d76035e01b241b3c06e40379037ac1bde0e2e071d0363c1b4e0e1e0361036680a981a6203202323c17f48bea05b9a16e8184e0c2605c7826ac375c93a30822a15210a72085b42b1029bc104c0827031081250311a0474350d1b7c448d03c2936c0078947ffa2b380e580400450d23ffd0f248f16478781e300f200f0743c703a581dd407844583814a008721b8c4214010a810149015465da24fc087c065e0336089a82d726d792c2c866c466da19780cc20d46069302da9150e8b9a15170fff42272585808724ebe11f68a1a4246224a816961b240db801dd11d9e8ed743940277cdb54100536d608f6447ba209c46746d8c47dc23ed1ffe8ace0daf221380ecc88f7449b011b811be4bb2143489df0f251b420da683c5911f48fff429403c3c0f1807860783a1e380f088439022725bb50cd88b3627190400447d228691ffe889f022881d31087209f3022724b004dd4286909400518074b03c591dd40fff42941b3989c38ceb8787823e90b5c879243c601e180f20078e05838121119d68cee432f019840d220d5e035202a1d0c5485d016d5065e0cd90a1a425083c29143489de078b211680e581b1a442b1b1787ffa3cad08726bea080088fa47ffa2b380a5005840479219c919cc8ce7433a21978197e06610663034e819b60d270573215d1089c889b4543a1148166c086f021c820ec0eec401a0f248fff458501e25159c0856022724bd847946b9c1dd66b6611f68a1b4633a14800944094605ffa1231191e5842143685f605a502ff916ae8a3e04d381c111c148d76035e038781c6c1a620c6508fb450da6b0c359c0b5b451f81288128c06324246244e838cc286d18ce8e074705235cc0d780e3a071b019010c648a3e31590a1b45af2319d356e852005ada381d1ae60e3a03202323c0c1c587616bc8bfe45ffa62b01716671e14368e074705235cc0d780e3a071b06635147c18ca16740a1b4633a58550c8084a205a5973188980b5a8200a2d7914940a4b073503dc91efe07ba4d018548847da286d18ce84f604f783d1d1ede8f5b44f381848137e863246e7235d838d4286d09e409e71e8d0d760df908fb450da2d7933d419ff05b9a69ed0a4004a20cc6a583c246423ed14368b5b4703a52811ae60a3706cf036ac09188b4b093d08f2448fa3399197e33ce08d0108216bc8e3a438f235cc0d7807190384018c90c222dce16bc8c6747ffa2a6818dc05f605fd22e2c2f74307c3204626c5b54286d0ffc0cba032e0fe687ff0693c1dbe8f9742c90fdb8d2621640163e1dd21dae85911f3d07fe0d2303e690ad23e3e0ffc056a05678fa785eb063682b80a5a82f5097a859f8abf82f50b6a850d216b918cc8fff426321321173e05f205b5218d90b780b7602ab232180c8c146618ce8fff454d019282f7423ed1ffe8a9a04450249843b4319d1c0e0e260caf02d6917fc8cab02fc219010e228d761c7708fa450d219b119b4865e065f833ac19fe0d060242212d813ee12f217fc899b4713235cc370c32bcad9c2869155c19e24268013440f100eeb33fb08fb450da379d33cc661a11f699ef143708fb450da1ff81e340784478703c780f220e97078fa2fbc33d40bfe483521c21275686bc025102518abf423ed14368e264aa4a35cc0944094606cf048c878d03c38cef417a82aa416645554286d3310852002510251c128c0e97336b0de74cde86f485af2319d0a700b7348b8838391ae60e2605ff22ffd0ac0064a16af160c0eb50b8f0a910b5e4633a17d817d4064045b9a1c790d781c220d8286c246b981af01c1c0e3a038a198d832022cf816942d5e11f6848c46cf2367d0da086d246b9835d80d7806be03608379c1c4c06fe0384038fc33460eeb3337040145af2222814940a4b04078102810b615260ffc19961e3f05c90207214e42a442d7918ce91530cc6a1810181407e145a3029bc57f4319d20d40bfe4c56017d832043c780f10660a327a5e0e1ae60bdb071d06408633a1ff8314e8c6f032086591109c196b03b001e04275610580c9e8614d0ffc196c0c2302d790a9298a342e202e9c5b9c1ff8c23c659c1dd60e970c9e90458cb283bac83543a5c9d5c1cb01e1e19520775995f842d8a96874b99598633a381c1c4c0b5b43250bff83ff04eac2a92194032a90a0e0a3307fe0c560f1f850da28ec147c0eeb07751945897b044e832f0333821042dd85ebc10011ffe886f021c187983ff03a5c275615490c9fa41a878fc1ff832663c7e11f68de7437a235cc0d780d9e070502d6d16b4859e30e30a1a450da2d7918ce8fff44d30269c2512078e03c601e400ecc8f074250810e4089c866c466d21978197e0694069782a5c32200bfa42f4017b00c94055445b9a2d6d149e0538070525c302a442f780ffc13ab082c03c7d080088fa450d2286d0b5c8b5e463323ffd134c09a7094482fa80bf407844783a3a580f18078603b322dcd087204a102dd011390cd88cda432f032fc19760ceb0683835181acc0d6e067982da90c6c85060c6a05b6009928484443d027dc10148456048fa1664166c0b5b478b21c11184c0d760390864c8200210050b5c8fff454d012c00ba2080a440f010390a7218bd05ad2381d1c148d73035e037ac1bde06f402a60614d08422b1e11f68a1a459f82d2c194c8caf03c9218380c648719438d235cc1aec0d9e0390812310b3c193216bc8bfe45ffa2fa80bd82dce0e58079130d70a1b450784ea87ffa2a6816b48e0746b9837ac1bde054c158d18490cd90b4b16b50cbb0675820290878121208029890054b21060082c25fe080284140413097f836d01ba0096813a608028fff454d038990e288d73035e035c81bd60def037a015300ac8854a42a4210841054103a10148cbb432f019b030de226e0cc0202a19cc8cbf1a750b4b09190421081d0400447d2585810f440422e7c17830c0503bac16bc984d44270612120d40a9642a5214e02e6a0b7342e30bfa8633a3ffd15340deb06f7838e80a981803158d06080c53040145af22a590a948539029c103b8c229848823e238290d78366a0cbc351a0ffc3c7e168c3efe14de3efe1436906a0bfda2698134e0a3e0c12860ec1d2c18020f0908fa450d231991ffe8b27059583adc1e5c93a3021c81db90942044e466d232fc1a5e0aa745552293c0bd005484b9a8bfa8200228690b5c8c6747ffa29180a480ea703ca24e8c0872076a42508113919b48cbf069781551154e85e802cc82fe916b685f60703a19011ae638ea18ce8e0e4384235cc0d780e07038f173785a50640850da3ffd1dd417f1421c85fed134e3c1e18ce8bfe45f5017d80c8094ab435e071e8336033b82c2c121208028b5e4bdb05ef00a9485484527820a82fce8b6b2f490401447da3ffd1534088a0be7a1d440812090e0b76a166416b68e074382235cc1aec0d8b06f5837bc1c1c06f00443815302c3614ca08028a1b45af23ffd153413ab082c0103916e6961f421082fa817fc96fb44d3815310bdc8deb46b9870e85af214e0205c977c035e01c205b9c28690b5c8c6647ffa2f1c1794075e09d181dc10942044e466d232fc1a5e055445278152114de1f7a11f68a1a450da2d7918ce8fff454d05df00a908a4f02e30296c17f48bff42fb0269c14760640471d235cc1bfe0e0705ada2d690b320b3e45a585bb52dbe090b0b8681da10942113a18ce8de7437a235cc0d780e3a070517378200a23ed14368b5e4633a3ffd15340a6f029c85160205c9735035e02ff917f48d770361036681b940dcf037501bd00df40dfa038c038d8146e0a3b02e302e38171604b40b97a2a590c6405990b8e02d6d081c8ada0703a1c11104e08260579835cc1aec04e106f5838e80e480da704d5815300c8084940b85a2d28195c964d449b013a03114319d1c4c8e2a46b9835e81c740e0b032022d285ad4319d0bec0560032022d69226038ea0800840145af23ffd0bd005c6097522a5910f4171c02072207810148cbb4330219780cc20d2e069592e28200a23ed111408a604538203811ec216e08008401447d223ed081c848c440f0246880843968b6a41af037a42d7918ce8e074705a35cc1af40def0707038e81c540aca483502dcd16940bfa42f606408633a15911bde86f846b9835d81c0e0e260707838ec16b68b5a483502d28813423e914348fff4b6f85858089c84a00242233ad19de865e0663034b80d2c52861ffe866c466d21978197e0694069794a1850d210f8141612de2c2d0401447da2d7918ce96a545250292c0a4c0f5607bf83e180f8c040a03dd25ae10bec0bf702a42379d0de88d73035e036781c740e0a0246219010b3c2d6e11f68c674b54a35cc1c0e0b5b45ad22d282d588d7606cf838ec825c22280d8c06f82d4d088a06c5837bc110e15922d40169c07ad03ea81f4c4a2618ce8c7f03f301fa8944c23ed16bc8c674b28a301c1816063c063d82db816de0c6f063b059842048162a0b20859352cf086cc46cd235d80d780d7e036c81bc01c1412b04b2222d6d17ee04610493059c5292e054604ad0419847da11f111ee84920897a593c5adc35d8382410051ffe8a9a04450365d0d988d7306bb0362c1bd60def0378015302c8885644405888787ffa2a681114042c082da1ae91aee8d76035e01b180df006f609582221c0a980bf72ca10f1e2c410a8f0ac9070446bb06f0847da3ffd1534048c46cf235cc1bfe0e07059f0b5b8200a3ffd1534520211f69636023e2365d1b348d73035e036781c14048c459d8b5b8200a23ed08c808c60207212310a720d9e42a4a35cc15dc0e0716b708fb46b9235dd1ae606bc06cb8381c0da0047c480b0b5b878713a385af241a816e68bea17f50b5e452d82a3816e68bea0ac9157d143508fb4633a2cec1674048c432021b490d7c38fe16741902168c0a6f158f0401447da2d7918ce8fff454d039682af68b720603830280c780c7a063d83b1c16dc0b6f063783ea92b8a0b5b4703a1c111c148d7306bb01af01ae406c906cf037ac1bde0da7037801bf00de8105b02a60576d1696147d02a4a2b1d126c044208d6a20bc2074100511f68a1b42462453d09e20a3a0ae3057300a928a6f029c823a8081c8461235b040147ffa2a680a648461020b049484630af3847da3ffd1534157f46b9835c81b160d9e036e037ac1bde105b04b7815302b52890a0249051f4ad94196031b452100802888a05ad22b1d1c148887435e010908d6c23ed1ffe8a9a024622d2c16b4870447052382d1aec06bc06bd01b100db20dbe037e01c001c3c06f4071502cf92b12958e0563a1525126c0aee235b040142a3014e40af48464081d0a1b47ffa2a6817fe8a96486aa17b90a5c0a3a04f31515870394858368048c849f810f844dc100516bc94710a9fa292814960526073383a980ea80ef303d503d581efc0f8603dd25530285a0a1b4633a3ffd16b48e074382238291ae60d76035e01b701bde0e3a06df01bd012de0ac74563219010a928548443b82fc8109c13e24437010e41e54850109830b4a02fb050b0563423ed18ce8e264715235cc1af40d9e071d0382c827c16783204100511f68a1b45af2319d1ffe8a9a0a8da31f81d7c05b6031c0454d1f4c944e48d5038991c4e8714427882d6d16b48d7306bb01af0168c0b4b06b901b241b3c06f0038001bd0291c848c482d94838a8821d481eb491aa05ad22d187af43ffd1534088a043b0256c4bfc319d296e0eae08d502d6d16b494ca0a6b21af00da00dba06df8387c0e24071e04b7853710bc20bbf0835238391c1e8d7306bb01b600d9414f302ff232ac2fc4100511f68a1b4633a3ffd1534064a0320217b90cac05a605a384e65091884f1051d027980924092604bfa46dd12b6880b11d50c6745ff22ffd20ec8cab0325109385af235dc0de80708082d841a80a948a9645ff22ffd175c05c616e708fb450da38990e288d73035e035c81b3c13b1482d813c413cc14ba448501248238046de11f691cb424e048c874b93e48a57a1af00e10106a05ff217d817d452ae1c140b5a45a3075a89f30b5b85af21bd00e10106a05b9a2ffd294005c605ad215802a442a5c553c319d1c0e8e0b46b9835e81c740e2a0320217b05ffc286d13cc04e04373237391ae60d7606b901b3091ec100511f68fff454d0103911d411ad42490119059f42d69168c1f861676080b029c91d48299010390a72152614de1f8614348c664633a17a00c940640464d018d90cb0060804fb0c8e83ae03bec9e74100511f68a1b4a292205c0818086a0435810d8122c07400204039bd1cbc8bef0a01850b0133c84ce42b22283c0a70096a46db236dd1aec06bc0707841a8817450541dd614250a2422d7918ce85b8063f018e0253a454e11f6943707ad01ee81e7c91aa05ada2d69276286bc0368042a120d49264492f049652094423208028b5e4a14a292c0a4c0f56079da2fbc28580ac645a30f7a8633a37bd27de1be2274690ab46eda1af09d8c100511f6881b04530229c1d7c0e9b4757223d917de0d9746cd235cc0d780e0e038a13fd850da28d81d2e5012080088fa450d23ffd0804086f022621139127e04a002202121119ae8cbf0ced0f0e27f906e14371235cc1aec0e260707841a85ff4100516bc8c6749f2a129012940eff0777a3bd917de099b4370a1b891ae60d760703838981c760b5b45ad217f91694064a0c8113db0f15105809d593d7847d2286923fc844c449f81280271819b21e3c105809d581e202354105b083502d69208a8b4b037a21af083b41af038a423ed18ce8596073d03dfc23542d6e08008fff443781044089c8aa7466d232fc697c16b91ffe8b6a454b82df80b82155211f68e0e4384235cc0d780da6036801250246435d86df4481485f435cc7074286d134c09a71e4d082a0a650a1b4633a1c2120ce86bc032d032d80e3c190220b01067082d841a881cc202910de113a16d48cc743320d4b82948544847da1b40270412320ffc069806ab82f9c55fc2d790bc40bbe07b90b73865f833cc48fc12110cbc33ae1f16106a1f370438089d065e0d23065e03488a8a8227210e0242423ed14368ddb070501485124e2d6e26640b5a45ada4dcc1e3c0e97072d136f88c7232ac5ff4319d0c9412f349608bff847da286d267813400290a249c26b28791047da319d25a406404246238e91c7c92fe46b9835e81c4c0dbb05ffa25f84b7423ed16bc8c6743c884b480c80918e4246238e91c7686bc05a5812701ae60d7606cd01bd011ee0e26038881d9917fc885602fc24a283c4c319d0dd88d73071d1154847da286d18ce8c7602d3032ac25a4048c45ff2249c9814100114368b5e4633a3ffd1c0e8e0a4705a1c191ae606bc06bd01af81c1c0e3a037a038a81bbc0bff45ff2454c0a428eea078781e200f220c960320217d017dc05f605b9a1e110f1485c605ed0159810fe0a960783a1e250872042a0214022691014866c432f0cbb8715214851af41bba17dc266e11f68c6742d3024e80c80899a471da35d837144ac4673c11642ce435cc7134286d18ce86ee070584b0c290c37790d7c1c1a0a782b1e12bc131a1ffe844c4336233690cbc0cbf034a034bc152e2aaa0a522daa0c380c3a11d5066c4264a1978683c35cc1c4c2ffa0e088e0b46bb035e81c3c0e2a02f70bff8633a36790da48d73035f0381c1c4c0e3f05ad241ac5ff4319d192e0c9605ada40205ffc325c5adc16902c1435e871543369197e343e0cbc0cff0683825ac263423ed14368c6742d3024ec0c808521471d235cc3764198466dc3ffd153406d007050387c0e24071405ad22d6d0bdc08fb45fd217e116960560024622cec24da10240a950714494d01af085f423ed1c4c87144715235cc0d780d7a06b9036680de80e0b082d811f116b48b5b424e112985d7054a847da2d7918ce9259424404978217c86bc070501c480e28071e05ad22d6d169605a6032022ce80c941264083502fe90bf08bae05b5849b40a94922811ef0fff454d0416d10b40d7246b98377c1bce05320a910e0e4385235cc0d7c0d9706bd90ac847da4815093806bc07050b5a847da319d244c9205435e01b401c140e1f038a01c7816b48b5b4597012310924059e032022d28168e0cab091e241a91c1c870a46b981af81b2e0d7b082d847c8200a2d791ffe8a9a05fd217b916d605c609152416d08440d72435d235cc1aec0de706f3029e82a4411f1152c8d9b46bd0dea847da2d7918ce8fff454d042f90d7806d007050387c0e28071e05ad22d6d165c048c42490167811ec864046cba366d19560d7306bd035c81c1c0dea082d841a8152c8bfa42e305ee8200a35dc1b3406f403840416c20d4444e080288fb450da319d1ffe8a9a08cb213c413cc0788078703c681e3c079108d502d6916b691d3447981270238086bc036801c7820ec848c42f0841a90b3c0b3b07072383d0c808d7306bb02d1c1bbe0de70365023a91016084b02990549847da4730236e849208e5a12310d781b420b483c5e08028d77036401bd00e1011ad482d841a8152c8aee041788ce8200a36580de8070808350152910960afb11d50424133f11ad435e041d920d48e0e4385235cc0d7c0d9706bd91ab86bb8366820b611ea16bc8e0747052382d1ae606bc06bd035c81c1c06f407150416c22a6106a05ff22ffd152c854a45d7017188b8c1e208c4c19010cac14861436852144df2273826b41940314c286d18ce8ddb038f045c8290c23ed14368c67488e22efc0bc211684487812200f22117105ad22d6d0938093b02d3042f90d780ddb038a01c780a429153064b864085af2381d1c168d7306bd038381c54115316e7081e101508fb450da319d229e86bc03680376c1c140714038f042ac16b48b5b4597012310b3c09270290a195822a607910c810b5e4633a1798179c17fa11f68b5e4633a35dc1b3406f1037a01c20217c905b023e244bc22720b7342f302f380c7c0c7e02ff212311c4c8d731b3d08fb4633a31e818f60c6f08948123116b68d9e46b98e078200a3ffd153408c60230814c888ec100511f68fff454d0124809188d9e46b9837fc167c8aee02320443c2a4c10052204110e435e035dc1b3406f4085f2416c152c854a423e220bc1096103a11f68b5e4633a376c1c140714085582d6917fc8b2e05e701e4483b4100111f488fb450da2d7918ce8fff448781220125410d505ad22d6d0938093b02d3042f90d780ddb038a01c780a428bfe464b82f382126864042b303a1c0ec40f6b07c501fa0112e866c466d21978197e0cbb0675833cc1a5e0484485e8434440543829217486bc023710be8200223ed14368fff424e024ec217c86bc06ed838280e28052145ada2ffd13e4059902f40247d0820155a1aee42b6083410ba08570b5a8200a381d1c148d73035e035c81b3406f4082d8103908f8882f152d05a40fc30d9a082d88f7847da286d212e319e11f68a1b45af2319d1bb60e0a038a01c7816b68bfe45ffa1928179c0cab08498425420ec84f604f7052183d0a2fbc7d5423ed18ce890f05a583ea83204336d0cc2349a11f68a1b4633a1b401bb6071e0246219010a000a160a43040043ff01e001f0e202a18cc8fff42b302a9d0aa88abb46450168031b423ed18ce86d0070501c500e3c048c45ad22d6d17fc859e0655864085af22efc0bc22dce11f6905d18cf08fb45af2319d13d40f5f07b303dac16e68e0e482a07088200a10b010b4103a11f68c6746b9235dd1ae606bc070381b400e3c0b5a45ada2d281696064042cf048c820023ff80efc07c01015040145af21529152c8538029c840b90d780d7703840103914bc2dce0802902402a522a590a72102e435e035dc1b34040e4417847c8633a38280e28071e05ad22d6d169405600320219285fd423ed1bce86f446f5235cc0d780d7a06cf038281b360b5a45ada11f11696049209190400447d21e181e1e0eea02422202919dc86610cc10a1b465d02ff916b68e2a46bd0e0b8200223e919760ceb040521ea41ef61212

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21823 25918 == neg 8 ||| pos 20 ||| pos 43 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 20 ||| pos 43 ||| pos 84) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21823 25918 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [27, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 2 (by decide))), (sz.lift (by decide) (m.bitC 2 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 3 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 63 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), (sz.lift (by decide) (m.bitC 55 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩, ⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.holeEC 16 (by decide)), ⟨(sz.scStep1C 9 (by decide)), (sz.scPropC 10 0 (by decide))⟩⟩, ⟨(sz.scIncC 11 1 (by decide)), ⟨(sz.scIncC 12 2 (by decide)), (sz.scIncC 13 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scIncC 15 4 (by decide)), (sz.scCapC 16 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 20 ||| pos 43 ||| pos 84)) (b8 : f 8 = true) (b20 : f 20 = false) (b43 : f 43 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 40, 86, 168] := by
    by_contra hno
    have : (neg 8 ||| pos 20 ||| pos 43 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b43 b84
