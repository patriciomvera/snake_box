import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939883651))))) (.fork (.fork (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))))) (.fork (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))) (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))) (.fork (.fork (leaf 83022322917507) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 110512261243017) (leaf 14844279480323))) (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 1155085))))) (.fork (.fork (.fork (leaf 42332338626565) (leaf 80999653353768227677749252)) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493)))))) (.fork (.fork (.fork (.fork (leaf 95118293049477) (leaf 112710479093893)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 119691183188135269272494218)))) (.fork (.fork (leaf 1171471) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 43433863553039) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911367) (leaf 120295719821861886777966726)) (.fork (leaf 120295719893919480815894662) (.fork (leaf 120295719893927177464438922) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 9346855575561)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 122109329903209914249134212))))) (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 84023517438318590189256710))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118209782161559) (.fork (leaf 118208171532423) (leaf 122713866609000723063652486))))) (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 18143619768329)))) (.fork (.fork (leaf 18143619751945) (leaf 48929945329673)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 119309428007063)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 6107127827) (.fork (leaf 6107127819) (leaf 6107389979)))) (.fork (.fork (leaf 10671595675) (leaf 1015176725534081272640691126410)) (.fork (leaf 15944730714125) (.fork (leaf 86322065875085) (leaf 103914386186389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 34636696870927)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342700049) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454617) (leaf 123708011454609)))))) (.fork (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 99517413531813) (leaf 95119098552453))))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 56627600613383)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (leaf 88859811084653856798556166))) (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))) (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127550160291368085226799238) (.fork (leaf 1384489) (leaf 89464347826477860678582308)))) (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 103915460059277) (.fork (leaf 103915460010125) (leaf 130303739076749))))) (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446953) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057)))) (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))))) (.fork (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 99517816152213) (leaf 103915996881045))))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633258023) (leaf 65424633258007)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334))) (.fork (.fork (leaf 100617327796375) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))))) (.fork (.fork (.fork (.fork (leaf 66524816023593) (leaf 66524816023577)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288703145)))) (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (leaf 192)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))))) (.fork (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (leaf 55531042021381)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377247941)) (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 125908377182341))))) (.fork (.fork (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 127008023044231) (.fork (leaf 137221566992417901101244610) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 48933166964805) (leaf 57729259987013)))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 44535120437257) (.fork (leaf 57730333745221) (leaf 48933166948361)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))) (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 128107132035209) (.fork (leaf 128107668906121) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939107644646129676) (leaf 121510062301381)) (.fork (leaf 130306155323589) (leaf 114912724033677))) (.fork (.fork (leaf 121510062301325) (leaf 130306155323533)) (.fork (leaf 130306960629957) (.fork (leaf 121509793800333) (leaf 130305886822541))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)))) (.fork (.fork (leaf 139035177109791426989293708) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))))) (.fork (.fork (.fork (.fork (leaf 100949364644899552838074382) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 101553310987325458780586000) (leaf 123709085556937))))) (.fork (.fork (.fork (leaf 123709085556881) (leaf 123709085524113)) (.fork (leaf 140244250453817950360633488) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))) (.fork (.fork (leaf 1744981) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 121510330785989)) (.fork (leaf 134705007206611) (leaf 121510330785941))) (.fork (.fork (leaf 119311307415701) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676))))) (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)) (.fork (leaf 122610110882003) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (leaf 135804653068487)) (.fork (leaf 122609976533143) (.fork (leaf 135804653068439) (leaf 142057860602721072089546950))))) (.fork (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584074776) (leaf 123709622509781))))) (.fork (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))))) (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 105181121531399715324264476) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 140202833862871) (leaf 123710025162911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212113) (leaf 141302345474257)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))))) (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 57731139264581) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))))) (.fork (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 66528037642281) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 61030211084387) (leaf 67627280851043))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 130307497500845)) (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)))))) (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281))))) (.fork (.fork (.fork (leaf 70926084202605) (leaf 62129856946257)) (.fork (leaf 70926084202601) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323415))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988822)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414)))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (leaf 8523833435)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255135803) (leaf 17114833147)) (.fork (leaf 17114816755) (.fork (leaf 17114816699) (leaf 16846315739)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))))) (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2105473) (leaf 70927023743041)) (.fork (leaf 70926621089857) (leaf 141304358772929))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4227365)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4358447) (leaf 4210995)) (.fork (leaf 4243763) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))))) (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4342095) (leaf 4292945))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4325719) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4243805)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4309351) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4260207) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089))))) (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4473255) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))))) (.fork (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))) (.fork (.fork (leaf 4473267) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4555197)))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (leaf 4440517))) (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137))))) (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4424145) (leaf 4489681)))))) (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4473301) (leaf 4407767)) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461)))) (.fork (.fork (leaf 4538845) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4522463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (leaf 4522465))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4489709) (leaf 4506093)) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257))))) (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1335435)) (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 745483) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990795) (leaf 16644137080)))) (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 9664159760) (leaf 9664225296)))))) (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))) (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 136349106503696) (leaf 1335443))))) (.fork (.fork (.fork (leaf 483347) (leaf 1204283)) (.fork (leaf 745491) (.fork (leaf 1204315) (leaf 876563)))) (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 10201030680) (.fork (leaf 13087473688) (leaf 109961363914776))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 116558433779736) (leaf 117657945423896)) (.fork (leaf 10201292824) (leaf 10201423896))) (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 14362001443)))))) (.fork (.fork (.fork (.fork (leaf 745507) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 876579) (leaf 1925283)))) (.fork (.fork (leaf 942115) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 117659287601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 136350985551916)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12080341044) (leaf 12214296630)) (.fork (leaf 12214558774) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 13422362683) (.fork (leaf 13690830907) (leaf 13825065019)))) (.fork (.fork (leaf 14227767355) (leaf 14362001467)) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14228676692))) (.fork (.fork (leaf 745539) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 15772221512) (.fork (leaf 16309092424) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 113263388508236) (leaf 13690953804)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 15772254284)))) (.fork (.fork (leaf 136353133035596) (leaf 13825171534)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 136353267253326))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14227824724)) (.fork (leaf 123159530176596) (.fork (leaf 136353669906516) (leaf 14362042454)))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1925339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (leaf 136354475212896)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16643981427))))) (.fork (.fork (.fork (leaf 16644989048) (leaf 37716295688)) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 39730249820) (leaf 39864483934)) (.fork (leaf 39998783592) (.fork (leaf 4964915) (leaf 5046879)))))) (.fork (.fork (.fork (.fork (leaf 5128809) (leaf 5210739)) (.fork (leaf 5292669) (.fork (leaf 5374599) (leaf 5456529)))) (.fork (.fork (leaf 5538459) (leaf 5620389)) (.fork (leaf 5702319) (.fork (leaf 5784249) (leaf 48189956681))))) (.fork (.fork (.fork (leaf 5964495) (leaf 49666531917)) (.fork (leaf 50471936591) (.fork (leaf 6243057) (leaf 51277341265)))) (.fork (.fork (leaf 51948511827) (leaf 6341373)) (.fork (leaf 6349397) (.fork (leaf 112) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xf20077a024aa14b50cd48fff02e8017440ba40ba605d3819c00ecc0ece077b01e441edc07c403e281f750fbc0fbe03f001f84125e0499066b819b48e3a0f976518216449652078244af0173896560fc6659692cd4843507120a5a8ffe430b0e1240fa2851502ca8f2e4773cc99508812aba0a5a86858147052d424512b8d0c2c4b1145bb91e4c96340fc643428c9118f9e0e8e43720e1b1e7ec14b10a5a8ffe433201a080b800fb7655592baa10dc14b10a5a8ffe657483f190d040511258422bba575c14b595daa10642e403edd94ba4723257703b9d12be4af244eb8f3350e8a8e8e4747a1b840dc80dcf06ef81bf41b9c80860a588ffe47a7a273dcb352a9254e414b51ffcc1c444afcaa58296a1a140b9a324460e232490747414b51ffccaad450b014f40a7c4ac7256592b601f8c85cd952d4acc5083217201f6e852d45130289c0f5c87ac432b011f450f927c2952c3ffa16ee47dd23ec108487e343ff910ac4ac245bb91f76556414b11ffccab05083217340b900fc647dba1a08956e04411dcf052c4296a12b0954420ff0fa8828983d7411046f6c950479fb4aa7953337a4954b404c4296a257c4184de921ffc84411ec40ee786dfa771253841b311b3e8d0e034601a741a2f29c28e464a704b66324387ff32a24952a38498345052d47ff2150012be386c4773a1b900b2a0dc7039483a386f7a1f460a588ffe45bb884190b9a05c807e323edd0d040511252e814b594dc20ff23918c90d1b7e868c0350129c01dce895f0277128ec9494134a0800ca640a590400429621b311b3e8d0e034601a741a2e4a610773a12b06466b3580921052d44af813b89477290694a686cc4366a367d1a1c0688034601b101b1e0d1793df20ff23918c90d0db886dd468701a201b1c06c593df4a41107f8c90d0dba86880362927c00f58896e0f4106cc468701a740d8849f724f807ac87ff21c250e1486e1037201f550de20592046b211a9731a1f460a58852d6475a185893dc8b771083217380b9a05c803c123f191f6e8511107fa1b310d9a8d9f468701a200d180695034e81b100d820d8f068b927bc93e007ac4513928381dce84419415052c47ff213a40958fcf60a5a8ffe44af8166409dc49f74384a1c290dc206e403eaa1b801bee06f102352808408a80f4f46338b1f8268a1349097c335403d721320131ef23e0c8c84ce8eb210020a5ac97b07e3283fd0d9886cd46cfa34380d10068c034a81a740d820d8f068b927510a7c0a7f08103268c0eb48ee743720371c6f6c3c7e683f052c47ff3268493460ee74274927196f6c844206e3a1e090dc805110d90498a8296b26ed12ae0a7e04af04f7d0f0486fd4a6981b9078fef77a0a5ab7f103d0213b00faa938d07a7ac11d894c06e4037e838fc1cec074224d281e09934e04945a9d91281a97437bd89541bea0a5885119315052d44afbcc38296a28580a78053d0513014540f5c878264c503b9d0b3204411233b08480dc80dc7039483a3870be057947dba2ad808fa7e9a0a588ffe4274812b029a63f3d42e003edd92fcb7b6506122cbe4becdfc40fa2c13f0fab052c4296a3ff90d0a49740773a13a64b9414b512bf08b60a5a851602963253914ce48c0457b925741f6ec96464782ded90a183cb30f5d07d56478214b5920e19a407a7a275a489414b1914e3f5209ef924ac0f04850c03d72ded80faabff5249c23d3d29a6938a271b052c4296a33599254c8a71fa904f7c92560782425612304807407d5649c2534d1a1e8688036084e340f408f4f42754933866b266901e9e87a04f4c8c11d7e86488e4372019a10cd2864a03ad379d9932c491829623edd924c84ac91e148f0649187d58372386c8296b241c33480f4f44eb124496f6ca46f5a8a8f2cc194c07d943d7216f808fa091f5c718b5fa24aacb8450c406e409ef8fd0c0eb4400103d02d4b9905ed3b60bd088560a69a1a191a1e8d17468701a200d1806be03608367c8fe4138d02f6a3d3d0bec0bee224aa15f40dc807d14597c4ac8296a1e0912bc04421b5e381c8296b1e288f2648e623cfc1c48296214b591788a160533814d091a40fc6428881434143c078243d721eb112bc04420838adaf40dc8075a84b5052d433201a1491980ee744afbcc5a460323181f6e87d5609da215a422c3ffc0b5807d561151090c5c74188245441f45165e44ac43723d068296214b51ffcc7ba434001a080a64053607e331fc132f20b2f03eaa3b9d0fa2c84842d6122790aec05161fa937b686fba1bf51bfc86e103720373c0ea80e8e075bb44b8296a3ffc90f019a407a7a1e8109d4488e42ce017150d928d96468701a240d0c0d2e7e9d04964296a33590c4005161a4e912987e86304749ef8e2910dc84250465b81d68093832c5433aad12d0b6a273e199d07458296a33591ffe484d0310014586d7a3f5213f089f8d65c206e409ef839d80e84075a224981e09091a14d3442f81a191a1e8d0e034401b100d9206c102e2a4e340f40859c07a7ad4717e860bbe0334a19d50c840c9602d021eb10a9904c21ffe08670fa6a2e393df21a1a1f6ec7f8240a214b50c4005161b5e8a1884fc6b2e1037204f7c0eb4381c03c1216f829a687d94687b20bc69da8688225581b04271a3d3e0802852d43a2a1d191d1c86e106e301b901c9e074003aa01c0c0e4c075a1c52219a56fd643525bd52179514ac0cb602d2815e10ad08428042709568296a66901e9e87a04275018800a2c349d1823b129827be06e41fa18d4b90e84075a1c52219a569dab7eb03a2a1d196f5485e5437083718196c05a57f09052d5bdb211080a2c351523ca078287ff218c97c4414b58fc2853d04af04f7d70d8878246ff21b901b9e0e8e12332f7811d6e33ed8f2d40a303c131f746f6d1f621b8ea0c2037203edd65011e528fa00fb742df01f65650086e4039483a39948d1f12131c14b512be40a303c131f000fb285be07dba830884c6b7a4037201ca41d1c324470bf328043720371c0e520e8e1bd232918296b1ea81dce895f02cc9091d6f48844006e3a83080f0486e407dba1d680b7c102479d147a02123aded90884078263d1a2cbe3d14df280faac22a0fa3052d429e829f827be86fd437f21b900dcc0dc70747417299f383edd0b7c1f660a58852d47ff213a40a6a0ee742208257c848f07120a58852d47ff22ddc420c85ce02e682e580b90078247e323edd0a220682239191cec1dce895f02cc91da9139c09cf07a7a1e8108823c7a102f21bc50dc83f1f45138f3a43d6410010a5ac748436621b351a1c0688036201b701b1e1fce033321eb90c8c07ac428911d518eac040442063355820021074c94414b572cc89d71a2e029382048044110a0a28fc405086e406e3c1e782f423ff9648686de4344836b80c7c8c7e639e817b50bf061ea0bd086093a7f052c42f423ff909d204ac0a699058818fcc72903332199564868bef032a01b310d9a8d0e034441aa836f236fd0d12068c069701a81f9ec1a191a2e8d0e034601b701b3ec90e0a58852d47ff215a48d80078244af11b901dce84e902cb11c0d16ee0b9e02e5017303fd68fc647dba1f650d04061a0ff1a285813ac36a00f41052d624711b9d145c06852378a18583d5c86cc4366a367d1a1c0688034601b101b1e0d171b5e341ea0e22a3058926a04646e3a7a000dc08dce43708373da7ec3ff91f8ca9268699052d423011b6c8dae8685081030d610eb4b461839f0ffe45bb82e783fdef2da1ffcc6cf07e330d610c343c75549330e821ea414b5145c15031e4e218583d5c86cc4366a367d1a1c0688034601b101b1e0d17683d052d47ff212288af00ee744af91a601f8c8685100b014b10a5a8ffe634b22738139e0f4f43d021458793e886e1ad9882e56ede87d94372017080eb43cb6430b07ab90d9886cd468701a200d8806c106c7836d87260cffa1ffc861a84c9052d433201a148bf8467b442b053790d0c8d0f468ba145809dc0d0e034401a300d2206be03608363c1b6c0d9f1c9807ab8668abc7542cc02b7e244c14b58c463c7545bb82dfc0b840fb743eca14580800852d42f4213b86a66b7791a8a8d6cc0dc807d55acd29f840de207040386038981d3e075a1e5a01f458c7a4653435f235f91a1c0688034301b001aee040454c142538200214b10bd08ffe62bea46c00d8286c242f6a1a200d180632212b2343c0d5006ac0298010110f4089a61a48077f87a7c1001080286cc4366a367d1a1c0688034601a440d7c06c1068b9122508088ad6020d016390b1ab34b4204a1150115e0631044b8cba884ae3d3e0800852c4296a3ff90c2c1eae436621b351b3e85160277034380d10068c034881a640d3a06be036201b041b1e0db6068b810117260334d42cc01f550fa2855d19c88cd800b1c858d420f018e8655cb445428704708200214b51ffc84020205010c88b8e8616030c830bc3d5c86cc4366a1b391b3e85160277034380d100689034601a440d2a069d06af81af80d8806d8069381a8c1aac06c106c7836d80d520d1722e98cd3516ee0b971c8287d987ff216600faa87d142a4815f50f4089a606378cef1163ebc9a08b1052d5e3aa2ddc16fe05c207dba1f650a2c45a54366234380d7c04014296ad6cc6ef235151a99a13b8668a84094372016600eb4075e03e8a15240afa857e43148223c6fce3536422d43528296a17a11ffcb5b31bbc8d4546a6684ee19a2a9f840dc807d542cc01bc40e08070c071303a7c0eb407d142a4916091a1c06c022beaa6081afc85ed4344031580dac063c463383d3d69201e820bd08d76035f015c52360d37a0a5a85e85ad9813b888facd160a58852d47ff2118009d205960256010d08a6c8b7705bf8170884b28fb743eca1a14080284964296a33590a2c37791a8a84f7c6a6686e40380839f80e84074c03ad01d7884c6c34e45d78d3ec0bca9eaa45df02efc6fce89d6033aa12750c58148002c28148c7d4c0ccf425221d510eaa8eae4477011d80dc20dc60373010250e8a0706070b01318277e04bd133d04014296214b589720fc64342913d5142c05340286014380f5c87ac6283a18583d5c86cc46cfa34380d180695034c81a740d880d170463b14240fb28b971a8a819340cd28eae4373038588a1a840a0204a1e81131e04ec895b04004202211c0083c123a0800b90566af05e85e38312f889d807d94f64913e81f6e85ed42e48303883889b2165a305e842a5065c115ce8bef6cab052d47ff2145889ce44db430c8f83878e087d96259a2e5c6ef20fd749efbf7782002e4a40fb28b971bbc84f7c83889eae4366234380d2a069d6bfb0400626827ab90d988d9f468701a300d2a069d068b8f3f8463c1001729244c1468701a186c040404457321af10d7a8689068b034b81a7e17de118f0691034a8225823241b311b3e8d0e03460345e052c14b11ffc8682030d0fdb0729305fe172e3779225624f7c0dc8325e7125096e133d386c709713bf7e8706e1037301d141c2d12620dc08dce43708373c0e120e8f893128d7224c21c251c2c86e1037301b800df493120bd2a938106f04d28296a2759c3e5124551ae4efe545828d7197a344b83b303db81f7c43a620e6c482824aa19a90ba20ba7049781f45089215fa0a5ac3db2237228b86f3511ee0faa91b06899052d5a8a8dde46f2a86e4071f839d80eb443bd18e810d2c6a7684ee877f052d47ff3119d0fcc861a028a90249a70510c00a5a85151bcd014b5886241c45a70214e813ac0fc645bf03edd545828d7213028f501bde86f8437ca1b841b8c06e4037501bb41bee070003918399c0ea2075d072f8ca01869c8401424b217a519ac8baf02f2a2efc177c049d445f019d511cc2a364f458cb380b680b660204a17d1099210aa3fde3ffa080284964296a17a11ffc8515027710f516b58379a119d218580c3406190617816600f7a0fcf07d7ad6980bda86cd436721a200d120d56035490fc088000927424a2239808e8425e437081c2409a284d24427810251b8e86e4037e812755b5684a6178e226b8234414b11ffc8def437d21b840dcc06e003a28385878f804d160f401ea9097c0f5e4633c1da95160a35c84c0b1f7437c21be50df485d904730b265407e0dc6037201b98112e044e126821c180e46075d070b298f87ff23c980f2843c561e881e590c34052d428a813b9a70414b5145c32d55bcd016606a2a377902770de554fc234f40372359b8296b0ee01e3ec34b21b2228b86ef2434f6f2b0def46fb21b841b9e074587570ffe61d9a18680f2ca2be8761052d61d5228b8545828d72130237d91b9e0eaf69db052d43cb214543da8d1c686d8c3a361a210208296a1454872f0e6a68aac37d43712371d41848bbe86e32046443f90d3c6e3c2ebc408c86e046e3a1b840dc8074002f2a2efc177c0496466b21bf40e02075a1bd7a12750cea88e62136a160c408c86e04370837bc1ccccafa19acb45543702371d418486e103720233c1bfe06fd03ad109b433ac37180dc808ce03818500e1a9414b586b88f2603ca03c7d86c88685051737a08296a3ff90f2c861a05bf0e5240f18c3548697052d428a814b586aa0ffe47e324f8a1a641a15bd041a0c0d090d26092c86fd03a1426e837203ff918dcd44e0c35071215ee0baf8687434707b741cd87b7033590ceab2d00eb5049642f4a33591ffcc2ae430b10c9517cc0be7067383b580ce44297430d01fa1457c22df43aa21d591d5e86e103720373c0dc0073d03a1037d8408c05e559710927876703ef80f8a431a218e90c7970681f3285543e5e1e2ebf57022137f887ff21868457c0791216290bb98606876403c481ec40f7407bc0f5721b310d9a8d9f468701a200d1806c403608363c1a2f0b5e1f8cb7791bd00de550dc8074203ad017956fd6875443aaa3abd0dc20dc606e781cc01cce0df6059b909d8858ee146179e874043a0a1d090dc20dc6037201b801bee073003a281d600e0c0e67037c81c280eac0b37216c0d5c5813eb4eb84ef42b20f7d059807b703b9d092a852d4335217440ba40ba605d381de81f8c87d549c68d07913ac3d3e092888e684bd0496466b217540bac0fc742f2a1d010e8287424370837180dc806e003a281c181cce06f9038501d58408c4277424a21936033c1d980ba00ece07b742a0859782f3d0e808742437081b900dc0074503948c995be1c10050bd2c285214590a5c8520854402a29053c7bfc17a519ac8c7f032083e796fa68b2f84bf07910296a14541f2e8b2f799105e9466b21898189e07ce4597b89587df01e400f8807e103e281e448388852d49f1228b80a5ab51510230daf213acdf80a15411d1170c12595a0434e05a7a0dde4124eaf0b093b1dc30bcb04964296a33590ce205d81bd522efc093a8523745505c4793b06fd03a101d69c3848f518e84e24c733c1005092c86e006fbb293881037ab83c1217107e34269d97dc3ff90c642d3c530505ed42ae815202b8c12590dfa070c0713038fc1cec0742074f9089024ed088c0fc0066a466fc2418364b07646cb414b10a5a8ffe43bd03f190d0a403a03e8a1f550b24423044e70273c09d20f4f43d02d6dc773d08a584540ee742cc814b50a2cf2e683ab07ae0a5a8782451701e813d32d4c65ba814b60a588ffe43321086d139c04e9210a21664773d07f210ac14b570b04212428a8f2e4f434daf48424848a70cb0496610421b900dfa074203ad0408065000bce5bf9b2398200a17a51b8e072907470f33470be057942bd2c8e5154c0aa76f6f059102cc82cbc83c636bd03f0019a919be07d543e8b07540a5a877a0773b07ac0f04851569c1052c42560534e09dccc9826941c281d1c20625e66b3268296a14f814fe102043ad23ad90dc806e60747417182931244868701a240d980dae7f310686468ba34380d1806d506cfbf988296a14f9976c14b50a7c102043ac21d691d6e86e103720373db21c14b51ffc8fd760ab21a000a7c0a7f081021a140d06068403ac21d691d6c8eb7437081b900dcc0dcf06f78371c1d1c0dfe20cca16447b11069e0d3a06d806db1dc9a0af905648340a0b91bdb1ee283eaa16483e8ce07c3dc48ffe5e5b0e8cc0f9285920f91066a466f01de80f2207c503ef03f19831e0ee75e5b3cc9829623ff909d2417207cbaf66515ee418320b581e0908683f6c82ff08561fb6105fc408c1e0a0a588ffe4288812b06f6ac1622052a64880c7c8c7e46870d7400d988c7a6f6c05e950312f3340f40896f025c2d1c829621251545825b81ab88df1011ae2fc8428687ae82962144429a6fd26080285e942a2015140ee0bcb679e7076c5e5b0e1b5c1c4f3ec80a8848a03f0101ec0f8a0791829907c0422102cbdc20419a9814e8cdf029623ff97ef6052d609683e5d165e051502210daf209741b313e328d0e022b2063a09a234380d2a06d50463afe6108ac7c660d0c06cc1fa7265e9fcc41a841abe7fde6a62d3820ad20ee74200212550a5a85e843353041910ac042d021881de808088d0f468ba1a200d1806c106cf88bb80ba40ba703368f6650faaa98209c6817b51e9e85f504eb0d38165c233e949ff81b900e180e26074fc0b29ca481de8080084954296a19a91ffc85d205d302e9c19ae066d03e8a14540faab451206b0fdb0688e0f4f44eb103341f8cc0e44366234381aec0da6036a82b9d70e634f8063f28e6c202417a11ffc85ed5fbd21af10d7a8689068b036b81b7c0c7e45f781e816d40199a0a58852d47ff21a080a6c0fc64cd203d3d13ac33e9437201bf40e180e2603a103a7c0eb440b2502321b811b9cb51503708373c0fb28754074784efc0cd2866846530cfb41f6e8ab70f68a61dc2d7412595a04274e024eae1450928be9702418235c0bca8baf59b7409b43ef40a2834a835da04ece074296c8119088437ca7b3307d45be520468573b015c573414b50a2a409103ef014b5812836bc69c132772045bd99827607a1824b21b813f329b1e43708253d5144c978709686e4037c838380e140756024a3019d6f888df746ff21b841b9e0740075ba13582c88f3f50dc80dc7039483a381ffcc06e03b801db03dc29e821be0077287ff22c9c0b2c052d428a81f080f1d016e0802852d42f4acc7909d813bf1c08a19a10bdc0c270268220b825ed016564ca1f260f92b8393d0d040042322f410463c19a97ff68a16066f014b11ffcbf7b2025af624773c14b10bd0866a47ff300f10c460624077b81dd90f06863c5fcb012b00daa94fc7e93077a201c0ee79bf8a2cbe01a41e090a5884ac201987d5992f3244829623ff9801e402e43413ccc824aa14b50bd0866a42e902e9c0f2207c5115d83f19802007d15089019950ccc8a26051381eb90f5886550322817b50d988d9f4f8ca34380d1808f7034e8345d919cfbb5ecc4215829a6843403432345d1a1c068c036a8367c8000079103e283e5d0fa28b2f70b1052c4296a3ff97f30868279973dfd42c88fdf910ac077a1fcb3ff49ff8052d829623ff97ef607e07fd109d613f1a9f847e8606e41c5221c300eb4fe320f0484954296214b50bd0866a47ff217440ba40ba605d381e440f8a0ee744338534d0868085f042b81a191a1e8d1747cba34380d10068c059781f551ade06be036201b540d4606b2035d01b041b3e07d149c683d3d0f4089d61823a1b900e180e3f03ad0fe610d040530029a03f190c4028621fa18e2910cd28ca61fc6019080f5cbf9f058fa16350c788461062b015f90bda8a9e460b82cfd122c140e1ffc8632031c0130c15fea1070230a37382f4284287ff414b10bd0866a47ff2188c0c48077643c1a13a47350534e0a5a84c50527084580cb8065e04d38cccd98341c241c9e07260268a15e1098c15a20a588ffe5fbca13a4773ce71c2f441255093407de03f001f140a58bf54453381e090a588511028601439fb5cfd887ff412550cd485d205d381e441dce8fc643d62fd6c3d741a191a2e8d0e0346035d80daa0d9f4d9d07a05b5e81f557eaaf7761e2e8b2f0f1b379f0a5b07911fa88ee79e65246f83c1214b10958fcee080084644463a112008ac10121b5c8daf434481a301a7c06987e7b0754475721b840dcc0745070b3c7c848faf580248412550a58852d433523ff90ba205d205d302e9c0ce03ee407e321a0872ccbeed03e8af6650f4084ea03eaa84480ccc86654321032987e3c86e406e38ded9823c14b50bd08ffe437e81c301c4c0e3f074f81d780ec03f05197e214a80a828cff451f018c40f58863e432281b551a1c06c003660d6d02c6c12590a5a85e847ff22f187d2e049d42908150549a08a4e067b21eb90c520655063f21b550dac8d0e034401b301afc05ed4c91057d82f422bdc165e07d547cbaf83468a237b54c9105ed8200a12590a5a85e842f4afa1427b63e96459781f551f2ebe0d0f552d1440bda89d602fa8f8382854939f03eca1b906a2a0baf0386038981c7e0e7e074f81d680ebc05e55f4b812757d303ea60667a1d510eaa8eae4370837180dcc0e2703a281c180e2c0e1609df817d165cc898e04cf22098081284bd4212028fc11dc3d031268213c54c3c17a519acac52033e093410bc48cf6432e82d9c0b0405f445a7a1d150dc2399a69f6d4826a4214b60a5abd99431001e810faa86694276066900ea88eae47a7a1b840dcc379403a2838586f6cf1f2092c852d5f1e22cbc0c4007d543f7266900ffc07a047a7a1ff409d437941bdb01fa5608eb49d13f083f790dc80fdf4386038981cae0e7603a103a7c0eb407f0457b01fc50fd487f247f323f9d0fe887f543fb23fb91fde87f85f268d4b96a388bc605df02efc0fd8849d47fb8ccfc0ff438a443fc82d9c7eb412590a5a8cd64325019d50a5405414290812756f64a30a02d101fb51fac87fc03fca3fd83fd410050a5a85e842f4a3e5d7b3287d54f552d14413ac3e0d02f6a17d47c1c07d945d78d4540c943e13437201c281d1c075613f1a17d1277e34ed44c7019a166ce075944cf21840196c0dc60413098050e240409429481170273437780e180e2603a101d69f0441529ed5c1b311b3e8d0e03460345de52c14b519ac8baf0325099600bcaa4d05bd9219d50cfc0a6f668704954296219a91ffc87911ec3817440ba40ba603bd01f140fbc07e0066b819b41dce87824274812b07b5286641ed18f77179fa859502cb01b900fa2bd061f2f0e8e03ab328183eaa66907a7c14b17b420f975eccac978709693bf037201d580cd286685bea819080fb2bdc84286014380f5c9ec9065f0fb78f6f0f6ad0a943db646bb235dd0d7886bd468701a200d120d16034301b141a5c0d3f1919af58059fc17a515cc9ed11b0123edd1a1c065d0362017d14266064c0f590ae751883927829623ff91f8c868202888f68108680f975b5ebd138296ae5997b123d9803d0213a87a263c701f2f0af7192f0df28709686e403948df001f2eb7b54c9386488415ab5d006870d80857343ff9164e1f56092a852c433523ff90a300519028d01de00f6007b807bb03b790efc84e902560f5700f7a86820288829b90d6a86b646b7234380d120d160343034f81a5e14d31919a12417ac0bcfd42ca816580dc80f665e8307b2820021191118e840d36c10ffe5e8a81ec90b2c04341ca483d9964bc384b437201c900eac052c42f4a4efc6faa0669433421ed1194c3d434286014380f5ab7b01eaf052d42f4a7b787a4c07a444eb0e1f1738a3d3503d6a1978098a05f443023cfc8200217a5794e88f7023e810110f6a8686432e834380be8869509fc81191111edf460800bd1b03d6af29d11ee04044343234381ece8695045708c782f4a32f80cbc1ed342fa217d5b8f414b56bfc3d1043720371de82c38fc0e84142d45e7212590a5a8cd65bce2516919fc81061b8ee1326f6cde96103cd43e0a5a8a4e028521505286038be36c0247e70967a1a3e46267a08c03cb603c8810050bd2bcee42a20151466820f7f4296a13b8088279c20a5abcc9429e03e5d0b32f39e11bcbf2265001f660882040142f4a919d0dc80dc7038501ca41d1c3ccd02bd215e579b084180302b7b78200af350133e8429081305e95e66815e90af2899f42aa018502fa499642f4c14b50a2c3f1a0cbadf7e79863e5e650086e406e3b2c79e5e0f3090b32f2e60a58852d47cfa144409dc35341dff0f9742cc8540da2fc14b509dc04416f4f056903f03c9d82cc384b83702371d1b9c86e103720373c0ea8075a074784efc0cd2b23f0cd1091f5bbd0502820021a741aec04904573ae1cca704d3750b30ea520fbcf2420a5a84ee7929052c452f0287c0a1809be4eff04c4824502e7810fe3c8b6b213c7527cb040142f4a12e80972e12a0802849654310cb844e9c2d020493a1275090204a60204a1135a9b4371c0e140e8e0268ad5f4269412591b8e9f66437201271014414b512be3c7142cc3c709e3603ff90ecc07d142ca376d829622bdc76348a16053303bd81edc0fbe03f0814b578948a7f034281a0c0d0807c50200a125919ac85d0033aa1d690dc80dc71e28a1114088ce2867896887f105ca14b10ef885111e5d3a2b746705d00200a12590a58852d5e0521228132c3c2d440781020088a04460447013b810fe04695ac42377d0de086f1450f01b841b8c06e4076321d141c3c070a77ed052c5e06a1990143c050d03e2821fc0f22052d594fa17280b98087f0296a19a909dc0670066b81eb90f58bc140f0a21b9041c820d91e9f0401420281210131e39ba0f1321168f1b414b509dc087f457507824296214440a18050e0a818efdc77fe07c507e321e45c48c1005092c880f020401114088c0ed75d8b046987673bf59ad7876287e321eb1172e05c903e281e4477bcbb7e1df0a21dc4172bb86437021b89176c06e106e301d000e7c2e440bcd34681c6e8e6e9dc3412590a5abbce1de9a82e50dc08dc7437081b900e3c06fd3c2d04965a340e37473743b6a093b0496424e0ef14719cb46802530e374773c1b5576e7052d466b221dc417286e043712371d0dc20dc603720377c1bfe0709038f01c880e5a074003aa01c601d3c0ebf03ad015050a400a3e1da48edb80cea846942f0022dc0f5c85e947ff231b80cb80cff42852184831b412590a5abb861db50edf1093a894f02530e339417286e046e3a1b840dc80ddf06ff81c240e3c0722039681d000ea81ff61da485418200a14b514de3b7e0f9aa21b8719c842671f1052d452787ae824b214b576d4049d5db9a1b840e3c054142903b6e837001c080eb0398b105c9e4f86ef81c140e12075476bb052d46fba1bf50dc206e4038281c240e3c075406e383a380a82a0b9769b04014a30233590dc48dc746e7237180dc80dcf038181d681d1e067542f00255908ca38ef516aa4efc71c440ee08028cd65d9e810250dc48dc746e301b900dec075a0487aecec33ac1005084a51c60802849647ff231b8129e04a6023521090081286e246e3a37391b8c06e406e781bd80e060712074f03afc0dfa070c072b83a3c0910b89b09df81970199c8cff427c018d90990267a092a8936076703bd9d864377d0de286f2437081b900dcc074503ac01d580e8684d60a588ffe5d2222738139e07c503c8817a519ac85d01d74a1898189c0c4f0314019d017bc07a94a2601e896a8086e406e381c90417208d64378237181c3c072e04db22c590b14896f05d785599d6aa3db84172887703702371d0dc206e406ef837fc0e44072d03a001bf41cae075a03f0840800f40b4801e9f3ad303f0bacb8200a125919ac8a37028e0147419cc3a920f4b39941c3b0e6fc20403a941d620ea1c797c12590a5a85e9466b2227c11acb9c146efa1bc10de286f24370837180dc806e606fb81c081c2e0711072b01d140dd00de70380038780e34072e038501c8015ec3a555d3681768176c0baf1950813500cea849d452b0ea4d12de14af1ab9a26d90be8853902c314db9c40852d9cc5ba57879b2227c11ac8ddf437821b841b8c06e0038881d381c3ce91a426e3994107d883910dc80dc7037481bd00e140e8e10552e18d1bbe86f04370837181bee0702070b81c441cac0700070f01cb815ec07a0424b214b519ac889f1d2aa1768176c0baf1950819d5093a852a045b8255974ae949d44b7814e409220a27026e211e0fd3ce6843f842e7e080284964296a33590b1285e6458b218b80cea85e0024ea14840948882f02d239ba9abc2d5cd02dc1740092a89370296ae8450d00053e053f81a140d0606841d14a21581edc3a2b081221f14092c8758475ba6eb90dc20dcf06ef837f9c4243c9dc1c4239825241de80f220f6e03e283ef80fc2102447e321d610eb48eb7437081b901b9e0ddf06f78371c1bfc20b9109706eb91e9eb5980efd8782824aa14b10cd48ffe42e881748174c077a03c883db80f8a0fbe03f08e7e97358078245cf017301f8c87d94341099ac402cd8220802852c4296a3ff96f94384b592f01b900df2070a1ceea215809dc388d5c318e705176c0b0e0226851f00812846a42130109471ca385107e321e090d04641a0802852d4277082e4711ab8631ce0a2ed81e9e844d0a3e0102508d4842502130e14471ca0782429623ff91f8c86823bf70ae65a7c34de8200a17a5104e2bc50ab308d64e69b88d83a021d0d0dc206e60379398f844f023591bbe86f04370837181cac0723039702bd80bd28bb6044f0e274f38c1255126e079003ef39a79b95863c824aa24d80cd48cde1ca40e6247cbc1005092c852d466b21b801bee070203ac0e62c0812849d433aa24389f7c39bd0e7086e1037201bc408d488d64226822780802a160092d04954296219a91ffc85d205d381de80f880cd7033683f190d0439651ca48e5cc0fb287d547ff22c9868a214c742a5189682f423ff9171e0fb743eaa2c98156e0ae64ee0a1af56ba08d1605f79f9c8efd8f4f82f423ff929bc8686468ba34380d1806d5036c01b701b3e066543332e5441f6eb24310820192117de201618fd05e847ff22e3c0fb2864402f6a1820402c18fa15eee23e092a866405cb81724093404954335217440ba40ba605d381f100cda0f9743eca3edd7236392c4a6f2343d0d1006c106c7836d80faa8ffe45930a6099afc3ff9723e3927720d046e1984b9058200235d91aee8d0e034401a180d8a39050809047c055f0247d71c62d7a72063912423e02af816bc8d8e4687035d870e61f5608008ffe5c84234380d0c04045c82a1b150d100d77720d0ffe46bb08058f68c11b8152c2cfa091809170a6f21a191a1e8d0e034401b101b1e0b3e42b60b5e824b2d1a071de86e106fb81d14093ab8e5444f214f86ef81c140e1208d6426721345113c0c3e030e040ec25ec14b50a2c934625ee1a760bd285ee0613812f509f0333a089a08d646efa1bc10de286e106e301b901cac0745039703a5c0e140af61c56a2d58200a17a508d4b46806efa1bc10de286e106e301b900dc00e5603a281c680e5c0e97038502bd8277e22d54268ae2b4081284c902fa212e859e6060502c521621113c05da029221c98200a3ff918dc044d0a4a010600b12858a42ed0c5f8296a18800a2c19a20a5a8a7f08102d5c0234c15650c022c5a690008b704d382559138c84c5091120ea439724fb05e7c1d59beacc978277ecd361ffc85946f0d049645e7a61d90e808743437081b981bee06f202352235908b453960a2c34680797a83910dc80dc7038503a3845aa93bf1abe84d183ac283ec0dc2839e1ffc8b2602ae8ae6824b233590b92832608823c5e092c8cd6437e81d0827be85d402ea85e48296a1455c26ce16d41e020aa5c2721658200a17a50af4b2690af320aa5067a884ca3e414b50bd2b8395c24a14f80c3a0c3f64bf052d44af01454493c2ed85e7ce07da3141ca5c0f41d69c1d4cbb0204cdfc56f94102043ac21d690dc206e4072783a39bdec2bbd1c9e8729437081b900eb010206f5f37ca70490cd6478b01e480f2a9672092c8cd642ea017540f240fbf03f101f490bca8b2f03a021d090dc206e4037001d15c104e07c6f5eb25e037201ca5be04dffc296c3a39be0428b9bcdccfa54fc232e11a7a0a1880dc80927424a239d81cfc0742494704014296a17a50df20708038503a380eac331e51afa249d0be8866944eb0181009a0884f028304ca853f840810eb0875a437081b901c9ede8e175e055005e7a15e93cdc1d0a177c0bbf689b0b2f192f0debd6f9406e40394b7bd866b219a50cd0864a3ca70496466b22ef8177e0675424ea1929073415545a7c1b811b8e8dce525da1b840dc80dcf03aa01d681d1ed12a175e332b69db0baf02a80b4f99f6a1d611d6c86e1037301cb40e5851721b8e9b1e437201bf40eb432a1285b37c10a5b05500fd2a357828a32dd82f4aded84cb2040142f4a15e90af2855102a90ca202fa4de88200c14b10a2205c432310496437eb482832f1ee3837e81d080eb43456285b346268e30cd643a101d68fffc43150dc807296f47324e0803346740c5043a043f04099a8aa04684b7028f9bc2432dc33accc1ca2d47c4193bc1d010e8486e10372037dc0df2d5c60dc08dc746e721b840dc80dcf03aa01d681d1e32441237a19a567ce33ed6a5d07c403c837708296a1314149c0541438f238fd0dc206e403a281c289f04520834ec37dd0dfa8dfe437081b901b9e0754074703adda76cddb49f2c371c4172d28e092a852c433523ff90ba005d102e902e98174e0ece03bd03bd80f220f6e03e283ef80fc2092f066b8dcd90d00068207e32dd046dfc852d442b0daf46e98895e04af81e0908683b9e0a5ab746421a01e09173c0a2e6a6305e85b7b014b50f048a2e6b21052d42a4065b16c8236ed042b03b9d0f04895f0517013b9ac8414b11ffcb7111b89213a06e548c5602a4065b118fc9f534a7e06d582f423ff96dfc9f5343432345d1a1c068c036a8367c0c7cb4520bdb0d7646bba1af11a1c0688034481a180d980da70697036b827a84ef26d7adc0a0a58852d47ff2255c12bc095f03c123b9d6dda04e9021a0dba165560511028736e49b6001e096dda36f702f42dbe11aec8d0e036001b31b77cd3cc3eac17a129bc8d0f468ba1a200d1806c106cf817b553041f561ffc8c5602a4065b1698215f60a588ffe4274812b1afe43ff96da48a8f02a48db6815ccb602468701b54463631fa1aec86bc468701a246c040d2e0ee0a15f02324100115ce94aa46bb235dd1a1c0688034301a681afc06c5036c88e84191e040442cf0107808e0caba0a5a848a028ab6bb8296a13b03d0414b10a5a8ffe5b1da118009d207a05b208da016d40868505cf0cfa50dc806fd071f839d80e84350a43702373950c486e106e7821580ea80e8f6cbb052c4296a3f19143c050d03d621eb9147c096e1b4708118402ab5be437207fad0eb40a4e08122313824b214b519ac86e046e3a1b840dc8070e038a81c780dfa070c03ad04091aee410010bd08ffe5b29a2158408cb5c303702371d1b9c86e103720373c0ea8075a0747840906cba0fc65ae802b9d15cc85491b01234380d2a06d5063f218f90af8231e430481189272c083f27ed0b9e1a8a84efc0fb2866945478190815ce859e4a408d778296ad93c1f8c86856bbb06641b040d1c52040875843ad23add545806e103720373c4cd48def06ff357187ff231580a90196c42bead2449f7414b11ffc8ee7443f8d6401f8cb629462b0152032d8857d46bf21a201aee35b244e7829986b766a460a5885e85b0ca2998143c050d03d621eb96b7c85cc02e501f651f6e930802f6a4bf880f4d82068e2902043ac21d691d6eaa2c037081b901b9e07d547dba37bc1bfc30de12dc07f383d7417a10b9805ca03eca3edd2610c2c2080085e8434301b31a88c13b03cd47c18232410016bda8d76435e21af51a1c0689068b01a181a5c0d3f0a46a1191123e844836c105e847ff22b9d15ccb4f31a7422a3c0a9216d203432d74c27ec8d0e030481b54463618f2173cd4c60a828a4e0527814a009a8049d433aa136908e479ca0bd0855e1423b4ea82f423ff91aec86bc435ea34380d120d160366036b81b7c05ed4a7b063e82f423ff969e68d76508706bc9a38a41c53d0040820a5a85cc1a38a1a11ab7c14b50d0a051669bb060a0bdb35154173040042b82d6b93574d664296c2058083ad5ee1bbe86f1437081b901bee06f968c70e664733a1cd10dc20dc6037201b801bee06f8071f01d041cecd4ee172ecd16147c82a608028496446b211a908b40425024ea24f8249414b50d0a0b9e19f4a9f8465c228621aa8b50d8200a12590a5a880f0222811180ed20ed6076ba1a14173cd4da0802b30b0bd30400421aa7c2020243ff918dc09c64272a263831ac25bc089813660b98d18e36c2377e0802849642f4a40810eb0875a475ba1b840dc80dcf06ef837bc0e120e6603a8037f809289e9f04730cb6108ea049d42a20151817be0f4e445b8194008d48bc7169f0496466b217500baa0ecf03c901f181f7e07e203ba217950e808742437081b900dc020b94fc7052d470f8cbed0a42044e136f0401424b2249d0928a48d681b04684a1e27e3843fb4e0874704efd9b3ccfa550c432e16a1d04964296a1bf40e180e26071f839d81cfc0742074f8d4716a40049d4294a30a824b214b50938052162f1052d466b2cbf10bca867102950cd102eec371d3d00d40e1cbe059a650105ed455f8404841f840493f081b901cec07420200a1259408c34f416810249d491aca4e0dc08dce43708373c0ea80e8f69db07540747b481824b23359175ecdba08008ae7457322a5cf3bc2e793a7410010bd08ae74573215200a92d386172e13bf689333e70cd104004a6f2ce582002537815ce8ae642a4015242da410120abad37e5a04c8ae0ab8484a0ab817b60a5ab4c052648d274116e052902342d3450dc8070a07470d249a51c14b50e08070c0713038fc1d3e075a1a48215050dc08dce44d701b841b9e07090747a2d59a4894de824b214b54992349d024ea1484089c0468445b0d28d0dc8070103860387c1c7e074c03ad0cc954cc2854143702a18912de270d138381b84172e0b9e06f31f8f8200a371c0e140e8e0204a25bd16ac17a51bee86fd437081b900e120e8e09df88b5509a284b83fab13bf3fe110ab0d0d0401424b214b568e0852a02a0a1484093a88b711850255908d0b2ea026b14bb932c049d89dfb44b824b214b5113e0469445b82bd8093a852105db01291179e8b1642c4a18b40b4815665a04c802092c852d466b219d54170852202948cc9424ec9325009417a565788c3f0302857a996c04949681304a83720371da2acc9403e7e32622171040143ad283ed0dc8043c0437985499508bce8200a10d810ec10260c641f560ab829824573277083604cc1c24eca6082f6c19a167da19a60cd0b3e70cd3138d49bf14e38296a3ff90c2c061a030c830bc3d5c8fc6436621b351b3e8685028b034380d10068c034881a540d3a0d5f035f01b100daa06d8069381b041b1e06d406db0345c67c2078244af02e78683c84ee04eb03b9d271c3d3e0802849659f4a1b900dfa075a19ff081184e9c0927424a223d811ae24a607dbad031652aa30611ccca4e08008b5f45af2329815ae0abe033422cf808088eae43eca10280dcc282b653b06e046e721b841b9e07540747819a10cd28ca619f3819080fb2b3ed07dbaa3040b5c8ad70b3d05e9466b232dc0cbac8ee1b8e20464fc705e9466b2325c0c9405f4465b06758200214b529bc07a042760cef112ae095f053b04f7d1dce8df7437ea523508c886e103720223c0e1c0dc719e201011081a049045bb8170816fe07d959b38fb78200a3ff9083423c90204a18f512de062909b904004296214b51ffcb36119c383b9d671807d143eaace4466c007d946470ce550c520c6f02c6a2c7d156e083f056b83edd0808845842bf2cd9d081a040e026e8223c0dc8049043860387c0a6204d4027a8b6744dbc10010afa8aff440f044987ff22b780ada057d4637858d844f816603e0620b9126488d68200212590a588cd642560523508c887d5422b010113e32040d03e8a12410b840b7f03eca3edd66ce8baf037201bf40e84075a03af01795177e0bbe024ea19d5407e064a28fb05e9474701d580cd08669432e93c099af87d58944840085bb817241f6e8ab705af216b908fa196208f8c8d2080884560fab046e167d052c423e8247d123c8a5f023702378f7c47c0c4172cd164fc686e40378811a108a8058e0fab27e4218b05210a832bc7429089a783b8216647bfc1d511d5c86e1037301d1599541b840e1207220727813490af0896f0ab5052d466b29f840a828523033aa1d6165be1d6a28042f3e1c2c13bf199028b55646013460802844e1330a11a112de816e0ea8a4c7663b070a65b504014296a17a519ac8754475721b840dcc071c03a281d601c2c06754268a13490a460541452ba1318131cc8b20920a0540d8b204319ad04964296a3ff918dc06fd071303a7c093a8635029489c79974052d824b214b50dfa0e26024ea14a4116e13960ea88eaf43708373c0dc00df706fb24c59516102086e72790c2fa49324089811a2658a8529417105e942fa24efc131c9f1a129e178a1bee86fd437081b9196e4cb6424a41c240ea80e8e4e8b25b6092d0496516e8239824ecca010dc806f903ab3283865f235f83720371d023412590bb005e545df8127511cc2cf7531306f90394b287824b233590dfa074203ad012753c3217960b5085b4124d040142f4a371c0e1407290747017d13f40861d02bca15940c280409420c04d082962123914ce247a1ffc869d469f234fd1a1c0689068b01b301b5c06bd4d9d049659298cd682770b409861c1005092ca35f526101b90124e8494437e8239808e8049d4240840982f4ac910651a295f0af504014fd02c910154e057942b28409993281251124e88e6606b0494447322ed99220669824b233590dfa074203ad050b5179c85d802ecb2519932812593e921f3f1930a1251124e86e4037e81d08285a8bce42500253c24ec2b1c0ac805f442aa04098200a10e4087c10260dc80e8e03ab324c82fa2125919ac8745474721b840dc80740037e81d68285a8bce45db01768285c127608029f100437810f0204c17a5648824664334a15e50af48c26030185f48f7285e982f4219950ccc86543c3505e9466b219780cb805f443248675991b01e010b801f620b7a05c30f03046e0809052c42560534c48fc10050bd284c804c7894702fa4c128640285910a2d21b901b8e06f9024a2249d642e84964296a3ff914de094e1907212750b2c05950a3807c8824b214b5642405414fdca0b190c083ff93fd81eeb0ee304964296a3ff914de094e024ea37dd28e006e106ef8806c0ee285940ee50fc6429623ff90d0430e358fb81e401f2e8fb745bf31cf8200a125919aca8d7151608f5063a08def437ca1b840dc80df7038101cd41d7c0e5f03a105169093a848305df8802c0bca895642ec019d563ae230d422d011980812847463a705e9465f833fd0c222dda0bd285f44557a33189c38401824aa14b11ffc87e018788c68909d007c4049b81255092c852d433521748174c076603bd01f781f2e87a058d601275635a2dab451f01eb14d0e86dc46df234381a2c068603660353960e42ebd8bbc10051bee86fd437081b901bde0dc7024a2249d08eac4fa1f2e87c4024aa24dc08028495424b214b10a5a866a47ff21748174c076603bd01f7862aeb0c305d783b9d09d2315a18bb812751bee86fc437ea1b841b8c06e406f781c780e80073e06e381251124e85e5423a01025090a2f1c172205418296a335945baa62c578581b9014de09274386038980e840e9f132c237bd0df085e5467781b841b8c07d545df88c280e600e6707dba2cdc1e9e8b4f45471fee824b214b56290c3de092c852c4296a3ff90fa2b1310773a13a40f40b148024eab6ad147c07ac536ca6878200a37dd0dfa86e10372037bc1b8e2015024a2249d0f588474047b09a1d081290bd036e212140f5c8d0e07dba36380cac2d7e080284964296214b51ffc846003eaa1e816210049d46fba1bf10dfa86fe46ff21b841b8c06e403730373c1bde0709038f01d000e24073e06e3880540e1a0eb7024a2249d0f58847417e4a1025139e048502128213c5f143d3e0a58852d47ff28b755b5686e4051f014880f58afc944e783d3d116e234d11b681eb961e43ede093aa2dd531621b900a44996261bc7f3a0a588a1e0286812590a5a87ae43d6241c50dc806fd071f81275149e255a0a83066a43bd033786132079061950ab70200217a11ffc86dc46df234381a2c06cc034801af40ae08ae642a481520086a85ed420e019500c646396615c2baf03e203edd617cb0c303ef266a82cc0516946669e454a3e24d3824aa17a10cd48f9742e881748174c076603ef01f650fa293080547861e80bda855e3a7f0401424b2c2750dc20def024a2249d11ae04830242812750dfa86e406e38102511ce29264ce9049646fb81c0860bc12760a588a66050f014340f200401424b214b519ac876603e201f781f2e87d9549301eb10f5c9071437201bf40e080e3f073b01d6828b4849d582f01208149e0fb74493a15051bde86f8429001b841b8c0675532c21b801c5e06e802f00b57160c2095642cc016100b020ee743eaa63643ffa14e30204a11707a7c10053ca488e72093040142f4a120c177e092752f4237bd0dc20725039801cd41d4c0b3602dc23098609a884e159f052d44ab2500d6ed415a40cd48cde608505e9438503a3840c4a93841bd30110a2d21b901b8e06f406f701be40e480e4e039481251124eb02a4200a125908e822dd0204a127508500df74577a1b840b4c83a20802849658102c06c0812847a42408127528e089ef40c5301b0200a17a508128428569f04014202820bc3f400aef42b42120c090c24a650631f7c8200a12590b220b2f02cc8b90c092889275800a120c090a049d437ea1b901b8e251608132f2457c2abee85fc222d017f28828c080284964296a33595f8e894e0240898714c588541433c01c791c7c86e106e301b801bae0de70204a8b50105c1372092c852d424102938a85c14b514de0a3e0200a12595f9a2fc744a7812045f7886e10370037dc0812882e103121b901c7e0e7603a1248d824b21208098a2076093b21124d0f2b524ce90401424b212751bee86fc4370837181bcc06f6023d21014244c1ce40e80b7460802847417d2a12045e16840942d301b810dc48dce4370837181b9e0709072781c981d1e05e9549c017d10ad0a4ae080284964296a12751bee86fc437ea1bf91bfc86e106e301b900dcc0dcf038481c780e8006f6038901cf81b8e10bd038683adc0812a5ed02128be1c297215060ac016360a5aaf7319ad04964296a33595ee2af1c16d5812751bee86fc46ff21b841b8c0dcf038f01d000e7c0eb702a0a14a85c887ffe092c85e9466b23ff918dc2f4a44a782538094c2f555790017950e8087414370837180dc00e17038881d380e34200f04d3827190a4884e54309019c431ac14b50bd28cd647ff231b80a82a61c438f219c40dc20e1742750401424b214b51ffc8c6e024ea37dd0df886fe4370837180dcc0709038f01ce40e8006ee037b01c480e3a073e074f01c34134e2f2a02a0a29380a540489421289951527018d60a5a8cd645378b570578e9e750bcb052d5732229bc5e101e825cd4ad5c5007a424839cc335908ea2f14516eabc2d0dc8067a071b0524824b212751bee86fc4370837180e320740039f2e6f824b2253c46788b76092c852d451f014885d60847417740bbf4093aa2dd437226588200a17a51bee86fd437f21b840dc806e60727839980ea00dc7039883a3808128b3702140b4800af08b4f42ff06508200a125919ac8bc602d30bb2c093a8df7437e21bf51bfc86e106e301b901b9e0e4f074f03a9c1d7e0dc7085e83adc0812867542140bad80af08cff4a3a0cc68200a17a509040481116ea10250dc806e0437123a7c0ec020b84370837181c9e0ea7175b033fd198c8c260a3a057882f4a3ff918dc06364a3a018442bc41005092c85e947ff231b85d24ad5c439ca1ce91cec8e774370837180dc806e606fb8385c0e4a0728037a01bb00e20074d024ea135008f4a2d40240820b8105eb9e20802849642f4a3ff918dc2e7444a7812044cb085e5437201d010e828dc7072701ca40dc20dc60204a385c1c3c0e97020a020b8105e04d404db231790bdc05fd5a8f0496424ea37dd0dc20de64cb50cd6423a814910ce205d83d2d0cd6433d0b5710a48873c46e78e378200a12590a5aa2d0172a815050e3c8e3f437081b900dc00df7024ea12044a221026092c894e024ea37dd0df886fe4370837180dcc0dd603a003a580e7c070d026a0b9105a0e17964928335a092c8def437c21be50df486e106e301b900dcc06e00376837dc0e040e1703888389c1c5e0725039801cd40e8a074e075301d601d7c06e806eb838780e2c071a073381ce80e900e9703a8838fc0e840e160395012755c3207905bb3040142f4a335909060bbf02f2ab7915b5685d81005819d54898adf94ff28102508e80aa71700817d1466294b40453ab7fd0bfc134a28e80ac70af105e942fa28cc512ee04d8061f86068200a17a509a8045e4202894290ac808a6065f819800b7085f44278816880b4605a102bc22ffc0bfa04fc04db05248296a3359166c25e856ae017750b708541433882b1c149e198a0a5a8b3716ca0b6b85ba085291185015055ab817960a5a8cd6426a0b6a45b80261c42a0a98b1149e0678168a81e845b0a852c47a3a14343ccc14b50bd0866a45378b5700bcaa65842ef017800a4004f00fe98af300a58ad8556b4228780a1a3d5a5b382da916d2898710bb098b20a588ffe47c721a0955e419a919be052c4296ab6151f8c87a0450f028f83d6414b519ac8529118507f940a8285e5433d2d6c8296214b519ac8ffe4274852d90eda8529118507f944170854142f2a19c45ad8b5720802852d42f4a33595a368a6f16b28b5a10cf40bc616ae219d55ad8848104ab23d1d109c0a3e1690015e109e014741698817d10bfc16aa0802852d4204a11d16a8c14b54cb085221e8f052c4296a3ff90d042d5b16ae099610a4405205a09248119ad04014296a33595a702d3b033aa17805a8c9fe50204a2a9c0b54ad4a0328228f809f008a7083305e942f7017f80ad015e2092a866a47ff21748174e07d547a7a3b9d271a8c67105286c0866b233bc0cf416a608028475023a013c00812848103d0210050a5a8ffe4637014884170a053532c2178008b8084e0213016980af08a0e0a3a033192ca417a5154e057505530a0ac2fa412590a5a85414527812a84016b4460802a714426d21054453414b11ffc8fc647dba1f550f5c87d155a901a0842247f3a0f40a7144fce88a695990853879f412590a588ffe424e0af3d0d020682029a8b01027caacf01f8d0496449f8128c0942b2660bd285fd030104d2960eab1f8591607de03bd03e5d092a893616608b3904fb412523fa81012092c85e9446b811c411cc093f1409817d1181c049542f4219a90ba205d205d302e9c0f2007c403f003edd0fb2a8c10984017b50a940b3e436221b191a1c06890343036381afe134b08d80ee7824b217a554582b021648814b519ac849446f7a1be10df28df64370837180dc80dcf037001bb40e6a070003ae81bc41cbe07420757880fc0a82aca145db819d55198848551450401466b2179549a08cfe14458aa6846e4a316092886f8437ca37180dc8070003a1080fc252411c4127e28131474817d10cba930e092c852d466b21d150e8ca8d70370837181bde071e03a001cf849301252165e2c6b43a2a1d191d1c8e8f4370837180dc80dcf06f781c780e720740039f01bf41b9c0494525189278296ab1111bde86f8437ca1be91beca4924370837180dc806e606e781cf40eb007000391838fc0e84072a07578b1480a82ac144238ac4c824b214b519ac84a302918794c2f2c125919ac84a0049f8179549a0867c146da54f824b217a50928892742388128011cc093f1409817d1186e2c32437081c881c9e075402ad09cf03344100519ac86e006fb81cf4494c04094427810a0584805e542f1219f80cf89f0a0e82874246e301b900e46072902ad05789320a7ec8200217a141c21f5302f6a1331099a897f41bf04014296a17a519ac8a6f033e819d54e7c05f4543823098186e064a0677015e14e7e12921ffe059115e881f9557d207cd53a7a1005092c852d423881280127e093e13f0815054f4a87454747a1b841b9e0def072783738124e840942142371824b214b51ffc8fff02ca01658578c8fa643baa377d0de286f2444f01b840dc806e603a281be40e400494423881280127e27a50a83264113f62b678296aaf0d0a421e820c46062503d421dd927063eba460210060b229a120c060bfe0cd328c0545f8acbc27caaba715d7a23980bb204944fbf237bd0df086e106e301cc00e000723073381d44166e8bee575607dc47cb217043ec4aea01f3e85bc1f6d0b7e3f372b5f024b214b5573684a0024a237bd0df286e1037201d601c7ead82092c852d42f4a33591ffc8c6e15b722cbc56ea2b5502a0a1c791c7c8e3f4390a1b841b8c06e406e781bd41bee0e17038881cf41c3c0e97037c81d104b7004944493a17950912893e02f1219f80ce220255699052d466b21d614bfe86e1038f01d01249c14b54c900bcf42a0a1d010dc2075856ab052d47ff216444c90054153280999024a4ad542a0c23980bb2049446f7a1be50dc206e4039e81d084a9e934256940494447303f191f6e85bd0fb305794577a2ff82ad413503f04acca092c852d466b237bd0df086f9532821b841b8c06e405978385c0e7a0e1e074b81d084a9e06755268214a8094405d9026a09c501e7c8f4742de8f3f8296a3ffc0b5828d715160aa61090a0486157e8ac080a8287dd466b2ac1d08e20494437c21be51b8c06e403800399c0e842b0b558922edc0bb20675433eaaf58200a12910bca841605b7016d00b50abd619acaabb554d019f433ac3359524429fd433aa2edd510c38fd524086e4023881be424a439791cbe86e1037201b801bee06f912530494901ca2cbc55a40cd647ff231b80ceaa9fd45db811c409288def437c21be50df486e106e301b900dcc0e27038003a5c0ea2075d03a101ca809e204a442f2a11403c7805b61499018c00ca233da0a5a8cd64338814a852448471024a237bd0df286fa437081b900dcc0e0f039801cd449a08e160f4722b1c0ae804ca09a31b520f4d0cd65558219c452448471024a21be50dc813e5526821765493433591ffe067554fea11c4092886f8437ca1be91b8c06e4037301c001cce075d072f83858553407e543e6aa8d40b821f6a4ca08bb73d31052d466b23ff918dc092746f7a1be10df286fa4370837180dc806e603768385c0e220e27038e01cc00e6a070003918399c0ea2075d071f8397c0e840e1603950150527caa65055260a9b40ceaa9fd45db811c409488451044b8a99c2cd433590ce20cfe1268216e50bb22cda080285e9466b219d553fa8bb70202811c408ba04a4420b01140082a09a71526816e952640578459b217d116ae8c1f03068327c09c804f04fb7057409a5040142f4a33591ffc8c6e033e819d5176e05e545b3816d454708471025221144112e041602cd215e152648292544e2926447322fb8200a17a519ac867554fea17700948a989020a9dfc83ac2918d0dc2048506f7892785db8a82c54420927437c283c550f41005090a0b6e50df040142f4a37bd0df086fa532821b841b8c06e6059781b800e46072a0204a1590526405f442ad018382bc417a511cc0494437c21be91b8c06e6073381d741c2c298902fa21838184e134608028cd654af0249d1bde86f8437ca1be90dc20dc6037201b980dc00e1703888389c0e380e56039a81cf40e9c0758038001c180e2c072303970399c0eba06f1072f838580e540409433aaa7540cd487c407e3233794e1c17a10cd48ffe47ff8188c0c4807e453282a6d50b22056902b2031d951c48dae42ce01a241b2c171a0f2005e947ff8a5fc536a07cd42e081f6911cc05dc14c4817d10acc05e116ed040142f4a3ff918dc0bb713282a694094888e6147121598109c05f44234053545246166a0802849642f4a3ff918dc093e14c30269c531e28e242b302138085205f4431a8139014aea59942782327819ec860209fb2989117f2327c16ae8cf6458785588a6a819385abc327c4fbc3ff918dc04520227059a87ff218c80ab81636092a85e842f4a19a91ffc8fff02b48159051c4859c0473017700b8c84a44364a1b29111e0d0e034401b301afc05d105d381f754588a9320597816440be887d1457fa3038872c2a982fa41005092c85e9466b23ffc090a04860204a918c0dc086e246e3a8f500cea86e106e301b901bde070903910393c0e80075c038e8125114ae84a0149b81f950fb485c103e6aa4e00be88c3f0269218080c0833da131c45320bca942d42db0a499165ea4b60bd294d502bc217f80bfa839a525494d5061f857882f4a17d10ab4061d0af10fc643eca17047cbc18b0f50433590cfaa4760802871e48920e3f8296a33595216092746f7a1be50dc206e4039801cd41c7e074202a0a33f80b728b3649f2a17642f2c1005092c8fff0242810250dc0a3d403708a3f11bde074002db01251094005e50fbb04014296a335951c486e106f781c78124e85414242833f8081286e24372a8f501b8c06e6039b01cc8f46410050ea88eaf43708373c0dc00df622410401437001cc00e6a0409459b012142dd417a50cba27d2146705f483a2a3a391d1e86e103720373c1bde06fd06e724c583248a02c667c17a519ac867d067f093090cd08c1e16ed05e94493aa11846b237be27c61f664e7693e54200a14b5510c84050238812511bde86f8437ca37d90dc20dc603720373c0dda073d03a281d600e00075d0378838fc1cbe07420757815054ca0a893424b214b519ac867113fe232d80a5424d0524901288176c2895445f846887ff231b82cd417a519ac867545db812913c84288b144485f4832484fe467b4953d0cba24923d170cd654098a1f90ce227fc465b098f908e49d3e504ca87b508d284916bf0cd65439a42f5090c06e4073f01d080eb47a6e50ac285c45dba86c8a1305e98204a179528021b8250c8848509ff81870505685e54373039fc2f141005081286e046e721b841b9e070903aa27dc866b29ef50cea88e603ac28d3824a4335908e4049446f7a1be10dc20dc6071381d600e2c04f1033aa32584fbc36391a1c1b123dc0345e08028cd64493a37bd0df28df6437081b901b9e06e0039801cd40e7a075803a103abc0812867545db817950bc4865d1416a333d0c942cda0cba05660b750401437283858081284c909a305e942fa29ecd0e8a8746474723a3d176e06e106e301b901b9e0def03a001cf80dfa0dce024a297b8493c17a50bdc27fc13d9a1924176e280b12fe8ccf93e904fe419ec9e9503ae21d750ebc86e106e301b901bee0ea6037c096e04fa81252092c852d466b219c44c0e867d033e015051c7e872143720373c0df20744024a212802f2c12590a5aa64802a0a9940092884a00a16a1b900e140e8e4fab071e471fa1b840dc807454fad0e8f4e8b259914af06fa46fb21b981b9e9d1e0e1407564e8b092752530cc78200a1d511d5e86e106e781b801d4c0df60204a249d090a0484198f0668475721b981c2c1346186e0668430aa1d510dc21d260bd28cd6433aa9ecd0eb0875a42f701b840dc807503f750401466b219d50eb0875943ad21b841b8c06e406f783a9c1b8e10bd13c2a35f87ff816444ef227a0133d87cd82f4a33594f2e8c3713c1a19f4184c06754f4385798200a17a519ac85f4430f09e0d0cfa067543ac21d650eb486e106e301b901bde0ea706e3842f4124ea372198f04015249019a148de0927475721025085006e6039505798200a17a51ffe267b03e6a9da90eb8875d4370837180dc007550204a9cf84eb017d2080285e953af017d1186e27580204a1b8148de86e106130393c2bcc18784e7c94d50757215e90dcc1caa1ffc8fff02b2830dc0af28729437201bc411ac9c5a09288def437d237d90dc206e606e781d141c2c0eaf02f4a4efc468006684268a309c2fa410582ad419240c3c19a6184c15e20a5aa67e024a237bd0df086f9437d21b841b8c06e403730385c0e8a07580380038780e2c0e67074b81d741c7e0e1602a0a9c651f8c852c4286828780a5a87ae43d62293809a820a90f41079007e329c309f2c1dd5164e1f5a0bd28cd647ff231b8136e84d9433c1f80827104d4829623ff94ca08591134827008296a3359176e06754295013504d6c3cbe0f88066a466f012550a5a866a466b29b34174e076603bd01f784dda8bb705db019d50a5404d4135b07a087ff2129149a0888f137101f454d44066552f5a648818ac9aba1ffc8b2f02cc016141f2e8ee7467b219080ccc86dc436f236f91a1c0689068b01a180d980dae035e84fb8467631fa0f7026be0252293414d8c0f664229079a9348819990c8426a1067b23d5d09fa89af0f35052d466b22edc176c06754295013500f34849642f4a3ff918dc0bb7025109aa93f0013661ffc8c7e457f2659c36b412590a5a8cd645db812880cea89b7429504d4908907d582f4217a51ffc864203230191419ec87b4431482d5d18fc94d5036aa17d11a1c0c0e294121121ecf09cf0274814b519ac8ee743d023d3d0a54044e3cfd06664332a19152f5c3ff91ffe059402cb03e9941c41dd611ae04720473267887ff23ffc164c1f5a1f8ca6744296228783d6412550cd485d105d301f650f58864603332521459fc1528c3d41d980ef407d94773a3edd3fc63e5e44260eee45938faf8296a1bc41c3e0e3f02342136509c415064a2c11ea187e6db219ac874203ad050b82f2c10050908084f02720a57866b237bd0df293c7437081b9019fc075840850496471fa1c850dc80dcf037c81d11162c1259127e04a33efd04965318a1b9049a084a002ec812510df08df646e30373c0ea20eaf423d06f903a901d580928a5da199f04964296a98890dc806f90493a2538129e05414fd785e5824b214b51c7e074202a0a12a82f2c12590a5a94381305a1b900df222dd0493a25380a828e3e4390a37181b9e073a03a2017742f2c14b519ac8e3f03ad20b3824b28d7d498406e4024a21281268433590cea875852ef0759824b21d510eac8eaf437081b901b9e06e006fb81cf40e840df6024a2249d094024a63d2d040144278489865308bb81f7c9766092c892746f7a1b841bee0730039a81275166c0bbf0b7306e106e301d000e7c7a5a11cc194a092a852d42f4219a91ffe25b242e8017440ba40ba603b301e440fba9024434281d610eb48eb747e321b840dc80dcf1293037bc1bfc07ae52dc217380b9405cc07cba3edd4b3e1f660928a5b4124f200f0239049d824b2929c85ec1f844b3c849542f4219a91ffe05d102e902e980ecc07dd42e7017280b980b9e07cba3edd0fb28fc64984148e82e801e452cbc19d50eb086e141e509274f00050987ff894104b261f760c6c8316092a85e8433523ff94a4805ed436621b351b3e8d0e034401a301aec06d5069b8363c1b6c0d17031f233dc4ae60fc65293019690ba40ba6024c83e5d24fe08fe05af22adc3eac9534124e8def437ca1b840dc80df70713838bc0e7a0758071f81d084a4e065a42d6012590a5a87ae52ac81275149e050842a0a13c1147c1e82092c852d466b212704a9e06754294014210a828a3f09e10cd643389e9a847b094ed4a4e065a42d6012590f5c8482128b042f50dc806fd071f839f80e84251b528807a6824ec12511bde86e103700949c0cb48766020021005092a866a42e902e980f5c8b5e4242010250814040442b087d587e3214b10a1a91160bd08ffe4304018280c7c86d5468701b01284425d8204c33590dfa0e3f03ad0944033ac1005092c882e0238851dd031420b9031412590a5a8482029401275127e1506177c056416ed0495433521748174e7732092a85e8433523ff90cc824b402e881748174c0ba703b30335c0cda0f975274a30380c10060a126e893080c7ca4774493a1b5511ec0d0e06c70b5e82f423ff90bdaa4534366234381aec06be06d301b54272ca3a018fd0c0e065708d7d497624c207dba1b9009288927437ea4a683720371d00dc4efc268c14b519ac8e3f03a101d680a8294390bcb0ddf50af21b840e8a4efe0928a4a6124f13bf0cd105e946f7a37d90dc20dcf03a283abd1ae417a50dc08dce43708373c0ea80e8f46b90fff1233291bc0dc806fd071f839d81cfc0742124901251124ea4a30fbb048248a90401424b2121522b41005092c852d466b291c5165e248d0204a1204090a049d4250024fc0bca8541467f05e28a1d05e586fb292011b9e0c3707578668824b214b519ac84944493a11d008e2049d44a70253c0a8285e5433d05dd82f4a37bd1bec86e106e781d141d5e05f4430f066882f423ff948a6865943040829436d412593e928dc20bd286e046e721b841b9e0754074787b9433441664862c1d5846be8c370cd10401424b21d610eb48eb7437081b901b9e0def06e3837f8092889274204a120c08e212760bd0866a47ff217b5489286cc467ba0a5824b237dc36d650260bd085ed4657a6a28366c1001092a852c42f4219a91ffc8fff0653819540cac05ed47dba1b310d9a8d9e46cfa17400ba205d205d302e9c0ecc079103eea3ef80fc2092f024c8335c0b940d0e0344034580d180695034c81a901abe0d6f06bb01af80d880da6036a81b600db80d27069b81a8c0d6406ba036081b501abc0d17063f218f90ccc8631032108f1c0808841a11f581eb113bc0648446f82cf947e6054e42be08fd41dcea3c904632118914be041c041b85018200a65e51f6c100547be0a8f0773a1f450b3020c208359e458200210050c8c07d951ea0102547b60f9743eaa15740b1c883615cd042d09be02b990aba18d20ad223cd054f01f450afc87a04447a3d391d90496823a02a9c12de0494420ca6c7c37c41005165e1b5450611384822b0115431a410010802849642010102811fe237f11c00130c0c688f4f51cd219180fb2a3a007cba15880b1c845411d4010250dc08dc7437081b901bde06fd024a2249d11cc0483093b04c6024281590124e842a46f7a1b84375411202bf4100147360ae7440b015f862bc152462bc10010a5887ac44ef019210a028525029708e340b1c85624abc042c4a63c115047121020118987a083aca1d691d6c8dc6037201b980e2420150386a02289390ffe820028de912ce0411040f951084cba41d512fc1f4d0fa9811600c6885620b1d0485081306200af304944a16a1280a2d412590a5a8cd6437e81c101c7e074203ad019d50a540bbe0a0181505407e12760bd28e8e03ab017d10cd085fe199f05f44370874585d781540179e874043a0a1b841b8c0e560397150583708def8296a2938098a10c3437201c301c4c0e3f04e321505134e8521083514b982f4a8b55277e06040cd3142f0bcb231e0c7d10b84f22a1b9011cc0dc7037c882f9132c42e128ea249e0802852d42f4a12511bde86f8437ca1b841b8c06e4037001d140dd0071a071f810250be885414a5a041982f422b9d3d962b9a0bd0869506b7835d808c88ae742fc015f054fc14b5147c096e411104004a5521078a6843ff918dc23020bcb049642f4a3ff918dc05e00254882e0134e82c2175e166a09ca89c74213045d82f4a17d1097a52b6080285e942d4a16a10c0622f20252210580b0615620a5a8cd64677828fc32841454296c125945ba049d46fba37f90dc20dcf03a003adc179e8bce513c0cd685d7815582d4417a545ae335a08028dc7037c8249d0928848127090c7f03200ccf89df84d28200a105008f48baf114d04964296a1c391c3c86e106e3037dc0df00e3e024ea7ea0493c457024a41259127c04a2024a22f3d285e1be60a5aa2bb028a8786828b052d8296a17a519aca2ac114a231fc0c80078543f421a14173c10b84667a1b903ab412590a5a85e942f8817c81f9c8784434282e78217086e406e381be4124e8494500da884c1bbe86f2437081b981bee07430fd0849d824b214b519aca21e1112089d11dfc8f8f43e1a1a14446e10c5508e879150dc808e6037c81d58417c0927423521298093a8df7437081d00179e8bce42ec02d380cea867c199f052d513221a142040878647db21d610eb485cc037081b903c8a8ddf06f78371c4036249e44b0078647a3a3ed90b9810c54f22a1b9044260dc7037c886050df488dc218a86e406e381be40e14224b03bea3cf93c8a89274473082f900dc10050a5aa24042908859408d488d64fbf826b808128426099d223542270884c11ac9e45037821e011b8c05d940810b9705cf0780824b214b5444a078045cb882f83cda20c00235215050950049d46fba7dc90dc220da36d50b9e437d040142f4a12c41e3c877c42e6141c8200a17a50b3821b2110aa12c41e5c877c45cf141c83c121f15108c1259127c8372092c852d50fd83d1d0d0a0b9e0862a79b43c8a86e402a0a371c0df20927500da25381bbe86f2437081b981bee07433f210401424b287a92040875843ad23add0dc206e406e78377c1b8e0dfe0235223593efe044e205704964296a3359439e849c0227023591bbe86f0437921b841b8c06e6070b81cf40eb00e1e074b81c800e86054150e9a19c501643359439a0675426a1f8c90df22e787e3414b519aca0fb0a1da141824b214b519ac8ddf437921b840dcc0df703ac01c8041661276092c90c54f22a7ee40dc8049d4fb301be41bee892743708377d00dc14b514ee0fc650be21724218aa11d106101b900de806f90398839b8433021a1077f02cd90c841005092c852d4f22a8605127e080e03ce228f823d410050a5a84060787a1df10a420a3e023d1e458200a14b519aca18103bea14880a4206754a25032dc177c046a4fbf816e5084a1026092c9e454493a24fc42ca806e0802849643c122e78218a9e6d108e879150dc8093f037a037b80df207560493a859408d488d6425301094082804894f31847a866b21bc9289486e6033d14788370037dc815c10050bd28ddf4378a1b840dc806e003a281c2809a284d2425c025bc0be884c90813162411ad052c47ff21e750f308f3703d083d180f3c8f4742c9019180d0421120ccd052d502d015053db88720445b01b9906ec269c0e22074e41610740484920f085e7a7d285e7412550cd48ba603c12237859fc10050a5a85e947ff231b80a700683081021d6541f68dc60258812c80be00712074f1e7683290ccf83ac23add0dc20dcf06ef81d001bfc42ce0a5a8cd645270197105a417a11ffc86dc436f234380d1206cc06d7031f90c7c8c563e49047d0a070f9745cb07d982f4283fc0ccc86654322948e82f423ff90c300c2e0bdb075843ad23add0dc206e406e78377c1b8e0dfe404307093d3f0dc60ebb074043a1a1b840dcc0df70379202182a802ebc2c441d005e7c539c797c14b50a4682ea0de22028444f08d68fa9812d0266c259c202412e02fa41bc8235412804022235a0e8082ae092a866a42e881748174c0ba703b301de8125e049925ed20aa4378251f11b8c0bb6044f204085e722f3d177e7bee280237de19ac8758075f20558faea2efcd8f442e12a08817a0de4944a437301760a3c42edc67b4502c200c14b519ac8e3f03ad0811c2a0c19d514ac150628b61c7a09ca89c643090635834e86470248417605e7c82a0200c817c2f4c11a911ac88b6374d19430c7d060e0be904964296a17a519ac8a3e04b7082210a52052a0527012751bee86fd46ff21b840dc80dcf038481c540e280e8e075b852b409e2067542fa232784fb414b50bd285414daf81c791c7e86e103720389c0e8a070a0267252b409a484c502fa213c40bfc27da0bd28df7437e21bf50dc20dc6037201c240e240718038a03a38099c84f0025c01354141e85f4430809c7834a88c782f4a1c281d1c76fe12dc7eb60802846a4fbf822d8204c14b50a5208b702a0a7ea8235433fc33ac1a2034f414b519ac8def437ca1b840dc8070203ac038fc12ac854142f00148833ac1005087a04380813075a0f0c942d82518541838004a4824b214b519ac84a30291879902f2c100519ac85ca0fae8102508e204944fbf237bd278e8bb7037082ef8f3fc2edc0bcc8bcf42e505e2824b21bc40dfa79d20802884f021284e684d384e58200a125908d488d6445b022dcf1f4100508d488d6421281050204c2c983eac14b5147c096e20b3089f11ad06f24e930bcf8200a249d0928848120d704964296a3359129c0a560493a37bd0df286e1037201d600e84067542ec05e5836aa36b91a1c0689034301af0feb412d827ac14b519ac8e3f03a1015050cf4179a098c13460c343f1a156e1fc329c714841ffd04954335217440ba40ba609940f4f8240811704ab417a13f9606654333219500c8805ed43662367d1a1c068c06bb0345c27dc7b46131c17d2157c2b9a0bd28482028422839184e19860a58850d032b0665836e236f91a1c0d16034301b300d7a13ee3d671e181b5d040142352377d0dc206e00381010250902255a0ca450aa092c852d4a2d21b900df2092744a782538179c854143a22373c390c52b409a49fa209b50720437306f284a7054182c30419832b05b082f4a15e93f4005fd0be9094f179d05e94577a30782bd47dd0200c36f833341f290b7a3e5a092c86e046e3a1b840dc80def03a001bf409289f05179f04d94252225b823cc12590bd28cd647ff231b80ce20cfe02f321288176c04d944dba180862f4113046b4125128ea50b6080285ce024a2249d179c882f0244a16d8577c1050105c13660a5a8cd646fba1bf10dc20dc6038f01d000e3a054145e7233f852bc12590dc08dc7437081b901bbe06fd046b2113824ec125919ac8dc74d8f21b90177c06fd03ad050b53c321276080088663e13047d032b0247d3b8a19960800842c0218040489df9e5786f7a1be51bec86e103720373c0e8a075803a103abcf754393d0e52872a437081b900dcc074503ac01d081d5c7baa0802849642f4a12751bee86fd437081b901bcc071506e381025096009660f3ea27d90c9a23be0c6417b60e12870a470b21b840dc806e603ac01d08285a8eae3e09040043662367d1a1c068c034a8345c08c88448080905e946e727c0d1b9e061e061b83a3c2fa4217820241a191a1c347e081a1242094012763cae2f3a0dc08dc74d8f21b840dc8075403ad0795ca16c1275177c78661a1c1b26080086cd46cf2367d0d100d16034601ac81abc0d1702022277811ee1406164e1f260bd285cd05e7a2f393cae8c37030f05f4832605f487ff2520c3b8c1a301b3e17b608dc0a963cf3052d42a0a1c790e4086e10373079080de4235a09d83c3a0f6a87b4420022b9d15cc9eb3454b02af8908c17e00c1217b6080085e8498407acd1aec8d77468701a200d0c0d8e036281b643d6a05ed4647815780b3c8b5e454b011f0202417a10bd44d2e0bd08ae74573215280abc17b60bd08ffe430c830bc2f6c12550a58866a42e902e9c1dce8f4f43eaa12b00868669215ec2c5e080285e94258012c4267419d5176e7a5a09d814b6094888973d1705e20bcb0cd643702371d0dc206e403ae01d68dab41764178c0b3616df0ffe46370129108a2166a36c2393e1ffc9e8203b922c9c3e843ff90b2478060dc81d6a0eb019d63c321292080285e942580259827d42b9d299212420aba10120c6a271e0cfc178a093a88b708d5067609fb089e0b1310c54577a1b90394c1c790e408721437081b981b9e0df7037901d10859c2ef833ac14b53cba05414db521414192c333e0a5a8cd64290013e40cea865c199f0cd64334a19a119dc067c0ceb052d42a0a13d8507414b519ac846a44ab21bc90bc006e6033aa1c800a40150609289475218b0dcf1d1f0401424b21b801bee0409444b849d8200a1b880e2c0409420a8105027d412590bd2849d46fba1bf10dc20dc606f781c240e30049242672134513dc103b4307050982f4a11a91bbe86f1437081b900dd407250385010a909a28c1e159d06440bdb0bb70ceb0689035e0570824ea28fc2a0c10050bd28ffe46370371c0df2070a071701d28081284b9047381349295a04ce4249218850a0805fe09f905951dcd0def43708e2f8200255b4270452b42fa412550a58866a47ff23ffc0ba005d102e902e98174e0766076703bd80f20079107b701f100f8a07dd43ef03ef80fc2092f024c8335c0cda1d490ee5a164418fc86d5436b236b91a1c0688034481b000d980d7e036f019953ba091b0395905e842f6a4fa80c14058d0fab0ffe49391dbc82002247d092097b837e50dbf434606a082ec849d86870d7687ff2518c63f41349295a0c3f0be904004296217a11ffc8c77436aa1b591b5c8d0e034401a240d0c0d3603510353c0d5406b90360036380d9806da034d034f80d4c06bc036f019950ccc86420ec2218280bda85f5032202fd80bf4064502668762108c01d8d0202265d8356c8562452f81958a7241001080404210dd8811c0c69c3ff91dce9d4f42cb0ae78296217a13a941d6742f5019501f6e9cac47ff211803ae60f974573215c90b280a8e0caf07d1820023ff90b9007d542c6a16410b2408af03e8a6ffc08089c73123d052d42f4217a50bda85f50322017e80c8a07d942b901eb11f2e8a2705cb0753d088204ee0d71a43150dc807290747017d10aca69d60a588ee74d15a12b02f70247e3a8214b60a5a8ffe431486e5c37be8c0e0633074ed12ae095f361906540332a16b925ee1b7208008ffe4e6121068080404c20e852108408f8041e07dba74b10b22063e4e9386d58296272b13a440f974e92a3438e8641b983a1c35d815cc9cd9328f04014296a17a51ffc85c80e86234380daa063e427701104218a87d54372016481b8e0729074701f45081285f442a91cda8360016403eac10010a589cd20e7e0199531ca86dc46dfa20fc1a1c068c035501a802f9013860bd0860a032a03edd39ea869d46871cd68200a14b10a5a85e947ff2247d123c84ac0773a73591a1c0d76036a818f909dc1cd907cba1720088210c543720371c0e520e8e0204a17d10aa80c3f0af50ffe42ca064702b943478084688af0fab0bb628f9052c42f423ff90b22063e46d721a241a7c06bc036f0247d0cca84ac030503b9d15cc65e608008ffe4e57216440c7c86d5436b236b91a1c0688034481a181a6c06d9069f01b7808088665433326ffcb22414b139540ee742561b0b8200214b10a5a85e842f4a3ff908c01c190e2e871c12a1c06654333230580ca80655032103edd0f5c9507468701a740daa06d8048fa24790c7c8a5f046b8590c09c284044277028981a1e86880693811650b2414e303e8a3e5d0b9004410daa043150fb286e4032301c281d1c07ac42fa212e8187e134a11ae046e0daa07d982f423ff938a609be4270230580cca86dc436ea1b791a1c06880344834981b4e0dae022ca18f90b24315e080086aa46ab234380d10069d036c01b701a1e1bf3123d04964296214b50bd085e947ff2149414be0526048fa1eb90d3a8d3e4350234380d12068c069301aa81b5c0dbf031f21995182c065404dfa54011f6e845405930164809dc0a2607cba1f45088205c80235243151bbe86f0437921b900dc20dc6037303a381cac0758039701c800be88af60810015050aa205884251947c8296217a1380c09a60df8a297c0a4c1bfd0240219500cca86dc4687034980d540d8e02d721580182e54021a9e86a8468701a200db80d370332a19500caa120208008d36469ba34380d10069d036c01b701a1e049043332590c20246f9c0cca86dc4687034d80d540d8e0366026f92a7462a60bd08c16032a01954137c848046aba1a2434e410010a5885e842f6a1b310d9a86ce46cf2367d1a1c06880344834580d18069d035201b100db006dc069381a8c1aac06b206c7836d80d520d5e068b819950ccc9bb302022590c0920891e42560297c134c1962428001311099a8967020895108dd282698dd0c1001084404c02a03040143ac21d690dc206e406ef8371c11ac844d0813052c452f814982f12247e2ae01b9a048f22d780cb484c00c750501820021080083c41860800852c4296a17a11ffc85ea05f7865d40bf00c560c3d019990fa287a043eca1b71175e0d0e03550363809d81b74420d01008368a895702560297c1dce95b90ab8065e41f2e994205cb18768296a65d8332a0f974d15a11040aa0095f2f05061d0be90bbf093b04964296a3359149e0528024ea19d51bfc8dcf1d6f06e10eb1041e0809052d438aa1c590dc20dc606fb81d601c7c13df2a050cf60ceb150611ad055005d7999d8200217a11ffc854202a183df90b3207c1476fa319c115c063e49bf0b1e82f4217a817ac0bd702f6017d40ef4049542f4219a91ffc8fff02e8017440ba40ba605d381d981d9c0ef603c883db80f8a07dd47df01f84125e066d0d8c217e80bf00666436f21a241b5c127218ef06e4037e93df86e306e883702371d0dc206e403a001d689e0c61e80fb29a01420d06c3536160ee74cbca166032cc19730fa11b0a0773a66903eac10010802852d47ff2118012be1af0048fa6b5d0842047c047b831581f6e979203e8a1e81171e057205d7813b41f2e942d4c3b21b90087861520a5a86a04346036fc0cca8666432281eb109dc0a270d7183e5d2f4461a6080285e945cb01104218a86e406e381c281d1c040942fa212e4a56c10011ffc8fff048fa12410842047c047b85e480ae41abc0238219140ccc86dd436f21a200d12069206bf01b0c1b5c0449063f231dd0b000c67165d0699434d234380d1006da036e97938200214b51ffe0403020506ab80fba895f352d0400424aa14b10cd48518028c828d809300a6e435aa1ad91a1c0689069301a880d540d3e035301b7832c4891f4248219950a005a06092a866a4d4801744174c187a0fb3059c0d210674d0c84064303229a8983440db68200212550cd48ffe42e801744174e0ece077b01e441edc07c507df01f84125e0f9743d622e5834e8855034e1061d0af3040047ff26945175e07d14d3301241081a058046bf21a200dac0c7e42c907d58200a14b10a5a869e469f21a200d1206b406bf01ad80a3c0a2702770110422b68a6e4862a14980dc807ae46e390498200a17a5285a86e406e381ca40e620734074701025169e85f4443782cdd0acc2bbe092a85e8433523ff91ffe0c5605f7818a80ccc86dd46dfa1a200d180d9703500124108d80bae05d303e5d0fa2844102a81782824aa14b10cd48fff03b3017400ba20ba605d3819c01d9c0ef607b701f140fba8fbe03f0824bc09320cd7033683e5d1dce987a025601f65172c1a014d0501f450aa00baf0ce69a0982241a0782a802ebccfc43ff90b2a13594232235f90d101a5a080084044343234380d32069d036e0124129ea199a0a5899d3432101914333a88d7024821a750d3c8d3e4350234380d100689034601b680d6806b606df819950a3c0a6e4293019690b5819d909ef850b50dc80731039a149e86fba1bf50dc206e4073301cc4a4f410010ccc999946dfa207c0d1865b60800852c42f422fbc0ccc86dc436ea1b791b7e8d0e034401a240d180686069b01ad00d6c06a002022247d0920846d046b8147814dc85260240216b0335613df0a16a1b900e620734334b0df7437ea1b840dc80e66039882cdc2d443ff918ce08ae05938231d163e937d0d2b0b574c2ba399924404f7e0ccc85fc436ea1a203684164432f20495433523ff933069987459781748174e07d54773a1f4518ac4e0e0a588ffe43e4a65f83b8c14b11ffc8fff03baa1f5909580c670457052c831f452c06d7c3ffc0fba85991f2f19660fab05e845f7950f87ff2165018ac0ffe4573a518863f41a8024843ff90b280ae749aca35dd0d1035fa1ffc8b260a71a5188573c3ff909bc89be46338459824aa14b50cd48ffe47ff817400ba40ba6033801e401edc07dd43ef03ef80fc2092f024c8335c0cda189644af8319831d265122e3406aa0baf18d38c669822868706d58200a12550a5a866a47ff817400ba40ba6076703bd80f220f6e03e281f751f7c07e103eca257c10ee0baf0204a371d0dc8142d45c783edd08f82d7a08008410040f01241291011920bd08ffe42fd017e00ccc948f18fd0d6f036e02a7d0b3a199a080084954a5522b9d08880d77435e21af50d100689068b01a481a5c0d3f023221241093c040d112d04954296a19a91ffe0ee74b3f817400ecc0ece03bd03bd80f20079107b701f100f8a07dd43ef03ef80fc007e104978126419ae066d07a7a257c30b0614e13cc277a157e04c20c72a5d78c70c19950c1886dc468706d1832a03edd2e328d0e03550634d11ae18d82f6b04b90833064202ce81f65175e0b8f30af0400429621241123c8a5f020f04e182002630808088686468701a741ade06dc054fa19990b3a62fa080084100c5f2542034ec14b11ffc8490448f2297c314e0665436e21b791a1c06890693034d80d540d8e06d70538c0c7c845902b5013850b5c04c1090105e8432a81950182c0480469b234dd0d388d0e034401a240daa06a8034a0355c29c60459205304004296217a10bda86cc46cf2367d1a1c0d16034601a741abe06d8036e035781a2e06654333261f0080884100248224790a62157844ff89df820021008be3c19100ccc94850b3d12f71aed04014a16a1b901b8e04094226823591bbe86f2437081b980eb007432857069d469fa1a811a1c0d16034601ab40d6206da035e836fc0ae48666455f019140cb489de281d15082e33142d45aba1b9039a4371c204c3ff92f6897b70c23253790adc0686468ba34380d1806d506cf84fa831f45fd8304404004296217a10bda86cc4366a36791b3e8d0e0344034580d18069d06af81b540db006dc0693835581abc0d170a71819950ccc8404422c8104008220a960248219210a6209e74a88905e8200214b10bd08ffe42f50319830048410020882a5830100490434ea1a790d408d0e034401a300d5a156c435801b641b7e052e081401920333414b114be156c46870369818ae53ee08008404434321a291a1c0d1606b3835bc1b4c06dc06af05f7454fc10010a588ffe420105edc2f8e8c66026105f3d0d1006ae035a01ae01b4e0a9f4beea1b711b7e8d0e034601aa82ad886a00be489bf820f091f829623ff90cca8666432a819180b3a09df062b8147818ee95ac46d72297ca1f410010a58869e06ab026fd137c841e052f891f82f4217b50d9886cd468701a200d3a0d6f036e036d8153e8665433321674123c88f72f1305e842fd05d70333410010bd0971742f505c702f1084020bd1056e52b9286aa46ab234380d1006dc0357019990c8a277a0800852c452f814982f240572421082af8123e869d4350234380d1806da06df81968332c35d90d7a8d0e068b01b681a7e0dbe048fa199508f8196a08009747468701a180d5417700809052d42f4218a417de07a04333213b4113e06dd446b21a200de086c506e3016780e5c07d945d7858c8296a17a12eba057246bba1af50d100d16034701a481b7c066643210191417ec07ac42770289cb9745d6c69f45d650dbc868906d717188296a17a10cca866643210191017ec07d945d785d2d0d10068e0349057d03d041a940dac04cd0a7197268200214b50bd0868d034881a901aec06d5036e015c929c606654333219080c8a0bf603d62133409dc0a270b97010111a1e868806ab17268296a1e810894089f04b7028f8082488d72849052c469381a8c0d7404590563219582d4e84c4052f84de8a6f21a191a1c06d50a7187d582f425c09085c14de43432343d1a2e8d0e034401a300daa06dc0693835581b3e14e30332a11640bda93ea060b09bf8296217a12d94955f452f814982dc416a7434401b340bda93ea0b76015c90c140c1702ae019950db88d0e069301aa8a80435d90d7a8d0e068b034d81a7e0dbe048fa19950ca81202080085e84b69015c91aec86bd4687034580d5406cc069f817b527d4091f4261010784dfc10010bd08abf0210817b5123e86cc4687069d8200214b12d3e8a5f029305add2d7c86cc468701a741aec14df123f05e847ff217b527d40abf063ba51882b9417a11ffc96a7434401b340bda93ea0a7da31dd1a1c0dae469b01a241a7c06bc036f16a3869b81a781aee06dd048fa15c90cca85ad0901040042f4255b11a1c069d0352035d80daa06dc0a7d815c929c6066542f6a1b351b3e868803460349c0d460d56068b855c027ec84590202219580b5a04de448f21311103e1336080084954296a17a10cd48fff0517814600a32051a051b03b1c0eca077803bc81e200f140f5f03d801ed81ede87b803dc83dd81eee092e024c019b00cdc07a444af855cc2b5816410ab6234380d3a0d76036a81b600db814fb0a71819950ccc85ed4366a367d0d10068c06ab01ae81a2e14de02b9255c0158c85ad02022247908dc046d0c91052d42f4217a80bea15c90b11a53790d0c8d0f4277034380d1006d5036e0349c1aac14e30333211640c8a079a426f23d5d113e096e025f0289c11ac84ce4a0786f18200257342bf886dc436ea1b791b7c8dbf468701a200d120d16034601a181a4c06a2035c81b401b5c06bd03500101129c60572422c82b1909bc960202fe2207c096a091e423e84c482f4219080c880bf603da22ebcafc419990c8406450aef8f578296a1a380d24079a4225013b4113e0412446b2235c1bbe86f0437921b841b8c06e6039801d601cce0743081002d5916ae85e642d90b378296a17a50f3484ee05138227c12dc0a3e046b250911bbe86f1437081b900dc0074503850527c2fa41aa91a1c06d50a718f67820021008085c15b943552355d1a1c068906bb01b701acc0db702b921995157c140e0cb504004ab8015c91aee86bd4344034580d340d3f06df019990c8a06442b2d040042f4256550bf4054a05fb82a5c0ccc86dc436ea36fd1a1c0688034601a180d54069a035801a8029bc0404427a011c0abdc10010bd08ffe4ab6234380d3a0d5f06b781b540db006dc0a7d831f90ccc85ed42b701b351b3e86880346035581a2e1578020222a7d0b3a091e420f0108026f4100108200411054b0279c324418a42a9e15132ad90400441f8108826f420f84df417a11a4c06aa0366017b527d404e044df21308182c04594332a523ca71c17a12a6c8d0e034301aa80d9814de0a9d017b527d4057244df21af5182c0d1606df06658296a17a117de05f9033321e690dba84ed044f81a2011ac86b006efa1bc109e806e106e303d5d1c2e0e1e051f13e482f4217b527d40c17137d040042f423ff91aec06d5036e0538c0cca866645f7854790c1405ed4366a367d0d10068c06938345c29bc0ae7431c853d1107e11661ffc857242b8210b829bc86390687a1a201a4e0d56022c84e086870369862bc27f84efc2cf832441999134c86dc46870d4f824ea1505286037de1a1c0d4f134d06e11bbf0af60b1106e41b8f04ee0a5b10200a830b5e0cb5049544dfa26f9094a11661a1c1a1a0bd08ffe436a81b7018ee86080ccb064508e105e847ff213810d548d56468701a200daa06dc0366831dd0ccc8bef0bdb089f06ef88d6844f049d8262124487ff2319c164c18fa08201012084215ca0800842e021904048296a1505295a94a3025c825bc292417a50c0252f208008857042f8404829623ff909580596021a0247d15ce8d3f468b06bd82f42170415ce8d76435ea34381a2c06cc06df017b50c88199a0c0633da0812884f138d04ce44e3213544d3c14b1294a3ffa097809770a490daf4463a1a3034c418b412ee26da0bd284d2460f84ce87ff216580868148d4a438ae784e7813a43b7433590bb406790b1906cc0bdb11ed099d0b37169f05e94a4a017d1131c04ce4268a25bc0c1a09a7138f05e94557025d80b1485fd09a5145d0dbd06540bdb052c47ff212b008680596118f14861a7d06bc43448d2e8a4086dd82cb02c9877343438358c1a20362c33591ffc8c6e2801062e19ed06f24a2521b980bb40743179f06e4037e849d837206f982f4a18380c1a33fe084811aa0a5a8cd646fba37f90dc20dcf038f01d001d6e054145e7a2f390bb450e615cc8dae434486bc8204a116810dc11aa0d1236ba15ec162a24401276092c852d466b21bf41c7e074203ad050b5093a8bce4255017800a82867a0ceb07a2444f8fa7824b233591bbe86f2437081b981bee075803a1812750cea85e0179d0689069f0490837206f182950675867f0541867f0675824b214b519ac85e00255019d50a8287584370871e8372074282f0067583a101d6820402f3e0bd28e8e03ab017d1199e860e0cd304fd438aa38b90dc206e4070b8387c09a813660802852d42f4a12c00ec20eef078b01e480ef884ee043f84315099c86e40e150400421101084280c21b810ee1026092c852d466b237dc0e04075827e513f00a5b075843708740833b0c5f8200a1d0126b086e1021c010f49f5c17a50bfa06000cd305e842f6a2b1927101b36093a86754241829584ab41001085a4c261b8c1d060dc010260bd0866a47ff2189018cc17b61ffe1f7609a826de0b783ede1f8c8b7e1f6f13bf133d04964296a12b4095c12761bee86fd437081b900ea80e8e09df86698296217a10cd48ffe43ef0335c0bda8c66031e218f90a6c046442240c5786f7a1be50dc206e403ac01d0820402f3a192e17d20bd28c3e030e05f48200214b10bd0866a47ff24eb00808845502168231d0a6c0c7e431f2188818cc0cde0bdb0400424aa14b10bd08ffe4221811100ed0076a0463217b50a6c0c660c7d05e943a021d090dc206e403a281d580be8861c0cd304004366a367d0d10068c06c78345c24fe10120faa8ffe4633822b858fc343d0d101b060d101aea124e84944242811d0204c3ff918ce08ae031e22c7d0daa8d0e0d8104004296217a11ffc85ed436621b351b3e8d0e034401a300d2a0d7606d301b540d740d1709b08101108aa042d02312231d15ce8536063f215f062bc1001080404310573a2b99103c0ac64457046288d48ffe82f4a1d010e8486e1037201b800e8a06f90385017d10928861c08f684d182002152826760404455f049fd0b5c8b5e46bb235dd08fc0d0e034401b680d8a10a40cb104004296217a11ffc84310573a35dd0d788688034481b141a5c0dae02cf22cf917de040d063f214d8232410010a5885e847ff22ddc0b9405cc02e702e781f6e87d947cba3f190b2c0682030d04bf8261005ed4322015280b3c86c44362a34380d10068606c7035dc24fe0ae742188404836621b351b3e8d0e034401a301aec06c406c78345c955c3ff918cc065402af018f90b5c86d546870d8e8296214b51ffc846002770479c24ca8b7702e5017300b9c0b9e07dba1f651f2e8fc643410186824e212db4633019500abc060c42d721b491a2c1b22080285e847ff217b50d9886cd46cfa34380d10068c0348835d80d7c06c406d301b540d820d8f068b84a8c254a12ab42ca01f4524f686e406e381be40e1404ce495b21068157c040945af220b811ec124a080084014202246a008140a9603d721025167c8484046b84928200249fc08088a96059f2205c573c4a6d0dc84a821ffc85910939063e87ff24a3424f60c7e42ca07d18200a371c0df21285420d02af808128b5e447b0124911ae08e7059fa19183d6410011ffc8c5742ca02a3c0afc8b3e42068449820021005080891a80205041243d741001157c0b5e441b8ae687ff21bc40eb408d6423524080113c045408242319c3eac14b10c88054a02cf21b150d1006dd0333228780a1a07ac485a07ae87ff248dd0b22059802cc81f550fa28f97463384950248691b0462b018641afc863c434406d6829623ff9185e055c02c6a1b010d8286c2468701a200d1806d5035401ab00c7c853004d309be8200217a122e605ed4366a367d0d10068c03608345c163e88af08090401424b243150dc80dc7037c81c200e140e8e0493a1251241c121f4427847b4081284ca420a011c4090408d6424ea377d0dc237de0800840142f4217a509a284ce45ff820b80be8840946070106822e605ed42022367d0d18345e080084014296217a10bd28ffe42f5017d422e605f448f68430c09a284ce43d7218580c3a061c041703e5d1f8c840943410143408340485020223edd0d0c8b7e032b034380db81996080285e942648307c0812882e09a504004200a14b10bd085e9425f044780f5c852602600130423501173020221a191a1e868a468ba34380d100d16034601af80db806b206af0367c0bda85f508d8043150dc80dc7037c838380e140e8e08c78249d092884d14267217d111ec082e030e01025097a8fc64242813c80a1a0fb744ef0195828143ff90b22059802cc81f451f2e8548062b057d8200214b10bd08ffe45bb817280b9c0b9e07dba3e5d1f8c86560341014340c340665436e21b751a1c0688034301b300d8a0404485505ed8200a14b10bd28ffe46e381be40e140e8e0493a125109a284ce42fa220b80c2c096e030e81870081287ac47cba3f19090a0a170341019141f6e8b7e0ccd0401424b21028229610c543720371c0df204094493a1251084a048102352377d0de486e10373037dc0eb00743024ea408009402f3e0bd28ffe42bea16010b28088f07cba23591bbe86f1437081b900e8a070a02fa21874268c17a11ffc859102cc016640faa87d147cba319c0a921137435f235f91a1c0688036601b580bda8619062b063c8200a17a11ffc857e42bea223c18ac05ed4366a1a200d820b1f42c6a1150156e046847dba377d0de286e1037201b800df20409424289278200217a11ffc84fe085aa4390218686e403ad040802170859102cc016640faa87d147cba319c21ea840202a4843fd182e0c0f02c6a1b011a1c0d76035f015c5102c15fa0bd08ffe426221a890d468d0e034401af80d9a10e50afb040042f423ff92122883e026102c7d0d8086c1468701a200d2206be03668112415fe8c560bdb052c42f423ff916ee05cc02e702e780fb28f9747e321a08143c061a0323019990db886dd436f234380d100689036601b141b4e0dae02cf22a3c0a940c5702f6a319863bc1d68204042e2080286f90385042f50928882e099d040146e381be408128484124f06f1037e81d08859c1eb121461e8211ac90b008d50817167d049645e722f3d095204a2093b0d0e0d7d0b7702e602e780fb28fc642a6819102cf412590a5a8a3e04b7041650dc806fd03860387c1c7e075a026a0408009b2854142270293c24ec1b84370410010bd085e942022343d0d100d3703518363c11fc04c4460703058182e05b107dba1728090c092746f7a1be90dc206e603a2838580be884d145ff84ce829623ff90a200c36099b040146e381be4124e849442420239c204c12590e128e16437081b981bee06fa024ea1208493c14b11ffc89cf09bd052c47ff2273c09bc852e2051040142f4a371c0e140714071703a38099c84d2460f817d10bfc04fd44fb2239c09e2898f0813049647ff21bc40dfa074202352127509520bce43eaa1738163e8b261f2f0401424b217a5097204ba02fa21d151d1c8e8f437081b901b9e0ddf037e8373808d4849d422d040984d304de82962149814bc09df13cf05d007b703ef80fc2052d48008cd68296a33591ffe05d007b701f751f7c07e10773a1e090f408f4f43d621eb910fe095f04b70131409dc0a3e0527013390e12870a437081b900eb00e3f02a0a1a0c0d0819d6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15199 19294 == pos 22 ||| neg 45 ||| neg 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 45 ||| neg 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15199 19294 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 4 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 3 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), (sz.holeEC 0 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 15 (by decide)), (sz.holeEC 16 (by decide))⟩, ⟨(sz.holeEC 17 (by decide)), ⟨(sz.scInitC), (sz.scPropC 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scPropC 2 0 (by decide)), (sz.scPropC 3 0 (by decide))⟩, ⟨(sz.scPropC 4 0 (by decide)), ⟨(sz.scPropC 5 0 (by decide)), (sz.scPropC 6 0 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 7 0 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scPropC 9 0 (by decide)), ⟨(sz.scPropC 10 0 (by decide)), (sz.scIncC 11 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 12 1 (by decide)), (sz.scIncC 13 2 (by decide))⟩, ⟨(sz.scIncC 14 3 (by decide)), ⟨(sz.scPropC 15 3 (by decide)), (sz.scIncC 15 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩, ⟨(sz.scCapC 17 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 45 ||| neg 84 ||| pos 103)) (b22 : f 22 = false) (b45 : f 45 = true) (b84 : f 84 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 91, 169, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 45 ||| neg 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 91/2=45 by decide, show 91%2=1 by decide] at ek; simp [b45] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (44, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 44 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b45 b84 b103
