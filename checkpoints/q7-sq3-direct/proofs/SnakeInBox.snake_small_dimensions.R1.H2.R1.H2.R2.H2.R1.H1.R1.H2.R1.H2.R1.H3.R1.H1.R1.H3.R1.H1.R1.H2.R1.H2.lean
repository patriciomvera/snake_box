import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 9866109059) (leaf 10939850883)))) (.fork (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (leaf 10939949187) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))))) (.fork (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 1105927))) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403))) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))) (.fork (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))))) (.fork (.fork (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 84122371432583) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 110512261111943))) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205))))) (.fork (.fork (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 92919001391241))) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109704489460334379140)))) (.fork (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604806) (leaf 118482109776551452888604804))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757))) (.fork (leaf 42334217805837) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 95118293082253) (.fork (leaf 95118293049477) (leaf 119691183188128672001376388))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 87420906365063) (leaf 96216999387271)))))) (.fork (.fork (.fork (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198828687)))) (.fork (.fork (leaf 120295719893927177397289094) (.fork (leaf 79724190736521) (leaf 114908697059469))) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))) (.fork (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573)))) (.fork (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 122108149311589196837830788))) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (.fork (leaf 30238247673863) (leaf 84023517546408279781031942))) (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 100615985488007) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 18143619768329)))) (.fork (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 119307280507029) (leaf 119309428007063))))) (.fork (.fork (.fork (leaf 101715094446217) (.fork (leaf 119307280490633) (leaf 119309428007061))) (.fork (leaf 119309428007049) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 6107144219)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 14698127515) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))))) (.fork (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))) (.fork (leaf 52228882915351) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (leaf 54428711542787) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557)))) (.fork (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637))) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188))))) (.fork (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166))) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160329))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59926672416805))) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 103915460010125)))) (.fork (.fork (leaf 130304812884133) (.fork (leaf 130303739076749) (leaf 130304812884109))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 131403384971407))))) (.fork (.fork (.fork (leaf 105015105872015) (.fork (leaf 131403384938639) (leaf 131404458745999))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 35737416622125) (leaf 35737416622121))) (.fork (leaf 35737416605737) (.fork (leaf 132504104607919) (leaf 106114751733905)))))) (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 132504104607889) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))) (.fork (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135802505322675) (leaf 105015642742935)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145)))))) (.fork (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))))) (.fork (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))))) (.fork (.fork (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 54430456635395) (leaf 54430590853123)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 97926681115941660810297348) (leaf 117111478853765))) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279))))) (.fork (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 113812943986823) (leaf 137221566992417901101244610)))) (.fork (.fork (leaf 137220976660575446774595718) (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726))) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 57729796874309) (.fork (leaf 57730333745221) (leaf 57729259970569))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 44535388921925)))) (.fork (.fork (leaf 59928820162635) (.fork (leaf 44535388921869) (leaf 59928551710789))) (.fork (leaf 42336231399437) (.fork (leaf 51132727140421) (leaf 59928820162629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))) (.fork (leaf 1695823) (.fork (leaf 52232104534087) (leaf 61028197556295))))) (.fork (.fork (.fork (leaf 43435743043599) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 100949364644899552838074382) (.fork (leaf 122609439694991) (leaf 131406606491847))) (.fork (leaf 122609439662223) (.fork (leaf 131405532684431) (leaf 131406606491791)))))) (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041)))) (.fork (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265))) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (.fork (leaf 132506252353681) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 102762974726248130400632900)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134705007239381) (.fork (leaf 121510599237781) (leaf 121510330671253))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896928613806145684)))) (.fork (.fork (leaf 1777753) (.fork (leaf 66526426865737) (leaf 48933972287513))) (.fork (leaf 66526426767385) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142662397276985583665217688)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803))) (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 1810525))) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718491165)))) (.fork (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 123709890928797))) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)))) (.fork (.fork (leaf 141302345441489) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424))) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))))) (.fork (.fork (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7718363235))) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 876496006111077417330701516834))))) (.fork (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))))) (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 146289027247455171178430628) (leaf 1892455))) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482279)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711)))) (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633)))))) (.fork (.fork (.fork (.fork (leaf 66527500738601) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807456308923179341512744) (leaf 108807751488355205487591464)))) (.fork (.fork (leaf 108807751488355205353373736) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136904835915945) (leaf 128108608430249))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 132506789388457))) (.fork (leaf 136904835899561) (.fork (leaf 136905372803273) (leaf 136905372803241)))) (.fork (.fork (leaf 132506789159081) (.fork (leaf 147498100659037338362216648) (leaf 147498100627510491568734376))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))) (.fork (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68726792429645))) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956))))) (.fork (.fork (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 140203907735783) (.fork (leaf 132507192058063) (leaf 132507192058031)))))) (.fork (.fork (.fork (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 141303419347177) (leaf 132507057856721))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))) (.fork (.fork (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332)))) (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271))) (.fork (leaf 69827109511223) (.fork (leaf 66528440279095) (leaf 69826975162423)))))) (.fork (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 151729562424653919393988822)) (.fork (leaf 2039929) (.fork (leaf 70926621122665) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775325369) (.fork (leaf 136905641238745) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339096) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (leaf 152333840858011647692439736) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 70926889607261)))))) (.fork (.fork (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149))) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015))))) (.fork (.fork (.fork (leaf 70927023825007) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 141303419248833))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))) (.fork (leaf 4309253) (.fork (leaf 4210951) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4342025) (.fork (leaf 4260111) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4325657))) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))))) (.fork (.fork (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4325661)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4358439)) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))) (.fork (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))) (.fork (leaf 4309293) (.fork (leaf 4358445) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4325685)))))) (.fork (.fork (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4342087))))) (.fork (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4227409))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4325725) (leaf 4211039))))) (.fork (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227433) (.fork (leaf 4260201) (leaf 4309353)))))) (.fork (.fork (.fork (.fork (leaf 4358505) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4456841))))) (.fork (.fork (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629))) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4522399)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4555175) (leaf 4424105)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4473267))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473273) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4555199))) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133))) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))))) (.fork (.fork (.fork (leaf 4473287) (.fork (leaf 4538823) (leaf 4424137))) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4440523))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4424153) (leaf 4456921))))) (.fork (.fork (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541))) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695)))) (.fork (.fork (leaf 4538847) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (leaf 4407783) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945))) (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (.fork (leaf 9663807499) (leaf 9664815120))) (.fork (leaf 1138707) (.fork (leaf 10201686040) (leaf 1138723)))) (.fork (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (.fork (leaf 14362001419) (leaf 14362435670))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16107044875) (leaf 16107266160)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 92368640737296) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696))) (.fork (leaf 10200743955) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543085075))) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))) (.fork (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883))) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1204339)))))) (.fork (.fork (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336))) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 13087473688))))) (.fork (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424)))) (.fork (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248))) (.fork (leaf 131951596797976) (.fork (leaf 16308699160) (leaf 136349643374616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11677319203) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12215148598) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403))) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))) (.fork (.fork (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016))) (.fork (leaf 100066832859176) (.fork (leaf 11274772520) (leaf 12550733864)))) (.fork (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616))) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 117659019165736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (.fork (leaf 11275165736) (leaf 15771959336)))) (.fork (.fork (leaf 131952670539816) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 109962706092076))) (.fork (leaf 113261241024556) (.fork (leaf 117659287601196) (leaf 11543470124)))) (.fork (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 16308863020)))))) (.fork (.fork (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 11677425710))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 109962840309806)))) (.fork (.fork (leaf 113261375242286) (.fork (leaf 117659421818926) (leaf 11677687854))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 109963242962996))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12550848566) (.fork (leaf 109963377180726) (leaf 113261912113206))))) (.fork (.fork (.fork (leaf 116560447045686) (.fork (leaf 117659958689846) (leaf 12214558774))) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (.fork (leaf 1597555) (leaf 16643981379))) (.fork (leaf 16644595832) (.fork (leaf 113263120072776) (leaf 117661166649416)))))) (.fork (.fork (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496)))) (.fork (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))) (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606))) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142)))) (.fork (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796))) (.fork (leaf 14227824724) (.fork (leaf 14227955796) (leaf 131955623329876))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14362042454) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 131955757547606) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163)))))) (.fork (.fork (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 113))) (.fork (leaf 97) (.fork (leaf 76) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x15db4b672548113c40af202962168118748ffb03ff03ffccace8b5a05ad816b80bbc062c062d01c781c7e0e97074d03b880f7407ca07eb03fb90ff00b5207f323999191604a40898237c91bee8d3e06a501a780de006ae32b803c1dbcb20ebb488d97bb0c05a845847f9a16100b144541050b83e99b2f980de88e260fb075da3e99c828e507028303fcd4fc18732ca8a8a7b053b9794c2bb688fe429623fec1ffe04a404a397ab90944094607250392c1c9c0e4f072b0395c0e580e5a0398039881cce8e6a07091905d123ce0fb1acd0396d1cd6850cc83164ce47c58100511fc8ffb03ff03ffcca16881a021f0246812360e1343850385c1c4c0e2a071b038e91c7c07214723024381226527f46458355d0d588d5a46ada1ab91a7c06a003510351c1a9406ea037801c081bdc06c106ef037dc253205f865c515ed4bc16db38038b3943d0a0c051231f70e16b230b5005ca0e08731c2d64f20aeda5b391f9f94120a588472028663ee829625481c1f664cb03e8038ac1d9e07b203a081f080e840fa207b301da0c852447107d5b933c3ac41ff81ffe053c0809b8ffc0e048e07469f01a881aae0d7f03508378cc9c2074a03b818fc4731c14b11ff60fff06458c2810e400e9b03a703b981dce07bc07bd03e5c1fb40fdb0733b11c40ebc850cc8a9076c0aeda3e2f08ac15381ed60f8a074581db01c64611544c783b5cc96c8746325c81d690a2408730f59930c84b34576a0b0c62dd03db62df8296392b0c9408e7e07b787acc1d5ce412428301433231c16301d240fd712cd38b7598648612028301448143e0a1b31f20eb7823f214b10c388ffe7234a2c6c163c074803f501fb89226c451223883f890a18616607d7a2b9cc8d6642b078bb91dc82f6e476441d82a4817ac0bef46f9237dd1a7c0d4a034f01ab8437008af6ab2a22586da28ad34880c0e8842d62449dad905ed15240ad2433f233f9191c0648033c0344c81d09dfe17346297253307462238814b1922ee41242866462b178111443f44100511fc8ffb07ff820681234091b0709a38fc0e42de53293fab52839243e2c1ff607fe07ff9911d0ee08ee74727a2bc809480c8b307d990483b4590800ffc0fff3219a14f014f6101343812381d1a7c06a206ab835fc0d420de30a902322c1cc68fa342bc63f1b213a54811ffe642d072da2bbb07dc9620c1f63e7eaf92da8d437104a412c4445187fd81ff81ffe0fe74731a3e8d0af15eca0ffc054e03f223fec1ffe64180733a129320ad9050b6743ffcbcb21ca25fb7904a09480af207e503fec0ffc63ef429e029e8202687024703a34f80d440d5706bf81a841bc663ff31fda3e4d19161f321ff607fe07fb2322c7f541ff81ffe15204645838e80e9407700731b8fc4bcb21e0a437024fa28b51520707d2263c09e0631a430901618c7408a1f050d83e2c0f6c0fce071983f1c0800e3ba43b901dd81d948764709118e9c43e063ca6074234490d14cb3d2253a3238192604084236019500cb03b1a21f504006dab1784888b484086642832b91966dcf14230832380c9854205e25234ac1a6d772e1f9e07fe07ff98eb81c960e6347330394d0e54e12231d3887c29d04576d0e8c0fcb30b303eb91ea4e1221e7f0646464ba32380c980d2b068b903a165d423f9187487fe07ff98e39091c051805190389c1cfc0ece07b183dc91eee0f7f072bb396d10b461861ffe0e5f47c598db117340bb3071981db0c70887f051f9074607e781ff8c6f687f807f3244c18736cead1be507fe07ff2c58c2532cd7212be8a52951b6aaf131b681fd01f64878c4573b06b87e736d18200a23f90ffc635642060206812360e3a471f83918a4fecd7846aba35690d5c885a069f01a881a9406f00360837dea6f41ff8c69c8e92076f03f4d0fd807f02619259a87e781d180ed805a0461d2576dc6383f5f42f102f28c2cc3f2c2619135e117de885a10f8210c02a0a1860227881161115e8444047f388411a7c06ea037801c08290ee15b036022cedc2c086a00595837b8afacd503424c024ec16c41861428d0bb9509e844442208928c57a841ad97ae451860b408c3a47ff98b74c5f48b5e05af82fdc0bf80c56062b839180ea00b5305ab8189818a40e6a47fd22898176e61124619216100dfc8dff7168234f80d44069e06b50356a73643ffcc5da8e27073f03b381ec60f77072ba1f05144c1f7c4369261b66bac16811ffe62e745ad816b81c7f8aaa1f16040147ff98b85103462c81c27074603b601fa188a25b3a0ffc0fff071b83a481dbc07c807e9a1fb00fe00e6252cd23f8d144d30ca08028fff3162a206810360e13471f83918a4fe872445132d4a82d0230e90ffc0fff310b18abd16bc0b5f05fb817f018ac075005a982d5c0c4c0c5207f5239a91ff487e1451302c3f089416811ffe62a545ad816b81d340e6647f9a2898176f87320b408fff314422e68176e0bb302eb0a0411d4607ce077781ff01cd685b058b181bc11bc48de35b68834f80d4006a206ab837680dec0df206eb01ad8ba6c11625f720f8b0200a23f9187487fe3139210380e9489120751a3a295bf42edc458782cf91654352c463d818f017de9856450515db4200a1681c45405f845f7b8975129e04a802d60f9051dde8ed646bfa2c3c1a7c60c77054178240dd46123167d08fe47ff9894d10b44d78622883979161e35b34485e0f6aa73989391a7c06d206ed621087ff21bc00e0457b5094a81ff01f74879066ba22b9c43e08430021701919191e8c92464ba32380c900c9303260328c0ca80cbb0334019e00cf80d060685834ac19fc0d2a032c033381a660d1788130fff06f921be91bec8d3e03510351c0dd407020360837787c823f2c0735a3979161e2edc5ad9a2cf90b3576de1ffc8fff057b02a18c26862001cbf05a0461d235fc0dec09a26a00a16e81bc48de3435001a881bac0e072a81a2f4c09b84a1a0e8c05a0461d23ff9156c61c8451302edcc3da8b5e05af82fdc0bf80c5605a982d5c0c4c0c5230870c328200a1681187487fe30e6a1dc10ee4081702d50f9051afe86c04360a34f80d4006a2035501ba80e040dd306f7035681b4e06ee037d017e117ded50345e9818b918f6115516770f8b02d0230e988a285e27ebf08fe43ff03ff91ff40ff303e703fad1dde07fc07dd22b9cc30c8b9a18b184a656da22fbf0378237891bc68de6469f01a800d440d4a06ab837681aac06b60352022bd08b0891e444b1789808a88444024b011200f34883b208da2ced0f20a38d10f8210c0165e06464647a32494a9e0c8e03240324c50140ca3032a032ec0cf0067c067f034a80cb00cce0699c3abb0b595f240f20e16850f8210c0085c06464647a3249191c064806498328c0ca80cbb0334019e00cf80d060685834ac19fc0d2a032c033381a67102610b421b86d469073915253112967e52b12c68b4b0c10b4292ea6516148469f01a78c25261581677069e0375139b30a34100511fc88af422c21258123c889e049d82079083409a2517581b010a7c86a006e9e0f986ed184e859dc23f9187488af422c21278bc4c091e459b2960412560c7e170d84d0847f2355c5db491264457a24ec83f434490d148d1746470324c0c980654032c0325c88a621f0b6d306ee46ef21a881a8e06c106ad945a85135dbe82c30bed181d08d1243452345d191c0c930326019500cb00c9710f8445a877fb7964c1341d6a1ffc8ab605db830cd0dfc8dfe46ffa1c011a7c06a003510351c0d3c06d006dd036fc1bde0dee06d381be80d8421b802ad149b82a755a7af2c8eff861d23ff9156c5a4e0b408c3a47ff983781c9e2dfa1aaf8bb71167c859a0595182790c5c8d3e0703a37c80d440de31141249b8b7148bef42fc21720af7583700ed8bb720802e0c845950302c167c8dda46eda3779c150adfa469f01a801a8e0bb6020501b880dac0dcb06fb077891c2c8a5b061c16795db8e0a845db87618200a23f90b408c3a449f02ccc093c059a0871a14f90c5c8d3e0703a43dd1aa40d5706f901a88b49288ae6dcc8378c44fa09bb19632eca4129e16c21bb486ee46ef234f80d440d470381037fc1bec5df517df08fe461d2438d127c7f9e1f9e0e3307fd83ffcc10a853c0809a322c0e048e0a43a703de81fb60e67469f03528669216b20a8f835bc29d67d121f8e07b60b6721d18bd56854e2f7497bb02a40db9145cd17f70c058602d42c201620c0ce85100b5905440c0d88de3512681a880d6c7d12c06c126c4fa2235a9c06235ae0a58e0552f58023f9b30e57911111a24792a200d3e06b5a1ad90dec06a00351037581bc6174924d908fe448596634449a60364283029c811de08f32f84b7cbc2f268d57435621ab91a7c06a006a5035a80dd40dee06fb974d825e68b23298883dac1f140fca076b978a2cc8c5440bce4926c434f234fd1a7c06a0037b03758ba4d7ac8296414b1bfec602842c45eb1847f216811874e0034485828fc0890045846aba1ab11ab686ae469f01a801a8e0d4a037801c081c1e0d7206c701b501bee224405f7216d817a605b0431721718c01012b4248d0506053708a7523d8144a18ff57920200a7d111ad486b6469f01a881aae06a1022c222bd4430842830770401447f21440406c8a3b0b59054400b0805882ff0824791ad486b6469f01a881aae06a1022c222bd443084282f9f08ce02240893425e68b3724d908fe429621598bcc236d814970a508bf508506050b82848141c16b207a5a3d79406c85882fe433f81be0469c6bf78de726f8901478119c069e429f24bcd1a7c088e0a75a27fdd8cc100511fc8ffe455b024791ad48d6f469f035281aa40d5706cb037481c1404584a16b7dd1089488ee020d5e788200a23f91ffc8ab62cc388a750b0805882fb815e44123c8d6a46b5a35bd1a7c06a006a5035481aae0d9606e9035881c1404584457b3f80285a8450022901129be1288ee0471a1068bee88c5e2f3c03f280800852c459fb7cbc1ed60f8a2f99a252c1db40ec643b123b1d0ed489dbbceb0c3a47ff22ad8165d79ea08fc852c430e230e91ff65f022f84b7c4816768b322f94979c90d3c86a1469f01a881aae0dea0705853ad66d08e07022c222bd11dc0a46029b018b90888088e044b0114823c68adf1d8f827fc17dc8bbb5d8c82f2816f60f8a2f9797cc8be6c5f334515828bc187e0f23479ba3c3d89ae89db2b43a2f6d0cd08c8e1a472531478d212a83d143a2ef9741001167e894a4a4f1a0a0f49052c6f1403ca91e2c89db6f210ffe455b029c80a1c05100477823cc2e8292f346aba3569111c0d3e035101a781ad40dba06df837ac20c2055a0daea2b6ca5dc23f9092c0596022c245d90d5885f00350037b9aa04391c1fe407fc07cd83a881ddc07c0bddd040142d0230e91ffc8ab627f0228fc1aae8d3e06d7036e81b7e4fd942ad0312c166405f029d4a15c9171d425a0a58d98e0f2108fe458b0289ef4e421982236869e469fa1a850d488d3e035001a881a9406b80369037680dec0df20705836bc0dc00dd6035b01b781c0e0de60a90223f90a58db91484c049b822e6dec042830285c14245e7d6dbd03d2d121608ce028f174d8497c23f9bd78890b2bc8de7d847f230e9123c9749459b228fc18fc053e423d03dad0d5c80d840f48a1705090f4b87ff8251c09481c9a11fc8c3a47fd83ffcbd3e075e475f01d610e4c8c8b05771774ad4cc5b394b105e982a41201d0b5d87d1140e62cfa11fc8c8b0bbd97a350a0c0a6e0539014380a20579144859d3c847f28074167cde851ae125aec33c62073123d052c488da10e80f640faa185a886ad142e3eae11fc891e449f332b831722cc859dc28f80a7c89ff09f10c060255077484c9c1681187495102f31a34f81ad406ea1b7f049b1166c8c7b05f7216d8256814f62dbd0d570a7b14eb836921b511a7c0d47034f035a81ab6111b20d1052c423902858bc9e95db425216ce83ff03ffc1c2684a41c750401447f23fec0ffc0fff2f14a20681036043e048d0246c1c26870a070b838981c540e36071d238f81c7e07214391039187d424eb2293fa322cb7228d5745cd034f80de05d07093701c590e48886302c35e2287195e27adc70e2baf0795db8200a23f91144089f20bb0b3f47ff21848b7025dee2f0913214b9de85442655232380c8c0cae065f819d80d31333a0800883b02014eab87e383e2c0f6c076cbbe305f86d9d8bef847f230e90e048e064705234f80d400d4a06ed01b200df00d6f059f2167916560c7b048f22ccc093c093e2bcf0c3a461ba30d9181647f20e8c16ce521d5dec85d18161a6bb48f0cb81e5ddb2ee7216101f9e0f9f47e583fec66b00ffb2eef28701ba4a1f9a1ff627482e8387e6847f230e91ff60ee2077323ba81d9e89e22ec337494ba0e8bab10e05dc8aec2a21681f9f76fe167e861c61addb498378237891bc6a74854a1034f80d4006a205875d97aed45dad861d376dd1896063c0871a30d9bb5d6dea11fc8c3a431722cd918ce0c6b049f030dd0a7ca25a1bff0f9f4a90227884e900fcbba0f0fcb07cfa23f918748b0e0a9022788ba0edd864378237891bc6a94205d5834f80d4006a206ab837680dec0df206eb01be00d6c08af422c374d9093c08a2059da44991896063405f30bee84f15d80aebe22e6866b2152047e796e451f4cd5d26e92a1c08a90227881d160f8a07e7173701f3e84004200a3f3cba4a21c02ea9974c90fd40fd62e83a1bc11bc48de354a1034f80d4006a206ab837680dec0df206eb01ad808b088af6e9b222781144081e4795a207c111e040857a70f178200210051ee607ba2e83a1bc11bc48de354a1034f80d4006a206ab837680dec0df206eb01ad808b088af6e9b222781144081e4791a207c111e040857a70f0f847f224790890049685970fca2e95974b4b7228bb60fd10ff345db55d28200b6d9cb9dedd01040f9747840f41a790d488d3e06a5037c81bcc1130ba0f04342e8aacf6808ec846207e59741d4e908b0e1f7705a0461d37418ba0e8bc602f2044c10f588f2f46f92293c130e0d3e06c789d688335b918378234f81aae08af444f8f2a8200211f90a58b3552e122bd8c11d684765d8d011b013f4082a048521331195c85345eb704612dab04768200210210c8c8c8f464ba32380c90064c0695819801a2e052c459fab2e831e8dc3445c3825f913b72e260800883b020103f18b9a8dcd243df03fbee5ac1ec80fa572d61ed60401447f372d50bbc5b91483321bc11bc68de6469f01a881a940d5706ed01ad81c0e06a42a680207943800fbe6dcca1161b726088e110d0247911443cba080085a0461d37245097009730423025d8b9308bf702fe02fec1f5487ae4799a293cb93c0ffa45db0287818648a065aa306fe829636d9c11d6db562e25213b9cc5d72401f3edc646db39711911d6db56b89d5c8d1f3f052c42770e62ee435720d0cc88c96065583f3cb90c0fcbb88d052c42770e851d89c14b1132e8996510d013b814ce05342e3c337b81f9e0fcbb8bb040142d0230e9b8a25c6445fb817f01ff48f1f43d722c4c143c0bb6030d21bf91bfe8d3e035101a781ab5714ab8ba8ff343d622878616a0bb610e055d28200b6e45176c106643c821bc11bcc8d3e06a50355c0d4821c05f535c392e25171190f588f464797b705478dc3ccd1e3e87ae6e0a8f4a8200b6e4520cc86f046f3234f81a940d57035208700103c845844478f16adab110f508ec8c8e04f51843820022cfd081086464647a63d1976c8c8e0324016840cc40d2b069501841132c8b6a72370400429622cfd66aa2f6304cba265908ec85340415010210c8c9a76464702da8c21c28ec149e0a1a029f3134d89401b4a0a9c086319ac83b5c2a408f8a07e703f281d165c0245cd03f2c1f9f6dce1ed60fc62defa16101f9e08fe42d0230e99d6c5bec42f10179022608df246f9a34f80d400d6a06c7024799d5c8a3f46790400423f214b1167e8ffe6dcc342850804054405738bddd0aaca259981304006dd6210081f9608fe6ddd03f3cb722dbcc42c3168f50fd0926e43782378d1a7c06a206ed01ad9ad843ff9a1428ae725f90b2e1b68e225903f4219e119e68fbb4647032586b668cae06558287845723d4a1f9e0c3a6dc8b3ad90b0c5a3d43f4249b90de08de3469f01a881bb40e07a99708fe461d23f3c1f965b986dc8a1618b47a87e8493721bc11bc68d3e0351037680d6c0e07059f2447c2cf543f0200d428508008ffe457392f3d14bc198988a96dc21f140ed707195b8c829633acc70dc3f38b6e65b3a11fc8b2b05950d6cd955610e3449f034f8b6e814fa88a686584649832480d1457ca29445b67847f230e9121605960497043fda9643678291412901c660746b6670662433223238192c06460657032ac08ec8460b101052c459fa29a814ce44536a10232b90cb08c8e0649819881a56068a02662265d18548b6a6afd0b3f430e219510cac8c8e0326034480d300d2f248a90d6c6eb08c2b46252306c974c3ff9150c5b3f45cf02e8898a4a2ba45494c4f912c8b8510aaca334b1070c3a459f244402cf430e9161c1749059da18d0afb414b1b5325af942c216ca5142c0fc6074583f281ed76a0608fcdb23448381cd94356a036b5fd052c6d8616bd90a0c0a170509028381d7e8eaa4755ab7e8616a359a1aaf8b528afa68b3e6d60a28ec0a7c852805291420dab4c11f9b51e20362d7f085704356a07a4240012081e1e8f37442d088513f00198a0a588506050b8284888e03d2eb56e0e8b2d79da9f83ab03ae81d6d6a0611fc852c42830285c14240a0e2d5d03afd1d568eaa56fd0c2d46b34355f16a516b4920d0d0da288b16b04123c8b3b428f167251664053e469f0dee40d780d96037b017e166bb5f22b5740ebf4755a3aa95bf430b51acd0d57c5a943603059f35f4db5828a3b029f214a014a4d5a6080288fe654c822b9092c082e2552091ea23803d2d6b3880da0800847e429622cfd1ffc8472050b16a7510c658d12d4fa22cc08b40e960743223a915ce06544655a3238192c0d12067993149128c3f281ed76a420f64074103e801f4ad40c23f9af9a886f2264887010d3c86a1696196a36d45c3f1ad40d5f252236869e67afd984869f01a881ba40dda06f901ad80bf08bef6ca4965ec48f566ad1be48df3437d237d91bee8d3e035001a881a8e0d4a034f01aa81ad40dae037501bc00de8070207078354c1ae40d8e06e981ba00da80dde03571675d08e45a5e54973671d10b40584b1a308fe6d1402cf90b3c912c442d08700b4865a49048f22cacb47a0f9f5ab6b31490d14c4a7464983c591f768658afa10401447f23ff9156c090b024f3312847f368f112165a224871a2ca845383e7e080288fe42d0230e9123c8448051f82cd9115c8c7b031e0212c103c854c022a21060b44284de45e90273914c41610b410885a10e016879b382d8a91f3f0401441701060270c11f911fc8f9f6c548d5b598a4891e468921a291a2ec4a7448f832381926064c032a01960192e090a6c400235cb15505ee11fcd7c92be6822bd08b0d9e4424c0242c093c22f1440f83e7d0800847e44318d5b517464c52468921a291a2e8c8e0649819300ca80658064b8242988a60408515c811d9883c3ae302301621a6ba4100511fc891e44470207910760f9f44318d5b582f6cc5245879313c7ddc23f9b39457c92be6822bd08b090ae42c2166b9b30e1510448f223bcbc9c446c3ad42cc8a297450e11fc8c3a459f2167916660b3220ff0401447f230e9123c8448051f822b96a62884b02cb02cdc16560454431722f880a541155463fa185858bc14b11d4e84eeb2fd05f845f7a2f28b30a847210d5a16100b1405882cc9a446d086c069e469fb4b0cb3080d3e0350037481bb406f606eb165242e9245ceaf920f9f4296365f01e2c84ee6f210dda46ef234f81a8e069e06ada245847f2242ebcfd65a43ad41a850d4886a206a50381c1bcd5e9e0eb0b79045d1b60390e0221bc0868069e469fa1a850d488d3e035001a881a940d57037b037581c0e0de610f695e9eca6423f9b0ce885a2ca1a870110de0434034f234fd0d4286a46961913241a7c06a00351035281aae0dd206ed01bd81bac06b607038379843da57a72ca4824792e922386242908ae847f230e91ffc8ab6048595aaabd1d63510b080f9f447f21618b20c84980485964e1a56c0b330b3d0401447f230e91ffc8ab603f428a711f5c8ae72c8482cf90b3c8b23031a031ec21c6849e049f018b91a7c0e0646a90355c0dfc06a0045735e940d900444041703cfdaf66844a441d82138136c54c402750cb191e548a1e07a928a4198a48aa2068924408565c3769b2068d3eaf6b58da2c42963d43f4437691bb686ee469f01a800d4406f006f781c081bdc0dff10f68cd7455f018620802852c514e23c59865235b34277028780a220f52479fa12a8146c58dc4425822b9088809b3433423349191c064806890331898a48aa69da6111daf1f08fe695b02cf90fd0a29c688fb5af87cfb62a4b1a0d868b0f50401423f223f9b10a356d662922e8c1a24868a468ba32381926064c0651819500cb00c972c3b1114c4572090a6c40011d96ca057d90465b080575c6081f16fd0b5286b3457b3448f2212c115c8496059f22c3c7ddc100508fc88fe424c13ad998a48ba306892344d0d148d176253a32380c900c93032601950194e0658064b9114c1214a2b9023b2236d08c008bf041d8eb8caf66cd7444170b528115c849e176e0fbba29b95ec2c39410010a5884a0b0f90400423f3114c121484765b283b2b82b314ac4a56c52c3a7230400448f8ec68b0d35e3e080288fe448f21120147e08ae442595efd08315ece107610220acd49eeaf9257972be69618910c63e7eafe28584078b214b109dc0f9f42c302c2c0fd0d7d3450f01444b0444c522c20212601e7e847e429623ff909540a36110a289810cc48cc657a70cf80191c064804852332c19a404464e450400423f214b11ffcd7d6448f83cfd09540a36110a289810cc48cc657a70cf80191c064804852332c19a4272242220222c08b0840861948235c112e07a8514487d686892344d0d148d1646470192019260c960331019a019c6065806670336cb02222a9110a3ae3823f22e78174457ff048521260b00cc329022c23cfd08895a1e1ffc87a8479f212a8ad0e8992444599f0829623ff90a380446026c35a1c136684d25d71a278c099056864523823684fdc3e7d6adacc5245d1834490d148d176253a32381926064c032a01960192e4453115c811d9afb23ae326ba35f5d161e0f166be80fbb820032cf6a0e55f4e6ba41005af3c8812aa9f2d4a1acd0b7e8858411f9a4cc5350989f04016b34a204abc0511cc20055542b4841005af888418041789f78200a23f9af66d14d0425b39385f7b5ed51a7c06c6026f2273c08a889a746ab21a8036241bc00e055e9e94be10060ffc55a71f470d6a435b235bd1a7c06a206a5037c81bc60e0a02fc3506c5f7c1444181e30de1ffc8ab606a90355e934d5e45681c23f9aaca891e46b5234f81be4578f695894b0c51a01068511c17068283029b814e4cc4211fc891e5ac8223f9123c8d6b435b235bd0d4006a206a5035581bc60e0a10f68454847f216811874d70c6ba5817e117de8b922baf2243c0c50576d458702a2c37d20ab24457a36cd15bd556aaec408af456f02a6d1b5c86d8469f01a881ba40dda06ebd71686aba57d91a7c0adbaab308fe62649557d121657560457b44acaab4355e11fc8c3a47ff22ad815bc049e054da36b91a7c0dd206ed56a98200a23f90b408c3a47ff22ad81be48df3437d237d91bee8d3e035001a881a8e0d4a034f035a81b240d9a06d701ba81b2e0dd30367036d81bbc06ae022c222bd111c08360419810681564858a058982c38ae2c1068048f24370ab54893b049b82ced172e05ca2298a2cb9aba88a720633d5d6847f230e91ffc8ab60245018a00c540b2e059da15b859b41005ae0205f8437d237dd0d440d4a06db01ab8155e883608b10401447f2168118748ffe455b15a7cad888d574356235691ab686ae469f01a800d440d4706a5036481b3406ea037801c081b1c0d9706f701b381b6c06d406ef037dc0ab08aaf45f7a16281626083605b9820e8083805b045ef0ec740b9056d0428c028cc0c5004de0bd508fe461d355407644b35d146a1540d0c680a6e059da4bcd1275575e080288fe461d23ff9156c04584457a2238106c088f0557a36cd0db48db6469f01a800d440d6a03750374c1bdc06ee037d02fbdad50091e424f1541059dc23f918748ffe455b012280c500b2e059da2b7cba4c23f918748b0e02ac236cd1b6c8d3e035101ba81ab406ee037d022bd0b3c903e17df4537022c222bd8a82044802fc22fbdad04889eaa9f21f40a590400459fa255c12ac4612080288fe47ff22ad8103c869e469fa1a850d48d2c3069f01a800d440d4a06a90355c1aac0e0706f301161115ed41b10f68112912161152080285a0626495970103c869e469fb4b0c1a7c06a006f914edd1b5e61ca11fc85a0461d358611aae86ac46ad2356d0d5cc5372958834f80d4006a206a3835281a960d9206cd01ba80de00def0381035e81b2e0dee0367036d80da80dde06fb817e117ded14d19ae887b443d4aaf802c502c4cac58890b044f0baed12740c7b05f32ec74cebc100511fc85a0461d23ff9156c554f4ba482ced125c06340495018b90bd4863e05b9814f9155e8856042bd5d78200a23f908b088af444f0114010a6042804291553da76e892b02240249c092c0d3e2256a36481b3406ea037801628162655f80557a1b691b6c86a00351037b80ddc06fa859705a06af6817e117de91dd45b981b590b6086a002f70376d271c168118748ffe455b037cd0df48df6435001a881a8e0d97036b01b381bbc0a8e459da2dd80b780b365a93218f018fc55d4450d0279c4fb4145113cc282e080285a0461d21ff81ffc8ab60316031681d340b5205ab03f99226084a406f9237cd0df48df646fbaa4b81a7c06a003510351c1a94069e06b5036b80dac0db606ef01ab808b088af485722c38ab54081e45470214c557c100510240836aa79040142d0230e90ffc0fff04c781770aafa85ae02f102f180c580c5a074d02d4816ac0fe64733244c10948087606f921be91beec9e25fafa34f80d440d4a027a0286c0d3c0d6a06bd81b040d5c24d904cfa22bd10a4098e44515565aabd81edaab3410050ffc0fff074903b781fa68e624252021d84b34b98146ed237791a7c0d47034f0356ca83284584457a1140811554ecaedc23f917de8df2469f035a8446a247a0b408b922aac2355da5620d3e06d70a9b847f21161115e888e056f024791536918b1ad74537442b08fe47ff22ad8123c8d6a435b235bd1a7c06a206a5035481aae0df206f18382808b085f845f7b506c22542a6c557c10050b408fff2a8ca2538129e0e6f040b816b01c9e84a4043b0267d1afe86c04360a36191a7c06a00351035281ad40dae038101b581ab406ee037d01b70a9a004584457a2fbd23bae5620e8c08fe6a8421288128c0a77048f235a90d6c8d3e0351035fc1be406a106f1817e1a75950061ffe53c52a7ca21d872fc18d0597423f918748ffe455b017a951a80634029f22ced127c5d2618748fff29fe15064a78454dd2a6e039ad16260a26171202cf90b3cd4e7061ba30d918ce063c0c5d06fe46ffa1c011a7c06a206a381bc00df406c22a0085f8a228d4db830954d8a9eca286c143f52ee1ffe54c92a69b52fd143f53461ffe4e5829ec8e5f847f22c386b608c3a458702cf93d72167a1ffe04f42a5f8397da9803d4a0800847e445f8118480dc286e9ecc3ffc09f80e5f6238913240eb4d47646f9237cd1bee8d3e0350035280d3c0d6a06a981ab8115e84584857315040b08547a07b583b5c1c640fc607459521c1f9c07e847a9214b1167e8ffb2a44316fc11b40f8a079fa3eed1e2cc560451b02318180c5429648583238a51c068e04f7b514512bc05be174d54831f770b3f430e22efca8a23fca1f140f3f4296223180fd08f164603028d88e6150a6080288fe444f8be8482ec30e90bf08bef45e502f58a8d48d3e2a2ba1610167c859e431a44ca8200a16811aae0d7f06d98479c115e84584557a47d90834085305c90267d153689d204c7236c91a9435fa0de0070210f69506ca89a07e8476b83f181d160f6ba8830400423f214b110fc087f02200386d1c3e87104387228d8148f135e1f9c0fca023f214b11f140f52479fa3ca91f768f164523828d8118c0c0604ed150a592304730629f94a388b7e090a44f7a12ba232410015ec65420023b211d111b4463742090209a3c2c14b114d4445357b50c2b8230840882d02631861d410050b408dda46eda1bb91bbc8d3e035001a881a8e0dae037801b581b6c0d5b06fb017e117dea1ea458705b39115e845848ee91f982d0213411344bb1d02dd05b0829623ffc0a0c53f356f70b7e89864072a42840e6b829623ffca78e53d903932283c1426050c03952394d1cd6ae3705898c2d4a7c28d3e03780b5b8a3ec35fc0dec0df2037f026890bf08c3744b1b35d847f230e97e5818600a7e8541489920bef4457a11618a16c514431f0274c1276049612c09165059dc162842174eeea56252c329d653c082c50842e9dec3ffca772a92e1cbf051202c505484362023ea1ffe53281cbf05a047ff22ad81b560db306f902abd0ab085f845b982c385474100510e4086b103d0c3a47ff22ad81b740dbf0381015680c5c85f00ae10fff072db35d1a142c0e8450d8287c1a24868a43952394d191c0c93032a0196222d54e159694d2ac06f9237cd16768d3e035002ccc1ad40d8706c752948200a1d18a6088812040f94c980bf08bef45e502f580be00be3299414ceca61e07e84200211f90a588ffb03ff03ffca66c531429a783c4d1df6874103ea01f400fa404ee28a221740a5108d1243452345d894e8c8e0649819300ca80cea033e033fc0cb00cf7064b815d0156604085cdd0235c485414b1a69287384739a13b81746e55aa6888ba307e703c180f012deea684cb400f010b3f430e343ed17e605fa05fb01882859c21bc115e9068456f86a7c59dc11f90c388a2b028b028bc1e1e8f23699381ec910de08af422c222580889135e30bb39b283c83bda080288fe46f9237cd525c8d3e035008700105c0d6a0381035c8115c88a3048f34c21125c4fcb9f290ecf43b0307903b141d05344e1cea0a58877c43e123c491f3684ee05d1b947861d34255167685219fdf0401447f2168118748ffe455b0207908a008ae4457b3d614380084f059914b751be48df3437d34af11a7c06a003510125812560dba06df81bc00e040706037402cf90ab4062e458ba936917bc05b042f40182031b423f91ffc8ab625c5217e11a7c0d5206d5837281b9c06f602252778866ba0496049382cf9162e8b0742bd2371d0dc886a206a38381c0de45c1a0d3c86a14352234f80d440d4a06f9446586f9237cd1a7c06a006b50354db27c37691bbc8d3e06a3837da5c54355d0d5c8d3e06a5037de5c543ff9156c453725a5237c91be68d3e035001a781ad40d8706dd036fc0e040d8e293f815681874d2900317217c016640572445181d1811fc891e6861106882cb01d1a942c19b919bc8c8e0324032b819551362167e85ce02e80b4f847f2247955c48b330451888459ab4100511fc8442044308ae8200a23f91ffe3730288f949a9088408860709a22b91aae86ae469f035280de0070206fbb64983a35268822508ae87ff9499072fc14b10a3914fe88a2525a687b22c4c176c449e42cf229c816660b32a1070400423f223f90a5885a0689102479a25251d2059da24b8092c05960595824a81f145206093714798a13e111865c5217e117de86a2069f02f5817c60bde03660355c0dec05b044572cd740b74089628a71485ca44e88b3022d022d80e708e73439d223a909540a360655286e44f5c10010a588b3f690c2252c094c0eda03b521d811d8c8ec743b1213b8118c44de09c90fc6a401047e430e228ac0a2c0a2e051783da91dec8f0f479ba3c8d89a084aa04630335d13d68c8e0cdd06f048c9234f80be006f606f9354182d0347982324509f088c32e290bf08bef4351034f817bc06cc037b016c166ba05ba28a703bfd1f3e8fce079fa3f281f76d084662932cf6627c10050b4085f005f7a37c90df4a92e469f01a881b5c0e0f25cd21aa0109e0a9a421e2172808300c7f45374faa8200a30e91ffc8ab60599146c924dc85d805d513d780de08de246f1aa5099f008d3e035001a8808a0084f06f5037c81c163368437001b781c0e1118029b015680c5ccf61167d0401447f3452ca256d143469f035381aae06bc06cb01bd81be408ae42fc22fbd0888082e049581258124e0bca19ae82f5817c6043c459f220ec161e514d28a714584a2e2518f473f83d7e8b14100108fcd18028b1222cc08b4073843a0a3a581d3c0e7344752ed490ca8974c98a5047e430e228ac0a2c0a2f07b983dec0f648ef64787a3c8d89aebb525da7aecfa629414b10f8c07ea03f701f410f008f1743d032d0109dc0a36025513149136691a01a250f8aa2ab0400429622cfd1294094b025301d810ec4bdc04277033492dc4264a1f3e8fce284223bfd1f940fbb6627cc52828889f782d0216e825b4114015be4f8045f7a29c81be48d3e9f29398b7429040142d0230e91ffc8ab606dd036fc0de0070225c5215680c5c8df34290816580d404f9443830213c15c68bde02d8217a0181418da525c4f5a115f0b1305db0752c0b3c8b3e626488701b8042ccca22c8b130b3d0d6a435b235bd1a7c06a206a5037c81bc60e0a6c930401447f2242c166608a3288422048a216cf5844278c6b89374ba69115e8a6e5a950ffe455b0d640a2008d3e06d7036e81b7ec7ae08028d5206ab8d93d627422be0a58d0a1478d23c1909dce472080288fe47ff22ad8a17450da493721bc11bc48de346f32a5091a7c06a00351035281aae06c606d781b801b1406de0352143080ab4091e45998228d8c0c100511fc8ffe455b12d298a6e0df246f9aa4b91a7c06a0034f0361c1b5c0dba06df836380ab450c2048f22ccc11464b9a4427af458200a28fc089008ae422801148103c89a745370d6a435b234f80d440df206f1849ba5a5535e10ff8c439030a234ad1a5e8c8e032601918195c0656285101e91143e0a1a078528ae47add10d621ed3ad8a1265b3a18748df246fb234f81a8e070206ef018b90b2c2cee10a62a6a0802882e6a5b061c67d6135dd14dc0a7207d721fa1a0f24fcb284194211143e0a1b079fb3b747a953f3477fc23f99694c53706f9234f81ad44f94448f21140089022ba11fc8c3a659f83bfd9f9acfee6808941751be48df3437d237d91a7c06a003510351c0d3c0d6a0381035c80dd00dde048f211209f9888ae459904451a98c23f90b408c3a47ff22ad8a058091e46b5235ad0d6c8d6e46b7a34f80d4006a206a3835281a9c06c606e5037381bb40dea06d781b800e100dc706f18362c1b7c0e0a02bd01568a066062e42f802cc818fe94bb42b82172808a02a6a0b408bd31a48aeca417c605b044d39b958200a16811874891f0224022b908a0045207952cd5c1ea48a1a19f5a2cac97980b3b459902b7c17dc8bd302db018b90e04ca66469f010600d7825ba11fc8c3a47ff22ad81aae86ac46ad2356d0d5c8d3e035001a881a8e0d4a06b5036e81b7e06e2037801c081b1c0dcb035401ba01bd60dde06fb824790ab4057a0224089109f98b4910599062e847f2db605284292e27f02355d1ab48d3e0351035a89fb286e8048f22cca7e64100511fc88af422c21140111e0448236d08fe461d21a781ad407020834224790c5c86ac42cb072850d401c1a76a43c5a9f5c2cee11fc8ffe455b017c016640bef46f9237cd0df48df646fba34f80d4006a206a3835280d3c0d6a06dd036fc1ae406e806ef01ab8123c906842ad015c96a62859e45958b178309111467a8c168118748df246f9a1be91a7c06a00351036481b5c4f9465cd2365c1bf40dff0529031e8153489e70619216a009f01832080288fe461d21a781ad4070225c522079123c862e46f9a37dd111c05960350035281ae406ae0497a20bc8344100511fc8c3a585a8b5286b34081e483422479105c082f045722b7c9ed0126e05f7a37c91be68d3e035001c081ae4062e4290b53483782378d1a7c06a2035c0cda12230936e15c68be767a70d3e1be5126e46178378d3b102cfa1aae8d3e9715040144278c69962e431ae069f037c8b83423f91f5c8eff678b13d1508a04ef816fd0b5286b340b3b485508ae8200a23f91874cec9457b13c985bf430b516a50d57c6b340b3b440f241a1123c84960495016580830091f0497022b90a7c845207952cfad5d260f524529018b994cd29da11fc8a1e07a92d5705d240f164795211486af23590059da1679123c84960617914dc457423f90b40cefc2780228781ea4b55c174903c591e54845205f18d640123c84480457287f91aaec53745c7034f81b5c2a6a616a2d4a1acd0d47c834411409df02d4a1a8f88af87ff22ad814dc0a1e07a92d5705d240f16479522f8c9dcc8d3e06c7836b81b740dbf114d015699b7410051aae0df20457a22b99694884e0224088409374bd8c88b48cae4659a32380c980d2b069b10d6c4358dd621bb48dde5abca34f81a8e06aa037801c081bec2f7908a94eb6047f23eed1f5c87e845878d6cd88a20a1e077fa3d496ab82e92078b23ca997980452059f2d641ad7c23f90930090b6ca904ee6f7d0ffb07ff8384d13c41c8676a43c6e1a7c069e43710400423f22cfd0c388ffe6724a2a4815260847021201088894e0b4f4543939510ca88cab432b2bd8c191c0c960326032b80d2806980332034bc922a37584615a18410c040b6a031d031cc132c3b4704852247c9cb0076c07fd81ff81ffe4e6b07f3a38e80e940f720731a3ec90f04cd724809a1c091c0e8e0a469f01a881a940d570350835bc437041a21ff64e614809a322c1c14872103a703de81a940d6f9a99040147fd9396c9cae840c26bc072187fd839f89af03dea6145363a1ff607e643a34d718296223ad11d484a12229a32b9191c0ca32618218040c04232e1ff607e64200a23f90ffc0fff27122404d191607024703a38291c74074a03b803dc81cc6cdeb07d9234f80d440d4a06ab81a841ade081e4834220b810dc08ae43c12228c08a4091e43cb2247c43ec886a0ffc076c2700a39f81ee4cd77670b81e719c24af63270101e9914363bde14340a1f03d323bdd9af537ba0a58861c66c6229a888a6cd7a0657232cd1dee8c8e03260286c1a560d3603d330d6e6f6537fc7ff41ff89b9a1f920ca88cab432b23238192c064c068901a6019e60d2f248a82aa918568c2a4543832f8199534be11b42f6311d721ac18550400423f22cfd1ffc8ae71dad82aad60e206784679233cd60ee0c8e032403258195c0d12034c033e8195644531bac2d94008ec88eb480ba108009200492261b0acb829622cfd0c388ffe66da1364d14d4445366bd032b90cb08cb346470324c0c980678069581a281a6c0aaa5bac230ad150e0b4f460f4d9b859fa18711ffc86544655232ad0cacaf63064701920192c064c068901a600cbc06640679834bc922a0aaa5bac230ad150e4d2f05a7a306c1894860026caac2880e8d35d21ce44d8e9aef08eb446d01d189aeecd8c74cb077a450d0ef3859fa18711ffcc43d620f32cf4191c0cb3433c034ac0c980aaa61ad834d8150e0c4a5bac2306c5a7d114d363f33ba1f9c07b69ae94bcf984f21b830c10e3307e34d719f964cef8200211f9167e8ffe47ff931f899c4883b020101fa11cbecd05077fb2f3c1f5ccd4a46470195019760662033c034ac6ca0221a0795211486b204d4c448f824290cb08cb34649819300d140d36248acd36847f2d95048f41001167e8ffe4323032b81a2406982229924549a568caa4655a19590c900c960326019780cc80cf306978dd611856cd2f454382da815548424132d052c459fa187197482d3e0800847e447f214b16ca004764475a43b108bc0846048f812400922453d1b2a03eed123c8d6a435b2d6411a7c06a20229037281b8e0f2a42bd0276c5b22ab6225cf219910a840c9606970dabc185685fe160d08fe47ff2fcb099de0fae457382a485f8c8aab433c233cd191c0c960657032ac6ca010ec448f8d950123c86b65eb91855a59fcc6c829622cfd1ffc8a672229a32b9191c0662033c0265d155484bc386507e847ff9309c1cbe8b3f47ff23eb998fe0eff6642932290a884caa464701918195c0cbf033b01a6088a64cc74655a1959192c064c0679834be5c641001457204764415132ec0a942f3c433d2193019942d9104bf0996859fb32c05e788cf3433d232580c980d2e06650dd61170e265a167e8b8602e20dd61132caf431a5d0b3f432a019880cf00d2b05553323c5b224c9b4657a32cd0c90064c0677034d9bb7c1001167ec453115c811d91054099642e20152912fc8cef43260661859fa323d31e8864805c33870820023ff90810cbdb4543cbb6820023ff91a2ecb9743260151087452cfe63bc3ffc17344c6d03f422e8c1dfe8e5f42d0230e97e583f5f45f7b31b082f68bd205e993166278d31ac3f4511aa4ac411f91ffe0ba32074234490d14c4a7659e83238192608d7032a019601cbe890a622992cd9092211da437086a1435221a881a940e0706f318c4859fa2e7817442d3e08008d1243452345d191c0c930326019500cb00c972229bb2c823f21f8923480aa7433c233cd191c0c960657032ac88a604765b280118048542a1c169e8c1b02e026cb86ed2fca8377410010a588654033c034ac15548c2b4423829a8475c10010c3887fe07ff22b9c44b23071183b89dfd081086784679233cd0a880c8e032403258195c0698067d01a1819564453248a811d976340c2b42310209c6eaa2b2e472c06784679a19e911fe04a00647032580c983bf40657032fc0cfc0cab066502659457208eb56c8825f90934093202a4359b823f22cfd1ffc8ae7112c8c1c4589eafb417bba8e580cf0867a447f832380c983bf4065f81a60199409965bac2b644170e25fa08008b3f420421919191ecbb64647019200b42067806770152855543ff915ce225997790401447f237691bb68d3e035001a781ad40d72040f32f009716247a16560a3f044902348497c3ff915ce2c4f57bba33cd4636d9420a588b3f430e2191919248c974c7a232381926064c065d819881a560d33068b92454169e8c2b460d82e1c1894899744cb2180165e414b113b6386f0af28aaa87ff22ad81ad4def6167e8d124689a1a29191c06480649819e01a560cee06998ddbc55541261b2a41bc25be42cfd0c8c8c9246470324c0cc40d2b0699888140998c91505a7a2da8615c1c08b83410010a5887fe07ff21de11de4878644ed02e6c81d08d124689a1a291a2ec4a74647019201926064c032a019a00cf80d0b033601960199c0cf7064b9114c1566047665aa010217634046204458edac969abd804e450400429632cf4108c0420259b229684e5c3ff90a88088b159505a0461d217e117de8bd305e9017c017bc062e579685b09da90f1798b18a50894cc34490d148c8e0649819500cb04453883d0400429621ff893c44a43442d129701dfec4510433821b84370bf5f5f9601a791a7e86a1435222f2817de8d3e035001a881a940bd606ab836780da40dda037b035581bac06b60703837982e0c21ed257b81fc80e380e9307e903fad0f428796607421430173e058622240344d839cc4a743c621920080408d704230108013b4231143360292c4e5c100108fc88fe42d0230e91ffccab1424c0242c2bda059e459da1610164606340317231b814ac05ee029f216c12d3a8b6205e90bb28115c8896256892b3910fc0441071d838b91c8ec0e8457383449220415920a588ea2428640fb820022cfd0ffc0ffe6559a100895684ab7442383c591f8c07e847e503eb917360b4f544182b9c1a26a2d94324033f80d10b2e61f940fc62253c33aa4ad052c82963256a100c23f908a8091e4457211202e93214a161e0c0f176e22cf9186e8b2a254d06fe847f23ff9156c090b02940c5490894853e46a9228f81a7c438e080288fe47ff22ad81096081e420c020bc9500890b049d812780a7caedc059da28f864608b2e469f0374d0de007020350037cc1bfc5b2611fc891e428f014f914a40a4f253b3298008a8b53d6a5905a0461d22ced2324111842cb01a880c5c86cc0381227dd1a7c0c0e037b037c8765016c20e048704469f0351c0d8c0d8b257137b93079081e421e2cb9434f4141894b20780946d047e450f91144614487a207a5a1e800e740e1f02c3103a1894e8d1243452345d08d80c8e0649819300ca80658064baf96823f324bc94584a314283128d9143e4451185121e881e96873a070fc982823f21ce01e0c070c24c30ef3a4fb913a80e700f0625158ef3826a49dc83bc313f008b088af62a081120111e089602fc22fbd2f2e0bd607793286d6b34355f89d70400423f21e1976aa0b9b02c3103a11a248d1343452345d191c06480649819300ca80660033601960199c0c9722298268c43e008eb64fe010217634090a4236024ce268c100110760846176522918273414b12a0a49582228913c408b0c9dc0222039cc1e340e1b03c8214300b0c40e8468ba1930192e21f02073a20ee30dc1681187485e20783a3d19143efd7e0800847e64e4221f80880070c471d820181c3ec451050f8fd7d1c8e8bca05cf82e6c81d0a8830689246804d9414b10ffc0ffe64d69261d0e708e93439d31144143e150524ac03a8908b08e8642860161881d084440573903ed1a248aa3054f832382426067c8673052c459fa18711ffc8bbe05df817800bc205a2078321e8988a20a1f0a82925601fe484584457a3ecd0a18058602220225815ce49902100a2a7c899e91000ad50400420102a480ad4867e4647032ec0cd04639136549731dff0a1a028881de90f0cc0e842c3034490d148d1746470324c0c980654032c0325c88a621f00475ab7c222ad114492b8843010f82191919248c9746470324c0c980cbb0334033381a2e4639207403d2d143e3f5f4a8282f2808b084444e45052c64aca14303f45255c3f44a50a21a4100108fc8ffe45cf82e6c81d08586068921a291a2ec4a746470324c0c980654033401960199c0c972229811d992708402046d0235c510630a204852fd7d088c0bca4e450400423f21021840288be14a1024298868846c6145047e430e23ff916340b1e03f503f580f0087a062288287c1fc4bf5f4a82903a117940458468921110191c067c0565215402b2524441dfec4710eb5052c4c37061c83c0311c475b4100108fc8f6b23d8a11001f8c04006482a23188e6088e7041f47998200211f9167e861c63d8a11000bc247df244f22398107c4637440f820980820041224728134919968ccf4647032580cb40cb223ab211b08b7e8eff47cfa3ca961440a4f8a29052c44ed122ac919605f845e5026cd0cd08cd24669a19a9191c06480649832580d020ce7068f01a10196e460163ab2292815e60a6b46130afa8200a11f911fc8ffe455b037c91be68df646fba34f80d400d4706a501a781ad40d5306ef01ab8103c84584457a41a0113c044a48c00247c12560b3b44852d49908d830a21dff0cae4657a196119668c8e03240324c0c980668033601a281a6c47f1136704004296218711ffcc80d4230010448c6e883b020f020fc90408c8e065d819a019cc068e069b918e48c02c86c4657a196119648cb343240324c192c064c033601a28199e0d360269227688fe209b34222011610d5c8d4a06fb82fbd17ac09cb452f8292c1894859205ff8632823f223f90a588c3a4485212609098852e04ed0134990780666422c2192019740936459792148123c8d6a469f037681be40b3b42fc218d08934100511fc888e024b0207936fe2cee0a58861c47ff320c009a48ccf464b01a68907804584222026cd179c0c4a432001498535c355d0d5c8d3e06a501bc00e040df705f7a87b41de48f22450f95ba829622cfd0c388ffb0525029ad0c800641148b231290b7c0d3245d32192016c6066c8fef047e4296232b80cb80ccb066b8242909a484980525024d913b409cb459782f5817de8df648c00351daa1410010a58c7df023a2195119548c8e032401918195c0ccb066b834480d30065e06690134913b447f123fb8102108211ef608008402020f020fc8c7247ec1367052c430e23ff9179c22248f79047e429623ff908880446022c224290d5c8a4a06a50272d1bee0bd617df040042962128014bc0a672229a32b9195e86584659232380c900c93064b032ec0cd0066c064901a28199e04d263de11f010804041e041f918e4139689b345eb01111117c10010810c506020909b3859fa2f2816c605f845a7a37dd0b7c0b7f06a50272d0d5d0fb21f8c040063a2a239c11cc083e23d091e9d086046a11dff467f62fea1001167e8ffb07ffc79a820022cfd1ff60fff23bd91df88f3284048cc50400459fa3fec8c6e8826020911e150b640c0602ea21a391a3c8c8e0324032b819b40cb6066f11d59439027ae13de866e4338232380c980681068525118200210188bfa38ae0a9c05520218038c80800c74746470328c0ca8065a065d819a00cf0067c06830342c0d1c0d2b23a701021191e8c92464ba19201926064c067f034a80cb00cce06998345c8eac846c077fa3f2881d11d4e08fc890a62834603a228910251ebca942050dc434820022cfd1ff6054105a3816985f86174a0c8c0f8a43e10400459fa3fec8dd288c62398b1bc50a82071405a3816988e3805d257e1a34191a0e8c8e0324032b819551c5a1c640b3f47fd91c708c028c06238aa3238195c0cda2229811d119548648066f1187113de84f245b311c2116fe2e9a0d1c8d1f464703258195c0cab22298474829622cfd1ff60654033701a381a56047444f7a29a816cc0c2745bf0ba6829622cfd1ff606544655232ad0cac8c8e0324032580c980ce2066f0347c1a5e46014603027bd16cc0ba645bf027f914be309e1c64052c50f8219195f2a8c8e02500195023a411f911fc852c459fa18711ff6466a233fa10b8086046a1078301c300ef80ef350f821919191e8c9243252325d191c06480649832580c980654065d819a019cc066003360338c0d240658066d8345c8c72445304f1903a008e887864230014446b34355f048521260123c851e029f229188d5009fb03bd2293c1de489da04e3a271914d685be031c022685edc14b1167e8b7f04bda2d3d13b40b63135d4451234c2287c1e7407a207a5a387c81d0918243e108fe4a7e861807ebe95051f9602f2808b088af45f7a1110112c450b45eb024ac0a7c8a4604e99135c1e4c079a438703cb8173e441143e10f3b477da287c29fa18601fafa54147e580bca022c222bd17de8444044b1142d17ac051e029f2291813a644d71e4f0400459fa3fec1ffe054e23302101010160b4702d345a9877fa10018c9e4514631a2fd7d2a0a3f2c232722918149e0bca0457a2fbd0820089605eb45b1850f8f3f847f3145129fa46344a828fcb00a500a4f048f213f05bdc04584457a2fbd092c088e22d282ced8c6e8adf041da386859fa2d98258410011ffe19ec086508fe461d254148a2894fd0c300fcb008b088af45f7b142d127609d3031f0223814ae86d046d1234f80d400db308f3834fc20d047da180c27ba08028eff478b314dc89e28458450f91504111e044802fc22fbd103c89b6034f21a850d488d3e0351035280d8c0d9e07038379911f43ff9164c249a167e8ffb02ea216845d3c100111ce08e6041f116c08b8a0fc60719010010a588fff077fa3c5988a244f1629b81fa114360a1f022c222bd8b7e0f52479fb1504111e0448044b0301817de979705eb03ca9148e45d546470327c0cdc0432420909ef8200214b11ffc86460653032b819ae04084876213991394882605930de600a681d08184f0eff62df2286c8b7e0fc60719459182360f529fafa54148a28bf2c05e501161115e8a4605f7a1110112c0bd604e99135c79541001167e8ffb07ff8201c0b480b4e021922e990ca0864c0d210400423f221f810fe070c43882286c8a28bf2c22752fd7d148c0a4f05f7a2f280e1c8bd689af0b36426825b9c375410010802852c459fa16811ff60fff026a114188aac8bca05b1817e11be48df3437d237dd1a7c06a00351035280d3c06f006a981b041b6c06ae022c222bd8ac08c8e064f819a00d1c043245d32207c08240b7b040f213590b60885204298227c13b40aaf4779216f04cfc100108fc8ffe455b01918195c040844852207c123e112a0800847e47ff3151d191c0646065701021121484120593026c9124c866a464b0cb7820023ffc193e06680219210484d9437c9223914e61ffc8446029623ff9094204608a0308fe5571118a82d0230e91aae86ae469f0352a27a423f918748df246f9a37d91bee8d3e03500351c1a94069e0355035a81ba606d406ef01ab843801068029f21161115e892b048f24370113c0b3b48aa831ac8bb423f910ec15050a7e8618008b088af429f224ac11fc891e4adf85990127711260800847e47ff2222c088c406e164c04764493232a90c9032da0b408c3a46aba1ab92b740d3e06a501de10de0070206fb98c89fafa541429fa1860022c222bd89c223fa11fc870c470dafd7d2a0a14fd0c3001161115e89bb02240944829f4335d0cd88c8e032401950195e445308ed052c44ed1134123d0136220580a4f0a7d04be09cd11370a590400432f033481364841209610c7b22ed0c3a458711279895a8a6e059582ca88962c4b850e021a790d428d3e0351037681c0e10de0b3d0c3a53a40678c891e18a002cf21669d29c23f93a96091e50e01b30859f237691a7c069e037808702247c34490d148c8e0649819500cb0445311d70d3e034f21c0861d311fc43802748224781679167c912c02fc22fbd0c680c7b10f5218b922e836ce080285a046ed21bb91bbcb6d8069f01a881a8e0dae06db0356c1bec19024457a47e05f7c1a790d429d4b469f01a880da40dda06f90381c0b3c85f84af68bef842f8216c204421ccc14c2c58616a2dfa108587ff122365486437086a1435221a881a940e07646504004657a19610c900c9303360324808108846021009cb823f3114c08ec88eb445f811b048545d0808fcb5f80a5908fe45130fcb0616a359a10dc087a45ae8247a5dee14fa1874a2f445e9818f8317453f42a0a04584457a11108828441a1e3d04004323032b8883c102208fc852c425001286210c10c2218cfcb017de85f02de7052c4230910991954865643240193019bc0d2f04f7214c8613c11f90a5884765d8d0128014d4090a57b53d4c823f2d94008ec88bf1215052c432331045191c05320695bd4c847f211204a248bd20c8c8c9246470324c197606680667012c139143fec1ffe431a21f5b0f940e508761070d03be81e160e72078381e111dee078117ec01df90f0007864645903a0597436e00c7a30d806da20efe61bf30ca4112c22be0ffc0ffe47e903fad1f64c0e8876f0fff219d10ef187bcc3db471b10eac39843ffc0e4843ab1cd70ffe565d0db8031e8c360185110f4d876638be08fc88fe429623ffc87560e4b07278395c1cb40e620733039a80e5c872a4c2a8db4486fc891e448f82429119604a00499047487fd83ff91fb40fb647fbab2e86dc018f461b00c1ac86fcc3ae45438ed40553414b1562284b07aeb0c8b057903f3c0e8c435a21cd90e8c86770e4608fc861c458d02c6c163c076e07c78b4087d7c168118748b5b02d7017880c580c5a05a90db447e5afd7e1f1607e84200a16816dc018f461b010e09129c094f0769a133986fc86c1444b2fa88a82822bd112c0fae423f214b1167eb06b21b9a23fc0a382cb553912e46d16d412c208fc852c430e2232c121484a0023a2126886cc8a9e02a40f6b118761842167e8ffe455322b5d150e05c0169f061c61ad83129562286027237225c0a590a1b050f90d581ea6d4a2869e435161a6a3e3c59741f3a1e9687a059750fd6165d0ff3823f218718676858c058d02c6c0b1c0b1e03b703dbc0902090607d7a3f896da22d0a57e190ca43ef4b2e83f4503a03f443ff97e5815051fafa2fbd115e8bca05eb0225815968ad7459182cbc16768dda4a8186ee847f2355d0d588d5b4357234f80d400d4706a5035a80dd40dee06ef037dc8598247a08fc88fe429623fec0ffc0ffe47ff81110088c42fd607401c900f820ea30735a3f881ff40feb477783f8c0f9c0ff747f981e1915e4090a422c2126009410aca08fc88fe430e23fec0ffc0fff21652163016340b1b02c702c781c6c074803b703dbc1f1e0fd247eb03f691fbc090603982bf500f008faf47f12db4419162d0a4add2355d0d588d5b43572287c1a7c06a006a3835280f408d6a0375037b81bbc0df717e1824790fbc8b2b0ba48b3b823f214b112148498025003bfd11fc8ffb03ff03ffc8544072403e083a8c1cd68ffa07f5a3bbc1fc607ce07fba3fcc15e4045846aba56e91a7c0a72050d8287c1ad40f5e47a5a247908d80474422f0231825e68b2b0fc50ffb03ff03ffc6eb0acba1b7003068851a0e2f03ee03ec95fc60e8703ed01cb91da60f8707db23d3d08b08a1b2b75052c459fa18711ff607fe07ff23ffc60d6421142d082d88150e06104553231b81876391b4293031c80b2805fe030102da80ac488cb1851015a008e888d6211e1091984d48e4607fb3092873543fec1ffe425707258393c1cae0e5a0731039981cce872a47292322c12fe0a4f1583a28292532a3151b370401447f30925110c0887070f21c457d4208ae44bf8293c09d4a25e1aaf0c8b848f23c30a9022bca11d41ff81ffe0fea071d01d280ee00f930731afa754afaa1460a5889da4aa507fe022c2355d0d588d5a46ada1ab91a7c06a003510351c1a940d6a037801c081b2e06c1036a037781bee3653089801d18843e0fea03b803e4ca43c100511fc85a0461d23e2c4b34091e47e78521d0c5c894e04a901d910a4227ca08fc852c459fa3ff956228b4f4320815200b800c2b4553218000abc08cb05692126823a42cfd0c388ffb03ff03ff91ffe40fb20e722efc0bc00c460623838f81dc60f9603fb23fbc0fe4873247d9a3c691fe48c8b05790278815ce41e3208d83c191746ed4a0800847e429623ff9088c088b020421919191e8c9246470192019260654067f01960121484a00475a126812642b5a0800847e429622cfd0c388ffb03ff03ff91ffe417b45f9018840c440722074f83bac1efc0f9a07ef81fe0168c0b4b030f01fe90fe8873447dba3c790ff88c8b05790278815ce3f6345cd02e8c81f8c0e642230222c081086464647a3249192e8c8e03240324c0c9806540334034ac0cb00cce068b8f53112148a5f0299014d014d404980475a235808d8093207ada286c7f14bf2c05e502fbd17ac2552026903cc9135c897f05ef8293c12a6099e4b73bad683f423fec0ffc0ffe47ff9053115cc0ae7071781f701f648f6707d781e290e5c8ed307c383ed913c40c8b20aa1058c82363b5281f90400459fa3ff90ac0088b020421919191e98f44647019200cf00cee055522e182a5410011ffc8ba32074303f181cc8d17444590e58200211f90a588ffe6099a2e8c81d0933a207e234490d148d176073a32381926064c2081819500cb00c97020422228111608270787bb5d820023fec0ffc0ffe47ff88e5882348e2603b301ec00f7087bc43df039591e1e8f6745790322c13c43b5b02042222c82363b521ded098f81cf0400423f214b181fa898f099d1039d82064107433c233cd191c0c960323032b8195604085d8d0209ddaec2cfd1ffc85565e151c32820023ff91f5e8f175dad8222c2044d5b42674ef620800847e459fa3ff91166045a074b03a781d0c8ea2447522b9c0ca88cab4647032581a240cf31128a482c59fc3c59167e861c47fd81ff81ffc8fff1ef6a2ef817940bce02f30ffd912a609ab04d5102680e4807fc03e083a8c1cd687c007f103ee91ff40feb477783f8c0f9c0ff747f98c28015ce0af21e6c2152081783f5f45cd02ecc62c636d1524f0400429622cfd0c388ffe47ff8286c143e0f5e47a5a12b8081086464647a324944b28c8e03240324c16fe05be032a019e01944066c067f034cc154e8c4a455d814907034056a44e3889b8200214b1167e861c47fd81ff81ffc8fff2034a17e817ec0722074f83bac1f3407fa43fa21cd11f6e8c8b057902b9c7ec68b9a02fc2fd7d1be486fa450d8287c1a7c06a207ada1e910d3c06c10257086e00810899f43232323d09700c8e0324034ac19c63d4c452f84fe8200223f91ff607fe07ff9005c808c8e26039f01d980f600f6e03dc21ee80f7887be072b23d9d15e40c8b1dad81021103e04ae079ba287c7ebeb163147ca541408b088af4485824ec113cbb2a1ffc8fff200da1510095c4021201d8b2e11736402e03983b6b823f218711ffc8cf24679a1920192c0cfa06558ec6877e88b1a058f0ac687fd81ff817340b9b1db5a38d80e90076e07c783f491fb4afd40645bf5f850f8c2890f40079e559322e6ddb5c1001167e84085fbe9183820023fec0ffc0ffe47ff82b9815ce0e2f03ee03ec90f6807d8074381f681ece0faf039723b4c1f0e0fb646458ffed14360a1f07a7a1e797f9404ae08113f5f45cd02ecc62c6357d524f0ffb03ff03ff91ffe3e2a1fe2a2b9815ce0abf071781f701f6487b403ec03a1c0fb40fb707d781cb91f748ed307c383ed919163fd71fafa2e68176631631abe895f5493c100114360a1f07a7a1e797f9404085dc10bd6908c2046c020b2fc68835c2cfd192eab66432602e6caf3410010a588b3f430e2fd2c081086464647a3249192e8c8e03240324c0c98066e033c034981a560ce3032c034cc1a2e3f735fc52286c143e3fa35fbe82d3d17e60bf61ea621e910a6413da08fc852c459fa18711ffc87fc07f103ee91ebc8f4b45a7a312944b2854802920307c146c0b7f0553a27f9150c046c060382429117e27be167e8ffb03ff0fdf0169ebf7d039203a8c1fd68eef03e703fdd1916fd521736fd9a1ff607fe039103a7c1dd60f9a03fd21fd11916fdbe1ffe073403972ed6c735c2cfd1ff63f545fb322e6817360b4f43fd22bc9fafcfd8c76b60faf56230b3f430e22fcc0bf4f20a0bf08df2437d237dd1a7c06a206a501a780d8206ae10dc145a87fd81ff01f748ffa07fba3fcc44b28af21f961ca487fd81ff81ffc8fff040f8151077043f19039201ff00f820ea30735a3f881ff40feb477783f8c0f9c0ff747f98c28015e43f241f96017e11734316305d98db444afaa4d21be486fa469f01a880d3c06f00360886e0a43c11f914360a1f07af23d2d5eb48461023601059121497421935047e459fa18711ffcbf081f7022c68163c0ac6433e233e9191c06480689033c8169e8b9b5971052c459fa18711ff607fe07ff82fc817e605fa05fb01c881d3e0eeb07cd01fe00ff487f4439a2f20919160af205cd017e11be486fa469f01a880d3c06f00360886e0290e8a1f03d2228d808c204f6420b2337d192c193a167e861c5f6b232381a24069805a7a312917360c1b46bd047e429622cfd0c3887fe07ff232680ca80678033e0342c082cacb84553a117808c4046105cd02e6c0b280b4f45632344d0d1486480649819800cd80d3b032c033dc1a66090a4559a3129093004a00567815a0159c0c6e02930190018ec88eb460d0183811ac30a2025f09b487d3aafdb7d150ffb07ff8384d15e41c860ffc0fff071d01d280ee00f930731a1e591eac897f0527828291b348d9b469f01a801afe0d3f10dc04d087fd8f9fd0a7010134645838190f308f5a4350025fc1b36282a1ff60fff1f3583fd80e42074e077383de80f980fdb07f70399d0f308f5a44bf8293c1414ab0746cda47790dc4100511fc8fff02fc237c91be686fa46fb237dd1a7c06a003510351c1a94069e06b5036680da006f003810354c1ae406c1036a037780d5c365312cd01d181f163e411f238f8f50884088604570e1382d0230e917f60f3343d72293c503c10050b40894e04a7899e8200a23f9123c881e5f1a21eb11e5e898705278a0a861d23ff9156c062e42cb01484125e853e4449a86e0b70c100108fc8b3f430e23fec0ffc0ffe47ff828ac145e0e26039f01d980f6007b843dd01ef11ef607be072b23d9d0f808af2064582b9c76b6040842a20f7e917340b9b02fc22d3d1be486fa4689234f80d440c8e034f01bc00d820c9a10dc01059290e8461050f8f37829621559471a0cf243240326c19a40d27020b2135908c40461029a294c823f22cfd0c388ffe5e978f76914560a2f07b983dec1ece87c044d922b9c0cd0a542464702e7c1736c56e08008b3f430e23ff97a903dbd42f001784188c0fb345738f7010cd08cd2433523359191c0648064b019300c8c0cae06550343819f639dd0811052c44d9229884d7c1fa108fc8b3f430e23ff97ad085441ec48f6b916340b1e03f70ecf515948b9f790b3da807e73daa83ff094647ff42cfd2414f65e0a5887fe07ff234490d148c8e0649832680cd0067c068583338082ca72242310f5d01474945e7b268c8e033c0f5d02ab43ff90c8c0cf61eba08d3577060cf245598192019f42b1e167e8b4b05cd8ecf47ae08c8e066581a607ae8f5fe147416520a58861c5e1528e3419e4b75843240306c19a40c4a451d272287ff22b9c7d741a880d4286e20a588b3f433c034ac15548b8612aba14d0615410010a588b3f47ff210210c8c8c92464ba32381926064c0651819500cd0068c0695833381a660d171391214c870888a861ea60ed00169e8b9b1d9eb6e0859fa187117e605fa184f0400429622cfd0c38851c1e9b826cd136489da02f08134919968cce46470324c0ca80c927a610400433423349191c06480323032a8763410220800847e429622cfd0c388ffe5e6aa1200090204a11e772f40c7a2e85e002d103ecd79ba8ae7064701918081085441d8d2f24c563c3f3808008b3f5db5810210c8c8c8f464ba32380c90064c06958f3751a540d1705cf82da831e8acba1c8d8610820022cfd1ffc8b4a05a58168417363cdd4647019180d30040842a20ec6919568656464b0193019e60d2f1bb70aaa820022cfd1ffc87fc07f903ee915ce3cd842d08152079ba8c8e0323010210a883b1a519a0aa7832a032ec76340476445f84b0820022cfd76d6f32608008b3f47ff2f1a0798c07fc03e003f881fe40fba5db582b9c0810a25945b322c58200211f90a58861c47ff2f2c514560a2f07b983dec1ece8ae71dad810211054095f084da3449191c065403343c10859fa18710ffc0ffe5e4921780188c0c3e07d9a2b9c79408c8e033e0342c158e8564454305948200211f90a588ffe4323032b80810890a42a2020a809400ac7423b2cc1467d411f9167e861c47ff2f20d16340b1e03f703ebd767a8ae705cf81591169e974c0cf90fce7903238d0c290400423f214b1167ebb6b02042191919248c9746470324c0c980ca3032a034ac0cb00d33068b82429169e84a005cf8257808ecb6e011970400429622cfd1ffc8b4a05a581684784c0f6707d783ee977e80b9b1e152f11808108544041502aa9170c3c4a4647032b80d30106b5bac212801a5e8476432606568296219501a56185e08ed052c459fa18711ffc864646492325d31e88c8e06498193018360b8606518195019760d2b069b834cc1a2e0aaa5b70031290a880abe1c2201904592e18ca167ea34d4555a2e18c7a4100108fc852c430e23ff915ce05481e07a28ac145e07c045cd8ed6c469a84084679233cd10540648064b0334819562d1309b10400423f214b1167e8ffe5df383f8877e80aa74555a15100b7c040843232323d19248c8e03240324c0ca80cfe032c02429094008eb424d024c856bc100108fc852c433c233cd191c0c960323032b8195604084485220a90e4c100108fc852c45cd8ed6c767a234d4204219e119e6882a064703258195c0cab76bb0400430e23fec0ffc0ffe43c1238681e160e72078381e111dee078117ec01df90f00077843c323bd80e700f0607850322c15ce3b5b02042222c0a883bae45cd8152060e2234d583584ba10cf08c8e034c0dd6118360c4a462fb547823f223f9167e861c461d23ff976d63b821dc1a2f28179c05e61835a2d3d17340d124345217e1191c0c9306f9237cd193406580699834f80d4004164485231291ad4070203830118408c404980637018b91de68efe448f216580a428e727674ee02117c2f5476350b3f43ff03ff976e40b4f45cf8c1c4469aa39b467922ff80c900cfa03432517829621ff81ffc8d12516ca3238147494660800847e429622cfd1054095f05a7a34490d148c8e0649819500cb03b1a023b2128048542cfd192ea259432602e6c173e579a0a58850c050b07868296213b9cab415a0563c11f90a588fff0651032a8089c84a0049908eb82962d941094008d7032a224d9191c1972173e060116d706481a270ffe47d7a2b9d2a6410010a588b3f5d9522e7c169e8d12468ba8b65191c064c053181950192e04764231040891cb25169a9985a082d023ff9156c354045c5817a82fc430e90c5c85ee6a8305960290b3d082d022e3c17262fbe6a8614b20b4086bc06cb013e113e68b77096d0400423f214b1167e8ffe5d5b03f2c7582090a424c0d940094004084475a11d90c8c8c8f46492bd386b10049a0499011b0191c064806498328c0cc406680330033f8199c0997510a025f909a439a70465a17100b840af61d718eb811d0e8ad742b62157015741362735a0f4b450d0f5e847f23ca967ca8f5243f42293c6b34355f029f2147848f423f90b408c3a46b50361c1b1e0d9206cd01bc00e04091e44d3027590a0485b045f1027990c5c851e0609017a1a6541001167e8cae432c2323819260662064901a28132ea2bf73050400423f214b1167e861c47ff223fc123e0446028e0128411d68476446b01178117e049202300e8f17488866246632331d191c0648064981918195c0ccb066b834481a360698066901a700ce8040856f8020ec70de084602100e940136684d844a98255c09a48b4f4271017b013968b7b05c52291814be0a4b060d0312918bc063242ff0e9bc74e0913043d623d191be48a1a069f3a529d330f9f8200a23f91176073c473b2286874a484fa469f0d969d31a3cfd14343d4a18748fff072fa3d491f768b0e1d29234f81bb40df202cf22cf9352e9ff602cd0870021ee18ba1af60d9a5e7b052c459fa18711ffc8bce02f303129169e8bd705c5231bc0c7429ae0800899751548211808108c8f43240329c46dc10011ffe0f9e43eb23a1c0fb4072e43cf22c38744c09975154821181e9e8408450d0d6201f74aedc5ad9ac2d44380b6061ff607fe07ff23ffc0cc48cc64663a32380c900c93067b033ac19f406800559815d00ac885e673750400423f214b11ff607fe07ff23ffc0acc39f31ce821989198c8cc7464701920192606460657033d819a40ceb067d01a0008108ab302ba0d94012148446028e0e6e90bcc09571367052c47fd81ff81ffc8fff0445825580998866246632331d191c06480649832b819ec0cfa034301a00156605741aa18100108fc852c43ff03ff9121484a0023b220ac08c40ac7456322f382ca4100108fc852c459fa265d0998a214115f88aa412a639bd0204212f0108c365005a7a23ad0d1484a12e97358807e58e6c47cfc11f90a588ffe42230128408ec8492023002a2856341fa1162639ad03a339ab82888287879b4d6686abe2dfa1bda0f3f8200211f90a588b3f430e2298c0a640a5a028e028e811d6884602042323d1924af4e03240324c0cc00d3b032c034cc12fc890a462521708170e049a18ed0400459fa195119568c8e064b019181a2406646a9f1136169f0401447f2168118748ffe47ff82ad81d2407ec02440313c1cc48fa252cd237691bb686ee46ef234f80d4006a206a381a781b5c06f006a9837b81b6c0d5b06fb0870020cc35414457a11610bf0844a42f522048106c05a80557a2b7854dc1538729a3947474783b6c1edc0f8e07eb83f7dbc8428a81cf60ecb07b103dd81efcde420800847e459fa3ff970ca85661c8e22038101e08b2045981168120e0484074b03a5c1d3c08ea432a232ad0cac8c8e064b019301a2406640679834bc132ea214115f81ce9169e897702e202e1c1cee8aaa5bcb02868150c0ea25bd2074487c5391a8eaa852c820022cfd1ffc8fce1c8122528094c080a05a7013310cc48cc64665232380c90064c033b033480cf4054a0555a2aa9157e0560135f047e459fa18711ffcb87c1c788e3b9111609560266233190c900cd204d7a1359177c0a2b6f21061c431201fa9bc84100108fc861c47ff2e32914560f730240012086c0435eb5c6a02aa9150e0a86055f81580710cb7a306470265d0c8c0cae0689010210978428671a43877132f0ffe433123319191c064817a1233480bcc43fa08008b3f430e2de410bbc0bbe03a601688187c38b95c3b8265d0cc48c8e0323032b870de10220800852c47ff2e219191c0646065701021712a8caa4655a19590c900c960326033481a4e06640679834bc132ea2140555a2aa912ec07a242b002a181eae8a1a026c23ef90c0805321bd2030ac7f94100108fc852c47ff2d94012148446028e0128409b088eb4669221180c900cc6132f0ffe4651819500cd006780555a2aa90ac00a861c2204d8823f22cfd0c388a2f02f0b790820022cfd0b88042402042323d0c900cee0a950400423f214b1108e042404cba1991192c0cab1b28386487e73862848521284475c1001167e8ffe5bea8e0dc707e866246632199119948c8e0324032580c9806460329033481956067a1c2022b9c6a948556567182528094c0a861c22026b90ac2135a0a588a63051b01471bcbc3b49bf341001167e8997426628850457e094b04ab38148200211f90a588b3f47ff229f814fe054007af81f181f0c8aaa4573819e119e48cf3464701920192c0cae033f033e81956381a04852111809420ac642490476823f214b1094008eb449901268569c10010a588b3f430e23ff96fcc8ae71aadaa6e4177c0bbf02f001784188c0c3e1bf7210900810864646492323819260ca3032a019a00cf00d0b032c01559150c37f342230d7dc854c14b10ffc37e5426c214702ca41001155686784647019180cfc04084210856a87d9b56d820022cfd0c388ffe42e2010900810b5f5032322d3d191c0bbe02f003ecd0cf80ae70ac90400423f22cfd1ffc880e0407822cc08b40e960743223a915ce06544655a3238192c0d120332033cc132ea2bf0555a17105a7c38c9bc8436e81b7e070202ad108686f9237dd1a7c0d4a19e72928847f21679167c8b33059904461123c86a20495014781b2606cc1141214f909f0850013cf0b0f6e53052c4663219910c900c96032903348195604d84531828d9bcbc27e846dc232c23b414b16eb08c2a434c21904191cdc9e08008b3f47ff2d7786c0437541b98a10080a880862044582558155484cc4331233190cc88c8e032403258195c0cd7033b01a601a740c9b0655834b8082cb76d1b2423f186c06854a45c33758845f03f1808fc852c459fa18711214854a4250017100b820b860475a24c80934093304e5867a50a640a3a063b0c4a82962187130dc30aa18c416520800852c47ff234490d14b5f546470324c10bc06540331019a01a4c0d2b066708850457e0997510d01090108c04d2055522aad150c0abf02b00136114c60532051d023ac0c080c2b1b67b64887e3371986ed237791a7c0d47037801c081becd9266b668b335db90b3f47ff219881a4c0d2b110a08afc132e8b4f42e202e1c15548614454306049b860d7ac6e140b3f47ff2155915568a8705a7abd090b880c8e033109979b682218c4578864646492323819260d2b06998db656dc036036c910b3202cb1d878200a168118748ffe455b01a781b740dbf0381041a10ab41706435623569248c86a0035102cc8166e070606b3037ac0c5c94b50290820795c60045002d822f78a5dc2cfd0c3898f44c220312918de0c1b6b3d36b76c910dda46ef234f81a8e069e06b50356c8344d51447f4db29ab6cdb31162c05880fc50ebf45878eb382002d9090cc486644647032580c8c0cae0655834b80810b67f5b5ca3e2c0f6c0fc703b636af9b01adad40eb485881f770ffe45430611015549dd24300af428200211f90a588b3f47ff211c86ca0090a448f8128411d6847644238117808c00aaa42a102a1c169e8b7b03a3023f96ca8091e46b521ad91ade8d3e0351035281b940dce06f90371c1bc60e0a02d0230e91ff607e647e583eed0af4170642d82d0990b6c0b2a647d0400423f223f90a588b3f42d023ff96c90b65004852247c094208eb423b2211c08bc0460045f82aa90a840a8705a7a2dec0ed807b607e383e2c0e8c0fcb079fa3eed6ca8091e46b521ad91a7c06a206e50371c1bc6057a02d8218285834cc3181a41e713ef88a1a0f4d21bb0a5908fe47ff22ad80894091e445188ae8937170687fd83ffc1cbe8f8b03b60d6b43f34100108fc852c459fa18711ffca214115f8265d169e84ba02e2012f0170e05c20555210210a840a86055f815800c8c8c8f46492d620191c064806498328c0ca80668069d81960199c0d3302690136114c60532052d014701474090a44658312909300476063b22cbc6c06360a07e383e2c0e8c075a48d90fbb87fd83ffc1d9c0f6307bd2395d43563aba304c1d6a08008b3f433c219e9191c064c032303448199422bc6a9f04a06bed08cb439304a11215040046892345d191c064c03310325c4578040844ab04cc820022cfd1ffc886302ab22aad150e2f42464701988132e85c40212294b87fd83ff91ffe0ae71aada218c4578864646492325d191c0c930326019e01a560d33068b8d7116b8c075e439321d481d5e0eb66b6d0b1607e335ac87c581db1ae0453992fc423ea1ff60fff1add23f690e60a10a1d6d0fff072fa3fec0fccb5ae5ad6a2c583ad423f95bf4359a059f22cac48f4d6b042141d6a0a588b3f430e23ff96b38875a42c403eed150c18440553231290a90064005a7a1804615c609875fc170856bc35a90d6c8d6f469f01a881a940df2037f0378c1c145b2608028d6a435b234f80d440d5703508c4f0457c2cfd0c8c8c974c7a232380c980662068b88afc132e8b87169f08fe424c0242c66bcbc9e080288fe46ed237791a7c0d47034f035a81ab6081e448f22238457414b11e2c84ee1aad8fae861d21679167c911843510378c1bfe126e061ba319da9641b491b4eadf70da92e9145530400459fa3ff915ce22591aa5219e10cf48c8e032603448199422bf04cba1331169e8956226d0400510d8b38c20443188615c34f86cd412601216c0d2094251d61bbc2cee226005a047ff22ad88c4c23f90d548d56469f01a800d700d3f06b5824790b2cd4c617dc8b8b0bf104014425822a8103c882f125f0c3a459b218b9470e375a1e9eafc61ebd0c3a46f9237d91a7c0d47037501b509cd423f918748b321a600d4500c5c87024705234f81a9433682a3708fe5a85237c91bec8d3e06a3835a80da8091e4290853e861d2d3c115b40adf05f722fbd18d4053e4369236991b4e8daa469f01a800d440d4a06df81b880de00dcb035401ba01bd60ddf02bd049b9a48c23f969aa053e4369236991b4e86d446d5234f80d4006a206a3835281ad40d7a06cb81b581b960dee038301aa00dd00deb06ad8377c123c891f68c50401447f23ff9156c05210290024791ad48d3e06a90355d989423f90a7c86d246d3234f80d400d6a0383024790b2c18da080288fe42d0230e91ffc8ab6029b0d214123c8d6a46b5a1ad91adc8d6f469f01a800d440d4706a5035381aa40d570363037281b9c0dda06f5037c80dfc06e006e38378c1b160dbe0705015e80ab4062e4b648d24517c60bde056f8269c0b6088ae4dcab3118200a30e917dc94bb4633018d010960b3e421e22c5d105e0832160f040142d0230e9123e33ce469f035381aae06b8035e01b181b2c0dab06e5037381bb40dea037b037c81c16346244258114811540adf021e22fb917de882f02db024bd0b2c062e59bd25b943824100511fc85a047ff22ad8115c844404170249c092c0448021e27788167c884e04278d10d17c60bee45f7a16d80bd4b40c02d8237891bc686a0035101b201b1409a613af05a0461d23ff9156c341d0317238191c0e8704435001a881a8e06e006e38378c1b7c057a02ad02b8d17bc05b043ad2d0980bf08bca05b9016e8684409f767db05a0493702db8160e2c5e0b408b7202dd027dc160ecfae0a588c3a59e8012d8681833d359fd02f2818cc07544753a27dc13b60eaa4255028d82e00885218748ffe455b02f7817dc8bef463302ea8162e8b0742bd237191b8e86a0035101b800dbc055a49b505a0461d216c10de48d470372015e867a68bca0633027dc160e33eb078728980791411f967b433e50485219614506cf820a5884a0023b23eed118c3cfe195c865846470324c0cc4068a5b2306544655a3238192c06460689019916c8c17e10c6c8c2e177705e8171805f88200a168118748ffe455b01a781b240d9a0368036e81b7e06e20378037ec0e04055a02bd018b90b2c3391040f2212c109e0ae345f182f7814ae85b042f40ce882e0c8df3437d237d90d4006a206a381c180dd00dde031b22cf90c100c0a162f08fe42d0249b85c6085b805b7018440e0c8e0e59b8a1a800d4409e6435601b30115c892713ef0401461d220bc105c08320497a35c91ae686a0035101ab01b9e0ddb06f9837f80dcc08ae459f25b2415be0b1745f723198583c10051ffc8ab6020c020b8115c84de056f817a85f741005109c04260a09040145f18114809d8a4da442b8a9a847f2355c0da406f606f9014f912560a3f045722b7d79b4cc319a04168118748ffe455b120984f1152084f107e699aaa2aa8c2531a68296218710cc486644647032581a240698069708a8c1894860e31950ffb07ff8404d19160e074733a1d790d4406a1223708fe461d23ff9156c075a5996224f82d9c911b434f234f81ba40dda06f9016791676858805972313822e654822d9c88fe47fd83ff9156c111b421b01a791a7e86a1469f01a800d440d5206ab81b481be4184246bb0381c093c093a045721129502891301fdd08ae4417044a82870289c0a20051239e1047218938cb6065928a7605370cc107d74192065543fec1ffe0b33197f23fb964fe399a64f8040159720548165ea882e19748355c115c5b3a0802b17218d3220791a7c06a446a7037c81a94043c46f30266cb83434f80d6006ba18ad3231869f0d4e8200a3ff9156c04260427824fd1aec8d7743500351c1b7606e12d79040147fd83ffc14f41013464581c091fdc0e6747db234f8166608a306ab8c4e98b94548165608b331f5d05a0461d23ff9156c0d5206ab81b481be408ae429f21129137604da0290017e117dc862e45c5838190d4006c8037c15e78200a14b11ffe32844537829cc267489e204ef013c0142c0e660397239495d26072a594f0c9c98ad4100511fc8c3a47ff22ad810960937043d235391a9e86a8469f01a800d44184a576ba365c1ba606ee04178106013ee859e459da319c0afc2cba1ffe3227193f239990fb488a363b1327b47d72228cb6743eb90802852c47ff8c8f064d20728450b0c9b91a7c0d4e043d2204843dc3ffc62b42f6c03952ba487294100564c20b3b46ed237791a7c0d47189db1a68200ac94062c20401461d23ff9156c0d5206ab81b481be408ae429f220b8089489bb0635b23f8200a30e91ffc8ab618ad2c4e51a7c0b2a06a90355c0da40df20457214f9105c044a44dd8c5c817dc85f00c5d16ce50dc221b862c6069e43522c5c81a7c0d4a06f903798b834238849fc30e91ffc8ab60369037481be4053e4597231a82fc423f90a588fff049d8294c14ac052818ec0c7640e5c872a47292283c5d26072857a902ced64288d3e63f9040142d0230e91ffc8ab606dd036fc0de0070218d3215682532062e420c020c80ae497064633818d017bc0df342d821a801bce2dea08028ffe455b035381afe0df218f122048083031ea46f12378d0d4006a206d781b800dbc055a5e8b12990b8322fbd133c8e0645ef01a800d7c263a08028c3a58b9021dd0c5c884f031a0c6b8253217e2638ec75e63241f6a1874b1c007a7a1e515d26077e50dc2c58c0d3c86a1469f01a881bb40df2070386a2059dc14b10a180a0f050b03d790ef4b0b543710401461d2c68062e4062e58d3234f81a9c0dda06f901bf81676863402fc2c58c0878884f18c9a3ff9156c0de246f1a1a800d4406e0036f16bc8200a3ff9156c069e06dd036fd8b341005105c08ae46aba35690d5c8d3e0351035280de0070206ff837dc2d92c62a0b408c3a45e302f1c2260857246f9234f86dfc10051ffc8ab618bea34f81b5c0dba06df815680ae48ae245ef0213c54d4100518748d5706e703768115c859e459da20b862e42e9b0c5d040147ff22ad81c0c8e07438221a800d440d47037001a841b7c081e42ad0213c571486e1206a4a661a7c06b0035d0c52d127e881211c50d12169f05a047ff22ad80d740dae06dd036fc5e6eba160802b14645878bb04115c882e189a010050d3c06ba040f2109849fc10050b3c9ccf46ed23779084c0d3e06a381a781ab6313a103d0d5b041708ae8200abb04115c882e1898a34f81bb4312f1677069e035d2f2c87ff22ad81aa406d206e9011290a7c8520165d047e447f214b118748ffb07ff23ffc0acc0ae7112c8bddc2674307113bfa19e119e48cf3464701920192c0cae0665832d80cbc0cd20655824295be004a11858a14180a60050c05098c28061c80fee0733a1e111fee8f4747ad2219c4370886e029401a791a7e86a15765034f80d4006a206ab81b481ba40dda06ab0381c115c853e424f028f80b3c8b3b431722c3c8aac5b3961c0b0b510dc0eff8200223f918748ffe47f983d791e96878642940219c4370886e034f21a850d48aeca069f01a881a940d570369037681be40e0706f3022b90a7c9299024f028f8147605f8459da18b94628879045e502c8c16c40446139122499105412c20d3c8d3e06f9044c10dac11f91ffe0476445f822f80924049002488c238614030a5184e8e5f985101e19143c1dea14360a1f1e6d0ffb0645832287fbc3bfd4370869e4350a1a911a7c06a206a5037c80dfc0e0706f305481226016c90fd10ffb07ff2c1dc1dfea8894543812c04e4416ce50dc21a790d428d3e035101b481c0e101318320bedc1e8e8f5a43c7214a165dc14b10c38b06b15a3a19040c6030ae08008d2e51c6a325808040cf3592d0b3f430e23ff90bcc0bce159b2ac5cc69c2cfd0b408c3a50dc2219c10dc069e4350a1a911a7c06a206a50355c1b3c06d206ed037c81c0e0de6089804a6417de85f845eb02f285f6e15ed059da18d00c5c8c6e052b017b80a7c85b04b4ea2d8817a42eca078b222b9112c3035433c232381a2426d1169f2cb8596b0fcb07ff8bd410a0c0a76029e029b814e42fd045730bf505fc6b01c57bb8bf61144c0a1b180fa2bc81cd6afb40e550ffb07fbabed07ad43fec1ffe301517ec214480ebc8af20e4d052c430e23fec1ffcaffc457901d790a1c0a27028803d691fee8f474e28221884578885e15b3240851876064103000ad60146e0b27523f052c430e23ff91ffe072642870289c0a20072a4735a394d38a08862115e2191956cc9a764647030ec0c82060015ac028dc150e1a70523f0ffb07ff8bf781cce8aea0e5d0ffb057902bac7db43fec1ffe23bf1cbf0ffb07ff81ca115e41e121ff60fff07ed22bc83984bf1516662fa647e30bf245eeaaf8a5f752fb707d72bddc77fcbed07a94bdb41f8cbef61ffc8a8604630301857d434194f06341e5f4cafaa17dc03bfd144c1fa21dfe8a1b07a923eb91ffc8ae702962bead0c8c9a7655b32323817fca43a5c5a18725eee3eba442a207a0d440d5a115f2fa344c78bd9c3ad4be5d0a241d6a114408af46aba1ab91a7c0d4a037801c081bee12995ef12f671d4d2df01215047e42962191919248c8e0649819500cb0090a4250822fc23a43fec5eee0fb647dd228781e9eae9303ca22288115e8d574357234f81a9406f00381037dc24dc21ed17df0ffe4573ae1487ff23ffc0e5c8e6b4573828980e50ae145ed32f5c2d9d0ffe455b2f668b7a8cae87ff81c990a20857a1b740dbf02ad2f298296219594648864c0320018381a5e30aa1146ba6a2dea30aa1ffc8544044581184095c08ea420b263d4655437695e64377a5c762f272d9d0b3f43232325d191c064c03310345c440a22bf169f0ae24b4c8572864b0664820022cfd0c8c0d120cfe840884c58a0a820023ff94578040842a20aaa84532e8a82d022fbd17dc85b651a90d3e06a381bc00e040df630af18c91c0f0401440f261297454229c17c615ca08fc88fe4296230e91ffcae810a902322c15e409e216818bbe1093c0b3302cd024e8127c08af475923ebc21ee062e46aba356d2b740d3e06a381df90d7406d404318527c5028053e43cf21e290a340c6a02770885109542b94433121388191c19e94657188097590fae97790bb951a7c0dda176d0b3b87ff22ad8147c2ecf469f01bc0290e86c04360a1a800d440dd30377158a83780521d253206c04360a1a800d440d9f037d169d85878b7e82cf430e90da41fe7224d05a046bd836481b3409e602812281d172c262e0da40dda029f22ced147c449a08028ffe455b020790d3c8d3e06a901b485976112a18748d5b4afb2351c0da80dde533f0c3a4457a356d2bec8d470625837785728863416770c3a44518a508115eae9a46aba35691ab686ae452b034f80d440d4706a501c080dd00dff06ef037dc0c5c859e459da5b2416542c5e0b408ffe455b022bd31408d574b632e89843188aa90cc486644647032580c8c0cae0655a2b98238093f869f036b81b740dbf02ad02b890ae48b921535052c47fd8b92c5cc80fb647fba2bac11460b3306450b9b914de133a450b028380ebc8f5a458b02378e67c14b11ff62e3f54a1022bd142c0a0f03c223d695c5452120a588c8b0579027885a062e4f450b0b9680efcad741f7508a314a1022bd1aae8d5a4357256e81a7c06a206a50b50c3c343afd1d6488a314a12d8882962285c0a18133a171fa322c15e42ba3075323ac92a0a08a3115f0ffb07db21d7915d64fc21ffc856605738b868a9041c091c0e8d3e0351035fc0d420de328fb05a045b7016d831b4b8a5187623444eff05da4fc12384454908d35472c238d59d907024703a34f80d440d7f037f0378c186cadff186f22e40a7d0c8b16a02b85913c45b3a5abe2dec2d9d0400423f214b110c60a16112c8b13d0cf08cf24679a19e9191c0648064b01930195c065e067d032ac19942d9a121505a044d121341172c0b770b610dda4377237791a7c06a206a381bc00e040dff06fb16c982962283d159c376929041bba15e42d0316ba0b6045b140eff4200211f90a588b3f430e23ff95af486784679233cd0cf48c8e0324032580c98064606570332c19ae0d12034c0326c0cbc0cfa0655833284578090a56cfa299814b60a16050701d511d56852816d4010210a88088a16d682d3d12b6041642490231c15968eb345e581798161e0c4a44d18678c399e8bda044b09ca82f6012e8138e84ca44ab09a3859fa25cc089804ca44e32272d134685ec04ab8b4f8200211f90a58ad9103aa2128411d68476445f022fc092404900204221196b4410010a588b3f510d0881413b62ce20811275b0451022bd1aae8d5a4357234f80d440d4a5a8708fe424f0166821ee08af4b3228ab06abc100159c618d502042896510c61d6a176e15bf0a3a234f80de014874360a1b090d440d47037d01c00b64c14b1167e8ffe44cba265909dc09624543816d0565c11f90c388fff058d02c6c163c0481039822bc85a060eb65681219e119e48c8e0324032b80cfc0d12067d0b4291aae8d5a4357234f80d440d4a037801c081bfe0df72d930400423f214b10c388ffe47ff8b3bd16340b1b058f012040e608fe24579027885a060eb642860b4090cf08cf24679a19e9191c0648064b019300c8c0cae033f0344819f40cab0665087c05a1495ba03c02b44808108544056321050104e04cc453384768200214b115240ad3421081080132e8a6711d70ffe4457a1161112c04440569a42a456345768b5943ff959702c9643232323d44b28c8e03240218c0cf80cfe03c025414115e8458444b0111015a68a9e158d2ba216270b3a8b6748d1145468e0a15e409e203f42b24c2d640eff5670075a8c6f8ffe82662256c5a7c100108fc852c47ff2218c44b22c4f433c233c919e6867a464701920192c064c0653032b80cbc0cfa0655833281214a2b90250823ad08ec88db445f022fc09240490042302b2d132e89964543813b84b1428ec29f48a8d5b34166085243ff90a8804300aad047e429622cfd0c388ffe564b21919191e8c924c7a232380c900c93065d819a01a6e0d2a032c033381a6606104485231290b42051c022302c9c0c8206325391218002584100143e018d408110401447f230e91ffc8ab604c7853f42b7e15050c30022bd08b08896049d824dc093c08a2044f011100a7c851a15ea234f80d3c0d9206cd01bc01bde1487440f24a640d8086c1440f8223c08340833035001a881b2e0d9f06e981bb80df40b3b485725a7517de8b23063582cb90afc04f405eb0abe00c5c84fa46370279d141484b81449814b11e2c8f2a44ed09b64501426ce31aa8d360a588fff05330296c0a602c0c0735a2bc813c42c410b5901e19142c3afe080288fe4296230e9131e15bf0a82856e030c008af422c23afd112c093b049b812781144089e02220283c1426053e43cd23d791e968a3e051d8af510c5c8790469f031b80d3c0d9a0378037bc290e881e494c81b05103e06a2037701be816768bef459182f5855f00a0a425c0272d512647b60a58861c450b814280a10050c099d0af4118760c5e0b672100511fc8c3a45790ae8c1d568ea64755214a02b7e15050c30018b9115e8458429f21668112c093704510227808880a3b15ea234f80d3c0d9a0378037bc290e881e494c81b05103e06a2037701be816768bef459182f5855f00a0a425c0a24d358c354828e8a3a205d9a94a830e230e92d9c8af215d183aad1d4c8eaa4294056fc2a0a08af422c2227808881860029f228f81476062e4753a31b818948698434d23238192c0cbb03340333c4e44895315d6234f828e88bb352810401434f01bc0290e881e494c8207c46008b62096115b82d6508fe429623ffc17942b634537824ec14a60a5602940ae501cd6872a42842b8882d022bc8115e8d574357234f81a940def06fb817e117dc8b8b17cd052c459fa187156ee2b6f433c233cd31a68c8e064b034480d300d2e06252306c0c802b37169f0c3a462f018b90e048d3e06ab85b3915e422be566c16ce4579022bd2b7416b20755a3a9956ba63960c388c9251be18f4957a16ce833d257950c98086206650997830e2183838808c4a514222bc829622cfd0c388ffe45e5818c00c820c2b4695a34b9191c0c9603230344819e622bc11030b4f829622cfd0c388ffb159b219e119e48cf3464701920192c06980691034b81894ab27179f0b6718572b334549010b8555c14b1167e861c51c688d351924a2594649810c01a662b11462522d9ceaac3ff9563e2384454908e0546bc85444a09061c47ff230ec179623440d3b08d2515248d360cf08c8e068901a60169e8c1b18950400459fa18710810a39611af23249169e8c93060da37a861d225fc09a08d7f4360a34f80d440d9206cd01c081b4e05024317214f9147c279a0b408c3a463b817205f342bc813c42af00fd12aea0803040155342a9d855c405f85571a5414253288af422c23799113c088f2b8316b255b1040146f9237dd1a7c0d4a034f01ab8115e8458444f10228200a23f90a58a9ae1550224dc113c2aaf022c2223c103c869e469fa35191a7c06a006a381b481bd40df2035f0366c0df006ca029f22eed17dc898b051d82d8817cc89e60637014080eb4850c153c8a9f943e00a92153d0aab8200a16811aae86ac469f01a800d3c0d87037803638103c89a702d82223c12d626fe080285a04457a355d0d588d5b4357234f80d400d4706a501a780d740d870378037bc0e040d8e036a037dc502889a702d822fb916c405b805f3226fd18dc088f040f220ec08e0075a42962143054f2234d51a20f52912ca69d810c61dea187488a20816022bd0a7c8d574357214801a7c0d4a0381037dc0c5c8be217dd0401447f216811874aa2e53ad82288115e8d574356235691ab686ae4add034f80d4006a206a3835282d640d7b06c38363c1b240d9a0371037ec0e040d5f06e581ba00da80dde06fb8a679134c053e45f72a6b809d48be202d8218b916de0b6e0635828f816768b3e44f3024e8162e857a030882c1d140e08d344091c52859fa3ff9156c29780b590a679535c2a12469f035481aae0dea06f9022bd08b08bbb45f72225808948b6205eb0207c53720b4f42a401d6953908c1b52c905a0434f01ae81af60d9206cd01bc01bde05b045b1016e016dc2a010457aa7fc1ab6965c0a7d089e04c5a9da8200a14b1187488af43562356d0d5c86a006a3835281b2e0d9f06ef037dc17dc8be6463d831b81896093f459da16792bec8522457f013e952a489e742a4011c0103c881f03ad214301dfe8f2a4431a9bf8200a23f90a588b3f47ff224dc113c081e440f8a6e4169e854814df0a7201d4e8ea645e70285cc72c14b11ffc850c14dda63d0179c21f003bc23c39446c2aae18340c1e05050f528c7a0634d36d410011a248d174647019300cf00c97020426354152426da1d4d05a0461d22e2c0b8c0bee46f9237d921b80d3e06a381c081c1e06d406ef0a51529f214fa080285a0461d23ff9156c05f846f9237cd1bec8df7486e034f80d400d4706a501a780de0070206a98374c1bce06d406ef01ab845e2853e459da167908b0841a041b031ac0c5c8b2e4637015f852a48b7a2de915b80a82822bd112c297002fc251d12a061bea253285d60378237891a7c06a006f901be017dc8bd605f3231b80c388ffe54a9215204da28c8e033c02a9915568abb02b5233f90c900c8f0699087c018948bce1d4f0b3f430e23ff91e2c8bce02f3145883020c2b91cb0b4f820022cfd50a2894a14a01520861d218b921c631fe0de0902d298307fe05db8177051f8290414928a4d01fcc0f72127d256e82982a36e18748c8b1493a316851f0913046f9237dd1a7c0d4a034f035a80d5c41a22532a74151b708fe42450242c521a8c8b14890f9f830e230ad1a5686964647019200d30069c03190c4a82962187114be06414a390ffe543f0a36915cea3320c82610e0ffc0ffe47f301c7049f48fa34add0a36951a0880a0ffc0ae60579015d81fcc071c07d1aa36946ec1ff81fa68af24ef128dd4200a23f90b408c3a43ff0178818b40fe645790322c51b611305280a37c90df48df7469f01a881a94069e06b501b040d5c091e42672116110a4531e2532a34e13ada593847f21228122c049804858a33caedc30e91ffc8ab6063505ea82bb14c185790322c517e28ca13a08fae82d0230e9178c0bc7089821f691be490dc0451834f81b7e15ca0acc0fcb0200a23f918748ffe455b04a652a0a15bf03782379908b088af469f0352808880896044f024ec093c0d9e0369037680dec0df20352020790a7c8b3b440f8223c16460c6b0c5b014890c5c85ea027a031b817dc8fc605eb03a2c08008ffe5444a2a1c09608cbb46470191808108a924d97040047ff24ba115968a92112f867c859fa2d3d09608d1246470cbb82002100508fc88fe429621ff81ffc887e0220011040e34071c438f02bc81916129953b9054144e8206f046f321c3908b088af47172964d1a7c0d4a044f024ec093c0ae70369037680d48081e429f22ced111e051a05918386d0ac889da128f04d882002100508fc88fe47fd81ff81ffca821443f011000882071a038e21c780e40929945db8177015e40c8b0378237991c56a7720a8289d041a7c0d4a022c222bd1c5ca5934369037680d48089e049d8127815ce081e429f22ced111e051a05918386d0ac8a51e136505a05317a15384ff6a8074378234f81afe0dea026722e3c5018243a50210c3a429f224fd0a40437a1ff607fe07f3a2edc7f5c1848469c2eea08008b3f54030ffe921d24fa833423349191c064803230344819e4040845a7a2a48150e2a9a0b40a7e54222011611aae8d5a4357234f80d440d4a037801c080d820deb06fb89f81202604ce430902e3c177491300b6127b153bc09f5c4fc086124efb0ffb13ee23fb9176e3fce0b408ffb02d824a64175c3fde080288fe461d23ff9156c06f046f1a37994eb60d3e0351035281aae0d7f0369037481bb40e07035201161115e84ce4809821483ef810b6440f25304111c2593449d812780a7c8b3b463582cb9161e277d0fd10401447f214b11ff607fe07ff23f981fce8e93076f83dc81f240fd3127d256e8305206f046f1a37994eb604584457a53040eb88d3e0351035280f2c8fb252c9a1b481c0e06a405738227812761013040f214f9111e051a03c622768136686684669232380c9006460679087c031a88d364ef00fcb13a089dc84e409c861ff60fdb52702322c0de098b74b350401447f216811ff6275b02d824a64171e0f7a026729aa41afe86c1469f01a880d3c0d6a06ad0247908b088af44470227c40f4100511fc86f046f1a37991a7c06a206a50355c0da406b6070381a9008b088af480982288113e1f7c20bb06f046f1a34f80d440dda07038404c85b416811ff62732469f01a781ad406f01270016c125320b8f07bd0133920d0933b0d8305a046ab835fc0da40dda06f501339171e05b045dd23799191614fd06a507df04b3452f2459014b24b26937208008401447f214b1167e85a0461d23ff9156c048a048b012604d5205b04378237891bc68de6469f01a800d440d4a06ab835fc0da40dda06f501bd81be406be035b0381c0d4804584457a41a0099c8bba48098225810a4093b024f012e0131c903b429f22ced111e051a063582c8c0c5c85ea0c5b031b817dc8bd607e303f284db884a6076321d89136489da0334243f027249acd4db23c5a43e02aae0a58a6c713672323819ae26d103ca227684e5c3ff915ce05484d97052c433409ab84d9c1ff80cfc0d0f02cc0ad7829622cfd0ffc0ffe452d814b814be09b3433423349191c0648033f0343c0d2c0c2a45c303eb90b300ae715af0fce1349014b11e2ca6ad44ed0f2a9355a46804d9c335c13963caa11fc85a0461d22e2c0b8c0b8f0267235fd0d828d3e035101c081c1e0d5a06d381bb8202608af449d812780a7c8b3b463fa0cf823f223f90a5885a0430e23fec0a2c0a46052d0296c0a5c267602d824a640b8c0b8f03cc21339148e0d7f4360a3d691a7c06a206cd0356814148937115f0401423f223f90b40861c461d23ff9156c06f046f12378d1a7c06a003510355c1afe06d206ed037a80dec0df2035f0381c115e94c102672404c10a4049e025c02e3c131c853e459da2ee909f80c6b0317217a818dc0bee45eb0990d16360b1e07d7a3c5d15ce09b3456b243ec334498fd191c066804d98f16859fa18711ffc8ccb066b819c81a240698052722d3d189484e4454382ff81346a20147370401423f223f90a588b3f430e230e94b0aa58812cb097950de08de346f3234f80d440d4a06ab835fc0da40dda035b0381c0d4804584457a133920260444044b021483ef8259a040f242d9111e088e048f222881276049e12f0214f916768516052d0296c0a5c0a5f0635844990c5c8b0f0587031b81f568ecf03e901f080fa007d40789a96fc136686684669232380c900d12034c01a58169e8c4a45ff0c2b82d023fec0b60929905d78fa7847f214b118748ffb07ff22ad80de090b6469f0355c1afe06d2037b037c8115e84ce449d812780970053e459da146818d6112642f502c381f4e8f134793a2fb913b409b345eb11e98200a23f90b408c3a45bd816c10de08de346f3234f80d440d4a06ab835fc0da40dda035b0381c0d4804584457a1339202608520fbe02079111c259a085b224791276049e029f22ced18d6112645870f9f847f230e9163e059016770ffb07f7217707d3410050de08de2469f01a801aae0d7f06ab022bd099c885208a90ffb057902bbc7d3c3fec0ffc0fe742ee0fa38200a1161115e888e46350401447f2168118748ffe455b0254c1334251042f10548117d612994add02fa80de08de246f321161115e8d3e035003528083409ba06a9037680dec0dd6035202079089485ea422802278091004960625a5348296219a01a5609b342990c2a8330019b0097c272e0a9005ec0cee0aa6823f218711ffc8b1a058f03a381d6c8564433e294e067d411f90c388a2b0517839e81e1e875644d9219a119a48c8e03240191819e48d360ffc0b36059d87e4829622cfd0c388bbf02f083c691e5c89da04e5247a04d7c10010a588b3f44a5812981d8c876244ed05bf84d7c33ed0c98335a13968c4a4e8b066c833e0342c0b282b2e167e8b4f527121805100c24ec48f42bcc57d493051a7c069e06b501ba80de0070208098938049f4a4f6128095208307010c04688155a0b408c3a494ca2bc8178c0bee4d2d08af87fd81ff81fcc12991fcf0401526ea259c103c8450044f054810b408c3a494ca2bc8178c0c5a062982fb91bec918006a383778166c2cee167ea398169f0ffb03f604a647edc9364253254820a6c24be15d62b8e080288fe42d0230e91ff60bc60316031681fdc8af205f7237cd1bee86a006a5035e80d5c04584457a106812de881e42240227848f43fec0ffc0d5206ab8358c0d8c0d9e0369037681bd40df21258a3fb91fcc8c8b057911308200a23f90a588ffb03ff08e7509140916048589164487a07f207f3a1fd00e380e93076f81ee01f240fd203d0a2edc0bac05dc094ca3fad1f468de246f1a1bc91bcc850a035001a881a8e0d4a03530366c1b5e0d8a070381b280d48101304f3091ed0938093b0457a11590aec041a040f22a5c2164100511fc87fe029f28e8808ac8458444b024dc113c08a2045188cec15cc0502040f21e591f64852247ab2207c106e0c5e047b01d710b0c2381421702a4811b4097a1199221293490195211fc85a0461d23ff9156c096304b38112845e28456469fa1a850d48893b024f01a800d440d4a03840381c1bcc101302d8214f9171605c6051f031fc317490754872a3a247830af22a41040142d02908d1c0e86a203508378c0b608b8e1214814f90b3804584457a1068113c207a080288fe424e024ec4796841a08ad08fe47fd8404c0a7c893b11df88af82002100511fc852c42d0230e91ff60ffe51df08f050888041a11e1814f914ac049c0294024ec127c08fa0457a2ce915cc0af2057782c8c0ff40720074d83b980f780f9707ed01fd81e8e8f5a43af23e9d141e23d745d7016c11bc48de346f321a800d440d4a03530381c0d48062e440f22ca81076042c47dfa2a3c16160a86046302a990cf08cf24647019200c8c0c9b10f8010582044168118748ffb07ff23fdd1774858605c708f2c0c5c8b2a0eb08fbf8200a38191c0e86a0035101a980d42042c103d0ffb064587e687fd8116115e41f9a080288fe42d0230e90a74053611d101159113c049e059d231ac0a4484b2040f234fd0d4286a4435001a881a9407080703837980c5c85b045c58171863fc10051ffc8ab6020d026dc22548de4a904304c31b414b118568641472118440300a39086892345d191c064c033c0325d1a6c14b10c3894543aad0d2b469723238192c06460679a34d83500e06918c840182bd058091a4a8d110c1c634e0800861c420428d791924860e0649834cc625423f9187487fe02eb04a651bc48de346f321a800d440d4a037c01ad81c0e06a4080987df046c4091e458f816401fa68af2167708fe424408d70469c116231e818d3469b0401447f210681256081e429f28d3d1874863e02fa022bd20d0089f17cd0bee457915db820023ff90810a1f0447f0ffe4555a2a9943e08a8734ed061c433c233cd191c0c96068901a601a5c8c7208901382080288ab044f02288103c89a7025909bf8655a3258679c100108fc852c512c88acc43aa0408454902368155688eb433c21280191c626a0c388654432b232380c980d12034c034bc4546312a192c32ae10a4081e422a234fd0d40355a0d40378a0b408ffe455b22e38296218711ffc8d1243452323819260cbb033401960199c0d3302580405d1894844605e722c882d023ff9156c0d7f436021b051a7c06a0035101bc01bdc06fa45b90a3b04b188bac29f410051ffc8ab6022502079113c115a0da48da7469f01a880d3c06c110dc09a2887e8da7834f21a911a7c0d4a037b037c81bcc05ea02d8217b82fb410010a588ffe468921a291a2e8c8e0649819300cd0067806670325c154e8a9202042222c136689b244ed04d2859fa3fec169e85d2468923238347414b109dc0957099904004431118c8ba78b3f823f214b110c622b30485211b10dd410010a5884a10475a11d911b408be08110d3e0378126e913f852c8296213b80998899744ab82558cf8414b1167e86410615230ad183c4a4e406c81ea16163eee0830137a113e04c409d905cc0b612259081106d246d5234f81a9410e306ef859e8200214b113b6097204cba63ec44be198a08008646064f01021152449b61a668c9319250de306ff849b861b4276c12e4265e0b408c3a42d402f480bb00606061ba1bf91bfe8d3e0351037bc0e0406fa0317217e10beca26a02bb0be6847f2148018140c37437f237fd1a7c06a206b50369d12ec7174296467a8204434f86c7c4f3848f419040c0030ae0d44369e167e8ffe43232325d191c064c033c0345c0aac8aab4543815205a7c1bc11bcca22d469f0352810cc0d570352053d8bc9c168117160be702d8216e10f8c15102ab416811874969d02fc26e5417a663121c148d4a1adf09db2bcb0401434f01c08103c9013044702fbd34b41162080286f046f3234f81a940d57035202079223649be1496312a1ad407020fa22404c14dc0a72051381438d98c87c87ff414b113b657720802881e488d8223c22c414b109dc04aa0999088f115d08fe46f12378d0d4006a2036401ad8123c8a53045104ec82a40aab82962276c0974265e15ce3eca16d6869643240d1a87ff22ad8115c8d57469f036e81b7e055a15c7040050e3852c851b012a84d9c2b9cc6ac28fc270c1001085c043008110c3a4ced82f88317447542d041005176e0a2610da82fbd0bf095ba022c222bd111c081e4429013411afe86c2469f0351c0de0070203801295829623ff908c2054402ab219e119e68c8e064b032b81956101742500476823604f2833121991191c0c960323032b8195686f6080284340437881e82042405d11ae04a011d7064819bd04014433821b840f41a790d4286a4469f01a881a9406fe070383798b64c1838625423f9167e861c50be884290bbc0bbf03a603dd81fae2036103d221cc08740866088da1f490d3c8d3f4350a1a911a7c06a00351035281aae06b806ed037c81c160daf037001ad80dbc0e0706f301679167c909805978821d16460b2b024b068ed112c22ba11fc8c3a45cd08571091c05180519039f81eee090f101b0859910e6043a088da3bdd1ecc869e45d1834f80f8286d205139f7c8200a61a9131e215e029f21b491b4e9f540da9050e05139bea847f230e9425e8b1f02c802c881d2407ec02440313c167ca0361040237691bb686ee46ef2807509f80d3e035001a881a8e0a7202890289c3e92869e06c381bc01aa60d8e036b0372c1bf40db606ad837d80f028ba3088d83e8908b088af4f88187f847f230e942342036103d221cc2236869e4350a34f80d440dda06f901ad80b3c8b3e489802fbd410e8c7b048591188200a23f908b808ba074d07f9909e81e875085823dd08f8843a051381d0917463a8e3ca830ea080288fe461d23ff9156c206d1063a1170117408bb048b812301d340813040b012181224073c4ff32143809e8047c4f43a358d0d648d6644c7834f80d4006a203550361c1b34070206a9835e81b1c0d5a06d381bb80df4059e459f2834d0a6c0c7e0527883380c5c89a70457218d0089489be4dca896e861d2281d0a7c863c0635862e861d231f8149e062e422a218d015be2fba080288fe461d280d8410020ad428c028c80f4c850e029f21b491b4e86d4469f01a881a8e069e06b30356c22360458447da23e9106608df103d08fe503d221cc08740866088da1a791a7e86a14352234f80d4006a206a50355c0d7006d206e9037681be40e0b06ab036bc0dc006b6036f0381c1bcc059e459f244c021302087448582cac2230915542870f52847f224793ff8893e053901438144e73c211fc8c3a458f81ea9167c850e403b08fe4c14881c93a761ee6459f21438092c7ff63ff88a6e053901438144e6d1a08008b3f427e080f914fc0a7f02a001d001ec40f8e03e5080d840bc1f634309203b87ff2216808740866088da1f090d3c8d3f4350a1a911a7c06a00351035280d700dda06f90382c1b5e06e0035b01b781c0e0de602cf22cf921300b2f059183e1915ce110e20c71fc10ff3080d879fc60a43dcc1ffc4537029c8d43c23f918748ffe455b01440403a059e459f216404024890f031407df10da48da646d3a34f80d4006a2034f0374c1acc111b0597211a047dc10051bb486ee46ef234f80d440d47034f035981ab6111b3e9d08fe461d27ff13a76051e02cf22cf9092c05960ffea446d0d3c86a1469f01a880da40df20703814f922600c7e0c5d133d2a431de302cf22cf93fec111b0b5d9f44847f230e90d3c86a1469f01a880da40df2035b0381c2260091e42cd024f80c5c8c6b0a7d0401447f230e908b808ba045d8245c09180e9a0489039d90a20047c46b1a1ac91acc8d3e035001a880dd4070206cb837b81b4e06ee037d01679167c9fc40317231f81664053e451d9749861d231ac18ce27ce080288fe427a07d043f54845c045d0245c09180e9a0751a289c08f88d6346b321ad11a7c06a206a501bc00e0406fa038096c9847f230e93ef08873021d021982236869e469fa1a850d488d3e035001a881a940d57035c01b481ba40dda06f901bf81c160d5606d781b800d6c06de0703837980b3c8b3e4898016403efe890b048782cac2230909808aaa289c3f445d0887647d243ef816c93d7908fe461d21460146414fa080288fe461d27d8d0a300a320487812283e92053e46d3a1b510d440d4706b30356c11f688fa422c222bd1066478e11fc9f5f4244060a4f734100511fc8c3a4fa485aec3e888b1f059f237690ddc8dde469f01a881a8e069e06b30356c11f688fa422c222bd10667be214dc0a7202890289c1fc673c211fc98290b59091e8200a23f9187486120f7ba2c7c0b200b22062d83a480fd80488048b0313c167c8dda46eda1bb91bbc8d3e035001a881a8e069e03580361c0de00d5306af836381b3e06d606e5837e81acc0db606ad837d8223604584457a7bf43e201f1344090238cc5741005103c846a238904014f8524198230c8558441b1ae28200a3ff9156c1efe4419820793bc4044a444f81601134e1b95182f1b9c3bbd040145390148911f4888f0214081e820022cfd18749eb844a50252c1cdc0ecb076d03b880ee81edb0c1487b983bc6059e4f458b3e847f230e912161d3b02cf22cf9165604960497016583afe746611fc861c442d021cc0874111b43b023b3d0d3c86a144cb234f80d4406624332237680d6c0e070647032580b3c8b3e434c034b83d78890b0595844610ed48c6e05851a47847f230e9223c76b21654437a3cc61e870f5923ddc1dee887330d508fe461d27a6d12161d3b02cf22cf916460b2b0497016583d4618290ec3a31f8eaa43ff910e6043a078501ce00f000efe4eaf8efb847f230e93bc6059e459f27a3910e6043a088da76b11e0e06a145951e3f861d260a41e0e1e3e0eda2774118d677aa080288fe422e022e8122e0e9a040b0121812240e724289021cc264808fb46b1a1ac91acc8d67469f01a800d440d47035501bc00e040d9f06ad0369c0d8412990b4e85c18115e853e4268213a022a4100511fc8c3a44c78767c3c401e4c422e022e8122e0742474d010e8317608f746b1a35991a7c06a2038101bb80df411130b3d08fe461d278e43bc6059e459f278f81f4c1dd04595077a9223686a1435110e78e038437022601b1d429b1db48200a23f918748518051901c481cf60f7707bf03d9939e01c070deb014f90da48da7436a234f80d440d47034f035981ab6081e4c5088fb8200a23f91874854e0efe2146014640a330389039ec1cfc0f7707bf0122839e0053e43692369d0da88d3e03510351c0d3c06aa06c781bc01acc0d5b088d823e908b088af446b0225808501b8b371908fe461d2774d0e8c1de302cf22cf916541dea488da1a790d428d3e0351037c80d6c0e07089810df886e044c021c69db4469f029c82d6447063b9a23fa0b408ffe455b0475c2a3416811ffc8ab6059f2376d0d4006d606e5816090b028b760a8d07463ba1052c4eae061c847f277180b3c8dda469f01a781ad4111b048f2678cd94c23f93b780b3e46ed234f80d3c0d6a088d8247912746ca611fc9dac0896044c03b688a720b5905aec48f423f93b5e091e4b5da29b8e78423f91274093e33c10c3a47ff22ad810cc0436088da1a791a7c0d5e06e9011a8165c8c6b399108fe448581218121e1d3b02cf22cf91646092e02cb02cac3b208e8b07e303f38ec3430e93a988c7e0ec3a10e822368fa60350a1a8888c444b0ebec3ff90a9c1d814ebe2757c38c430e93ac0912c063f044c08bb43ff910b40866088da1a791a7e86a14352234f80d4006a206a501ae01be40e0b06d781b800d6c06de070383798226010980e048758839d61f5a1ffc8c063abb1d542d9d0c06058502a18e8ac19890cc88c8e064b01a601a5c0c4a43200c2b8e9d8167911fc9d3b059f212580b2c0b2b3a331d3c2d9d0c3a434f21a850d488d3e0351035281bb40df206f301679167c9066088c231ec5f7c74dd1bb49cfc469f01a7888dc23f90b408c3a42cf22cf91254049602cb02cac3a368b53062903ea908741126422c234f80d588d5a434f01ac00dd406a00351047440dac0d660e8308f78e8ca10e87cfc44b008b0913039fd06481a65052c430e2742030880c2b4320031290d308d3346470324c1a0c0682349d0d2b4d2906968200a3ff9156c0b364471a2a5810240a8e155d1176459912e3847f237690ddc8dde469f01a881a8e069e06b30356c29ec11c211ef0ffb0df5211e808f01cea0fcd0ae738a105a0461d21ff81ffc8fff055b0701c39a28bf705fd02d4c0c4c0fea4735210d82236869e469f036ac1b940dd206ed01518167c8b06165d1cc8443316ce847f216791bb48d3e06b501ae8127e247a2d9c8436088da1a791a7e86a146a321a911a7c06a003510351c1a940d5206ab81ae00d7806c606d5837281ba40dda037b037c80df80e0b06d781b801bac06b6036f0381c0dc80de608980728c77fc2e682fc43cfd3934576e0b408bd3031b22fb90bf08b6e05c585b0861d21679167c8b2f05918723117340bef42fc231ec0c68062e43e0a2e8c7b3471bc1f940ed70e4283d391c56074138cf0f524e40a1c481cf6719e0800847e447f230e9123c909802cd012780c5c88ae431a02ca808880bee45eb03a2c38ce887f346108fe461d23d880f84891e484c01668322a685a11fc8c3a47ff22ad838408a330245018a00c541c31165d0a360277012a8099886624663232380c900ccb0669013484d741681171e131a0800852c47ff271010c8206000615a34ad1a5c8c8e064b0191819e605564c6a8151020442cfd0c388ffe4c72a1838183c0c4a434c234cd191c0c93033c01a280aac8a87169f05a047ff22ad80af40b364e12022b915be0bef45f7216d80bd4896e09bd0ffe455b01129372a6e4611fc8c3a448f242600b34062e462f018d016540bee45eb03dac1f9c0f9f43f4270241f8c19fc07d723ff915ce0fbb46031c0885850fbb85431a588200a23f9187487fe07ff810e810d40438072b8398d1ccc0e6a040f21a790d4286a4469f01a881a940dda06f901ad81c0e0de602cf22cf9123c906602cd1a8883db1b468200a3ff9156c0d574356235691ab68d3e035001a881a8e069e06e9836d81bbc081e459f22ac915162cba0800852c459fa3ff910761bb20457a1161112c0450044f811100f68879244ed825c8148e18f10204212b0132686624663232380c900ccb066b8344819a409cb44e3217b013468b4f451b017984d9c10051aae86ac46ad2356d0d5c8d3e035001a881a8e0d4a03780374c1acc0db606ef037dc20cc0b3e42ac26a9810ac23de080285a04dc8a20d8160c8b7205b705f882d022f480bf085b8137d040147ff22ad8182e1296160d044436e1040042962159808a4079244ed825c8148e18f10dbf01021103e478e316e1a7a1ff6085e04cba1989191c0c9e066b833881a46084a44e5a27f91526060e17b70401429621681103c8454440f8223c09c40788451b013b8095419e904c9a12e033e089d645b102f7c2d8410051ffc8ab60457a355d1ab486ae469f01a881a94069e06a5835ec1b740dbf06f5837dc103c842c42ad052ed17c60bde13150c3a47fd81ff81ffc8fff055b06cc51fdc8c4e07f32399922608df346fb243700d400d4706e9837780b3c919316771b282a41040146b526a151a7c0d5706d984790457c6c9c47f43f3cd8f437691bbc8d3e06a3835a81ab6091e4c8288af880c068a8d4396ce847f2162835f09b10483321bc11bc68d3e0351037680d6c059e449d091e847f26c20123c8d6a469f037681be41a970b3d08fe42d0211b81274059e46ed21bb91bbc8d3e03510351c1b5c06f00381036d81bec69e6080288fe4d61a34f80d3c0d6a035d01bc01bde091e483306b840b3c893f437721a881acc0db6047ba15611564841c0429881e8200a438d1666059a0d67237cd0df48df6486221a800d440d4706af835981bbc08f7459f21070165411aa0b408c3a45f7a17e133b6063405f322cf9172406ee48d085588200a30e91abc0d6306d9837481bb40df2047ba1679167c9a97459981668354c906645d5837891bc686a00351036bc1c0e062e4595011a91024041c054d8aae861d23ff9156c05f84559218d015fe2cba187486b646b7a1a881a940de3070504198d44423f91874891e46b5a1ad91ade86a00351035281bac0de307050419817de9706207910e90bf119e044779a848d4184018d2315db86b521ad91a7c06a206ab836cc0d4204584559220d840f4156117de970631850b3f464ba63d10c980c1e2bcd129e1aaf0400459fa18710cf0068c0c6a82a990810854806492325d31e88c930326018381a660d17062522d3d0c000c6304ad0b6b8357235286fbc1001349a04084c6aa19e119e48c8e032401a041a0e0af315ef08ca043102bed0aac92e41a0f0c8e193d184418950401447f2678c123c8d6a46b5a34f80d400d5706b10470c457c2cfd0c388ffe45df017801f7c8fb3454302b9c0ac4910315ad0400423f23ff908820718471722a1815ce110415ad0400423f214b11ffc88b3045b022dc0e888e73454302c28180c0a3602be227b91a14864c0ce10400459fa3ff914fc0a7f02a001f111f368f86458502b9c221c2a9a0a588b3f430e22fcc0bf40bf6078f21f81146c04aa0585013d92dc6185215262d3e0a58861c4647a32490c900c93069d834cc1894852403200183863b41001167e897604bb918482042327d191c191a0cc48cc646470192019960cd222ef08fe449b824e894ec1fa1333685840ceb15db88770ad782d022fbd0bf08bdf25230b9208590401447f23ff9156c191045cd062ec3338091e46b521ad91a7c06a206a90355c1ac606a10457a116111ee88960222011781066081e422525e5c107604d4077fa10010a5899ac476b83ca91c640e8b07c503f281ed60f524cb68f3f8200214b11d9e0f4e471581d040f8407b203e903ced1e4e89db04b90291c320218c1081118a032810ed702002100511fc852c47ff22ad82bb69914077fa38c81d160f8a07e703f281f8c0f6b07a923cfd32d0091e46b521ad91a7c06a206a90355c1ac6188f4350822bd08b098390c5d82258088808f747cfa11781066081e422525e5c107604d407952276c12e40a470c7d8640420443ff9093018a007d7265013072970807dda5ded1aae86ac46ada1ab9150c0ae7069f01a801a8e0d4a06b501ae81bde0dd3036a037781bee15f7430e2438d18bc18e54307031290d308d364647019301a0c0cb30c3810ec8200a1681187499104c82822bd1aae86ac46ad2356d0d5c8d3e035001a881a8e0d4a035d035ec1b0e0d8f06f78357c1b1c0d6606ef037dc127e88f7459f2166821c68634059502fb908d48b8b05f32204810660837026301384134c13aa165418ba173419104bbda2e8c77fc23f93216091e46b5234f8c47c6414115e8d57469f01ae8313224fe11fc849e044f18ae883305588647a32490c900c9303360333895bc3ff909580544043102659315e105a0c90326e0a5886464c2698dd83232323d19248c8e03240324c0cc4066c06670264d138c84aa1347040047ff2634c31aa18dd02042151010c4155a0a58861c432323249191c0c930695834ccc65c217815242aae0a58861c433c233cd191c0c96034c034b818948640185506a21bc70bef42fc22f4c17a4062e42f705b085c90a9b82560264d0cc48c8e06658335c95bc162820cc86f04869a34f86ed41001167e8ffe453f029fc1f0c8ae725d116e21937040142cf237690ddc8dde469f01a881a8e069e06b30356c103c88f744198458845182ccc115e893f46aba34f835d432b8485423f91874849e086e0438d115e85f8431a0356d25342cfa11fc8c3a46ab837c8115e8bef42fc2467d093c0c7b056f82479166c8d6b43500dd68223090a82c5016791bb686ee46ef21a800d440d47036b036d81ab60df608f28ab2854da2e485f7c3ff9164c61b20c80539e1a7c1a7a180c046415f708fe461d23ffc0a300a3207bf8395d1dee8512029f21b492a06369e14d430aa0d6c8d6f4351035281bc60e0a094c9706835106fa86b521ad91a7c06a206bf81a841bc6129928fb0c8e0320834ac6154100511fc869e06b502079114c247a307c14b21a5630ae0da40dd206ed05a6029f4190417fe30ae15be2fbe080297aa11fd052c47ff23ffc2e100fbb4bbda3b5c150c1828472fa1ed81f9e1829077fa2e8c142e60960a24576a0ffc07e4458b07e88200a23f90a588fff0aeda2c5819160e5f471903a2c1f140fce07e501ed81f9e08af422c22258088817cf079fa5fc111460450022902479285a8f2a46b521ad90a1c09db069f01a881ea48dda06f901a84148e0972040f2223c2e568f16459b812a8233e099345f72198917ac0c8e066b89cb8200a23f91ffc8fae457385d6c2fc2888f041985de50a1c16b2047b224792238358e11fc852c4bcb83ca913b617d144b903d490a1c16b2048f235a91a7c0d5e06b1811a847b410012f442cfe080288fe461d23ff9156c05100b59024792a20142d0a6d035a91ad68d6f469f01a801a940d5206b181b481ba40dda06eb0382811ec88330225228ec0a7c97af4625831f8ac5430e90c5c8b3605e9849b02fc45ac8123c8d6a469f035781ac608f64419846a84cba264d10bc086204ad010212bca0c974553219300a90579a080288fe44510227c8db423f91216090f0b7d214180a1c051002890289c0a780fcf0b672116108901741022205c201f768f3f4bbda3b5c0fd08eff45d197798aeda16287cfc3ff9150c0400429623ff91f5c8e32074583e281f940f6b07a923c5915ce04ee051b012a82eb604cc44c9a217810c4097202042191919248c8e0649819a0199c45de08008662466323329191c06480326019181936067a0b7e846302ab44be9169e867846470d128649819604854168118748ffe455b02cd918960c7b23130c8e195d0401447f222bd08b0844802280114829820896022202238092c081e434f21a851a7c06a206ed037c81c0e170645cd03cfd1dfe852c4b8da2ced1ea48f16479522b7c12e40a360277012a817dc899345e51700829621ff80f18879647ab228d809dc04aa0523825c8132686624663232380c900cd706690272d220a26ce0ffc05880fc905a0461d217e117de8bde02f8129284d9a5b98663447a04e342188095808ca082d15db464583ffc2dbc942d1cbf0c8e1a570b7b0b6105a0461d24a640bf08bef45ef016c10bd005ba0317226890e048d3e1aff064819a50d4706c589a789750cde83240cc6894c8134128fa4fda11fc8c3a4b66a5b3908b094eb4493824ac1a7c08f6437503599166c86a2063f0369c29f43ffc72fc3ffc1cbe9271469f14eb8937017e1252a2fbe08028ffe455b02158085008af46aba34f81b740dbf02ad0ae28200a35a91a7c0d5706b1822bd08b088fa4214151a847f21ff812161692449b81270127408af46aba1ab11ab68d3e03500351c0e040dd3036a037782026053e4b4c07e482d0230e90bf095f217df0bde15350c3a47ff22ad80b3c95a116770c6b165d0ffb0ab881f9918748ffe455b0576d191615884a7321620162c058a069f01a780d740d7b06c38363c1b240d9a06d7036e81b7e06f006f7837ec0e041593061d23ff9156c055a0b2d859902c2208af46ada1ab92bec8d4706a5037781bee0b3b431a05f8847f2127821b808af42fc22fbd1ab695ed46a386d48200a23f90b408c3a4b1ba127821b810e3449f02ccc0b3408af4356235691ab686a003510351c1abe0d66036a023d90a7c949f0290031a813cc046a44d302fb910240b8b030882f99140e04c609d5040142d0230e92c2208af449fa1ab11ab48d5b4357257d90a6c0528035001a881a8e0d4a04f38357c1b2e0dd306b301b501bbc0df7047b22ced0c681149463382fb9210c8bde054d216c1102405b804f9046a8200a228c113c081e4aff823d91066045843562356d0d5c86a006a3835281ba606d406ef037dcafbc1ac91acc86a003510374c1b4e06ee037d0452459dc3ff9156c06ac4ac70d5b8635018b90a4485ee05e905b0847f230e9127c0c7b029f231a8317413a85f34345c5a7c10010cf0867a4647019300c8c0cca02042217812e6265e0ffc1f9211fc8ffb03ff05595121615b807f303f9d2b7408af422c224dc113c15c8469f01a780de01299274b040146b1851d111ec9299441983799103c8d4a0d4907024703a34f80d4414fa28e90d574a741505847f230e91ffc8ab60ad0224dc0938093a0457a355d0d588d5b469f01a801a8e070206e981b501bbc1013059da16790a7c8c6b23270c3a47ff22ad82ae21588469f01bc00e0410130a73216202a4095894627044c11be68df6486e01a801a8e0dd306ef02cb859dc4a649e6c100511fc8ffe455b035481aae0d5e06b181b48115e8458447b223e9113c093b0419816200894881e423521a85147606a226ad040146b521ad91a7c06a206ab8358c0d4208af422c223d9113c507e080295100a9e053682a9c9554469f0355c1abc0d630a7584e6008b088f6447d220cc0b1011aa1ff60702080981f992260144929c708fe47fd81ff81fcc0fe74a7e8247929d68d3e03810404c2a0a1487422c21b09124e0d4706b388f6847f216811ff607fe0a8f8404c2a440fe607f3a53f42a0a091e4a7b21a790d488d3e06a5035fc1bcc129904d1213410bf08bef42dd02e4c2d845448a90453e047f43fec3f3423f91c1494f506a5035bc48f410051ad486b6469f01a881ac606a10a0f88fb8645844c0a83423f91be48df74992234f81a94069e06b501ab829ec247a29fe8d5746ad234f80d4406f0036094878457a534822c41ad928c286a206f1929986358b3b847da24a859f453b8200c10050e048e07469f01a881aae06a10457a11610850531e11fc8d5706b1930d88ba101383208c4a847d235990d444ada1916129909c184c300bf08bef48cfa34f80e044a1211fc86f046f1a34f80d440d5706b181ad89874100511fc84280a6324a651bc68de64351035280d6c06a420bb088e103d08fe4a3084e0c123c888e23c70de346f321a881a9406b60352106882d022fbd15c68bee42db02e385ddc30e908cc088e047da162029520bef4948231ec166e062e429092f382d0230e9248c8b370979a14840c5c8b32063d8527095a414f9127e8a3e21c705b617dd0401447f23ff9156c04d044d1217e117de85ea425901370103c853e44290130410ae04c0052ba2f99127c2b8a253204d0482b09a286aba35691a7c06a2034f01bc00d82040142d021341134484c20260816c112d4207a117c11da080288fe47ff22ad81aa40d5706bf81b48115e84584268226891276105b420d01a85089486a204db935686b521ad91a7c06a206ab835fc0d4204d0482d89a2862522d3d1a668c930d150b3f47ff21a611a668c8e064981a300d140b4f42f30b6b859b892f847f250b51aae8d5a46ada50581a7c06a206a384e0c1ad406d00381035980d8206d406ef02479202608fa447b2134108cc11ec4495040cc16768b3214af0401447f222bd08b084500a0f024791ad486b6469f01a881ac606a1047b220cc40f4100511fc888e04938207911ec869e469f0d638200a23f918748d5746ad2356d1a7c06a206a381a781a960d6a036801bc00e040d66036081b501bbc091e4809823e911ec892a0233047b11676881e463f0114027ea84c102600a5782d021339085885b805c705b0847f2168118748ffe455b0242c166608a30457a355d0d588d5b469f01a801a8e0dba06df837bc0e040dd3036a037780ab4101302cf22b890ae48b3b42c402e48165c8c4b0635817c914a614fa08028ffe455b04eed1a7c0d5206ab835781ac60d7f022c223e911ec89a24419811290b10096308d5040142d021a780de013a54356235690d4006a206af835980d8208fa447b2268909a08588041b8207908d48986025a05b08200a22bd08b0889e040f220cc083408f644d12359d1a8e1b0a0a7c8c7e166d0401447f23ff9156c0d5206ab8358c1afe08af422c223d9124e0833048f211290d6c89630351013390d420852103d137e09a224d511a7c058823830401447f2168111be136a469f01a781ad406f0040f22479111c045846ad21a880d8209a24268225a8098416c2080288fe47ff22ad81aa40d5706bf81b4808b089a24268210682076905b4280825980d42844a4351024ac1c0e10130a7d0401447f24d111a7c0d5706af0358c1afe0458447b2268909a089270419811a9096840ee11fc8d6a09992247908cc088e047b211611acc86a21ab50ffb099b2277c13c41e121ff60fff0733a13c03944100511fc869e06b502079123c84c1026821b050d8486a206a3835681ace4c36080288fe437d237dd0d440d4a06b301ab811ec88af422e0221811fc8df2437d237dd1a7c06a206a5035a81acc06ae048f2470847b430e90bf08bef463d82cd921ee06ea4376218b91a7c0d4a06350355c0da40da3029f222bd13a6295e08008b3f455322a9d17440862042f1184847f211611aae86ac469f01a801ad40d720497891e8324069683010b4f87ff22b2d154c8cfa43240cf28200a23f90b408c3a47ff22ad81aae86ac46ad2356d1a7c06a003510351c0d600d6a06c38363c0dd40d7a06c7037b81acc0dde048f22cd9167c8c4b063d8125812540bee45f7a23dd0b6c08e342f52205c1024042a0214025b809d809a709bd09a3138d0d5a037710b0847f230e91ffc8ab606aba1ab11ab68d3e03500351c1ad406ea06f701b50123c8b364625831ec18fc0bee429f228fc2f54447048f422bd0b3c8d5b46a38dde82d021758176616c2106c151a0b40920718750bfe169f062e42f405b0847f230e924e28d5b46a381b501bbc0b3b42cb024b80c5c863e0a7d05a0461d2144824ec85ba082b016c109a085ee0360a18b90d44063403770b3b8289026890d8286a206ad022bd24a81162111c116223f6168212ec212a11fc85a0461d24918115e8458492a234f80da40dda08cf82ced17dc84960893231ac1716091e4625814f91ad689d3035001be05f34100511fc869e06b502479124e088e024b02079167684280377223d90d44359a080288fe42d0230e91ffc8ab606aba1ab11ab48d5b469f01a800d440d470358035a81b0e0d920381035e81b1c0d9706f7037e81acc06d406ef02479167684960497024a80b2c053e447b218b90c7c052a052902fb9134e08e344f3816d8102405b042f5230580bac04de44f9896e859fa19f919fc8c8e0324019e01a260aa645cd82e7c5a7c319816e417aa240205b042e4017b818648c660c5d05a0461d22dc80bd00c32463b862e82ec02ea82d842abd172408531537040142d022fbd155e8b920429820791536918b1a7f11e8136708fe44798125029f4272d21f819a21aae0dab08ee8458842985588200a10a011c6881e46b121a8069fc10050b408ffe455b020d8151c8b7305b785f885592156116e60b920b610401447f236d91b6e86a206a3835681ace08af422c22238124e081e421408f7821408e3849384588200a23f91aae0d630457a116111f688fa4467820cc0850091e440f21ad90d441a8611fc858802cf237691bb68d3e0350035a80dc40dcb048f215e8119e0b2b0b030ffe43f122a187d5c1a886db43238334423f918748ffe455b0355c1ba40dda022c22ced0b3c8496031a0162059741bc11bc68d3e03510376822302cee10bc10220d4036be0890247a17dc8bef42db05ea883302c4855941021169e8c9743260d17847f237c91bee8d3e06a5035a80d5c091e424b0458826904d6861d24298893434f8381421982236869e469fa1a851a7c06a003510355c0da40dd206ab01be01c0e05a0461d22ced0b3c8588023d045540c5c9118431a031ac0bf08bee429f22e2c14a62f9a11fc8c3a47ff22ad818960b2e448581258125c08ae429f214a822a423f90b408c3a47ff22ad8123c8b2e4625818d018d605f845f722e2c226a0be64529814f911de24fe13b4272a0978102211fc8d6a06f78247911442f9a0b408c3a42f102f185f7423f91bee90dc46a5012580d5c116211fc8ffe455b0355c1ba40458424b0b2e859582ca886fc2cac59f434f86b54100510cc0436103d08fe461d21ad81c0e41fe0b2c18ba167c85f845f7a18d018f618ba1ffc86784679232380c90067e067d02b490ac48bd621bb0ac6433f2323833e4344d0c9033fa18fc14fa12ae26ba0d441b06191c335e191c19fa08fc876603b7090a847f21c091c0c8d3e03500355c1bac08af424f0b36833f2323833c411f91ed60fc6121506340c5d0c97081106b6070390df82042193064bc23f918748d6a0381024790b3418ba17942fba11fc8df246fba34f81a940d6a035702479093c22be080288fe43782378d1a7c06a206ab8358c0d6c08af422c22218215c845c045d08f78200a3ffc1be486fa469f01a880d3c0db60559210e810d4043807258384c40f41bc11bc68d3e03510355c0d6c08af422c223f90b3c8b3e424f0125848f43ff9150e054821430d3e0381062e87ff22b5d156e15b208fc8b3f484d824290fd407ee169f0b3f47b983dec5a7c168121268a9a45ef02e385f7c3ff9156c055a02d0230e9210c8b32083e818b90bf08bef42f402f782d8423f918748b3b42b822b890be008a303172165848f423f90b408c3a459902ccc0c5c891e429081658167c88f20497a22a815c68be705c5818d916dc16c208fc8f6707d7890a8457a418422c4168117640bab0b610ffe457385548200a23f908a008a3040f2223848f41005115e845844290106840f410050b40869e037804120103c841a04b5011610b6086ae45c9835281bee2fbe080285a0442902618115e85b04357216e81a940df70bf10adf024f031ec59b410050b4084c10261020790b6086a446a50de68200a130009d0081e4457a1a791a7c355e080286d2436a234f81a8e069e06ad822bd08b0889f0447881e8200211f91ff607bc07cb83f680810890a46492324c32c411f90ffc07b807e9090a861d23fec0ffc100807f303f9d1fd40f7207e981908190e18ba18748ffb06430191019160ff607bd03f6c1fdc18ba

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21929 26024 == pos 43 ||| neg 96 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 43 ||| neg 96 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21929 26024 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [1, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [1, 32] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), ⟨(m.upC 1 0 [0, 3, 33] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 17] (by decide)), (m.upC 1 0 [0, 9, 33] (by decide))⟩⟩, ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), ⟨(m.upC 1 1 [0, 5, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 33] (by decide)), ⟨(m.upC 1 1 [0, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩, ⟨(m.upC 2 0 [3, 0, 6] (by decide)), ⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [3, 0, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 10, 18] (by decide)), ⟨(m.upC 2 1 [0, 10, 34] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)), ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), ⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩, ⟨(m.upC 3 1 [1, 7, 11] (by decide)), ⟨(m.upC 3 1 [1, 7, 19] (by decide)), (m.upC 3 1 [1, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 35] (by decide)), ⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))⟩⟩, ⟨(m.sepC 4 (by decide)), ⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 0 [0, 12, 36] (by decide))⟩, ⟨(m.upC 4 1 [5, 0, 12] (by decide)), ⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 4 1 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.upC 5 1 [7, 1, 13] (by decide)), (m.upC 5 1 [7, 1, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.upC 5 1 [1, 13, 21] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 22, 38] (by decide)), ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), ⟨(m.upC 6 1 [7, 2, 14] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [14, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩⟩, ⟨(m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)), ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 0 [9, 12, 0] (by decide))⟩⟩, ⟨(m.upC 8 0 [10, 12, 0] (by decide)), ⟨(m.upC 8 0 [12, 0, 24] (by decide)), (m.upC 8 0 [12, 0, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), ⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩⟩, ⟨(m.sepC 9 (by decide)), ⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 41] (by decide)), ⟨(m.upC 9 0 [11, 25, 41] (by decide)), (m.upC 9 0 [13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩, ⟨(m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 14, 2] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [14, 2, 26] (by decide)), ⟨(m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 15, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 43] (by decide)), (m.upC 11 1 [9, 27, 43] (by decide))⟩⟩, ⟨(m.upC 11 1 [3, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.pinC 12 1 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩, ⟨(m.upC 12 1 [13, 8] (by decide)), ⟨(m.upC 12 1 [13, 4] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 44] (by decide)), ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 4] (by decide))⟩⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [14, 44] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 45] (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), ⟨(m.upC 13 1 [12, 9, 45] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩, ⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨(m.upC 16 0 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩, ⟨(m.upC 17 0 [19, 21, 25] (by decide)), ⟨(m.upC 17 0 [19, 21, 1] (by decide)), (m.upC 17 0 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 1] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 1] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), ⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 1, 49] (by decide))⟩⟩, ⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 18 (by decide)), ⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 26, 2] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 50] (by decide)), ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 1 [22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 19 0 [18, 17, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩, ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [23, 17, 53] (by decide))⟩⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 5] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), ⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 18, 6] (by decide)), (m.upC 22 1 [20, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 30, 6] (by decide)), ⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩⟩, ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 25 (by decide)), ⟨(m.upC 25 0 [17, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), ⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), ⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩, ⟨(m.upC 31 0 [30, 23] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [27, 23] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [30, 63] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 38, 50] (by decide)), ⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 50, 2] (by decide))⟩⟩, ⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), ⟨(m.upC 34 1 [35, 38, 2] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩, ⟨(m.upC 35 0 [39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))⟩⟩, ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), ⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [36, 39, 53] (by decide)), ⟨(m.upC 37 0 [36, 39, 5] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩, ⟨(m.sepC 38 (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [36, 46, 6] (by decide)), (m.upC 38 1 [34, 46, 54] (by decide))⟩⟩, ⟨(m.upC 38 1 [34, 46, 6] (by decide)), ⟨(m.upC 38 1 [34, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩, ⟨(m.upC 41 1 [43, 45, 57] (by decide)), ⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩⟩, ⟨(m.upC 43 0 [35, 59, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [41, 35, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), ⟨(m.upC 44 0 [45, 60, 12] (by decide)), (m.upC 44 0 [46, 60, 12] (by decide))⟩⟩, ⟨(m.upC 44 0 [40, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), ⟨(m.upC 44 1 [40, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩, ⟨(m.upC 45 0 [41, 37, 61] (by decide)), ⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 16] (by decide)), ⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩⟩, ⟨(m.upC 48 0 [50, 32] (by decide)), ⟨(m.upC 48 0 [50, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 16] (by decide)), ⟨(m.upC 48 1 [50, 52] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 51, 57] (by decide)), ⟨(m.upC 49 0 [48, 51, 17] (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 33, 17] (by decide)), ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 18] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), ⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)), (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 51 0 [49, 55, 59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 19] (by decide)), (m.upC 51 1 [50, 35, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), ⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨(m.upC 51 1 [49, 59, 19] (by decide)), ⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩⟩, ⟨(m.sepC 52 (by decide)), ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.upC 52 1 [48, 60, 36] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 1 [48, 60, 20] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 62] (by decide)), ⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩, ⟨(m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [53, 51, 63] (by decide)), (m.upC 55 1 [53, 51, 39] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩, ⟨(m.upC 56 0 [58, 60, 48] (by decide)), ⟨(m.upC 56 0 [60, 48, 24] (by decide)), (m.upC 56 1 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.upC 57 1 [59, 61, 41] (by decide))⟩⟩, ⟨(m.upC 57 1 [59, 49, 41] (by decide)), ⟨(m.upC 57 1 [59, 49, 25] (by decide)), (m.upC 57 1 [59, 41, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 1 [61, 49, 41] (by decide)), ⟨(m.upC 57 1 [61, 49, 25] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩, ⟨(m.upC 57 1 [49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [62, 50, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [57, 63, 51] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩, ⟨(m.upC 59 1 [58, 43, 27] (by decide)), ⟨(m.upC 59 1 [57, 51, 43] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))⟩⟩, ⟨(m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), ⟨(m.upC 60 1 [61, 52] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), ⟨(m.upC 60 1 [62, 56] (by decide)), (m.upC 60 1 [62, 52] (by decide))⟩⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), ⟨(m.upC 60 1 [56, 52] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.upC 60 1 [44, 28] (by decide))⟩⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), ⟨(m.bitC 0 0 2 (by decide)), (m.conC 2 (by decide))⟩⟩, ⟨(m.bitC 0 0 3 (by decide)), ⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩, ⟨(m.bitC 1 0 3 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 3 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 3 0 4 (by decide)), ⟨(m.bitC 6 0 1 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩, ⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩, ⟨(m.bitC 13 0 0 (by decide)), ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 18 0 1 (by decide)), (m.bitC 18 0 4 (by decide))⟩, ⟨(m.bitC 19 0 0 (by decide)), ⟨(m.bitC 19 0 1 (by decide)), (m.bitC 19 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 3 (by decide)), ⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩⟩, ⟨(m.bitC 20 0 1 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 20 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 2 (by decide))⟩⟩, ⟨(m.bitC 21 0 3 (by decide)), ⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 3 (by decide))⟩⟩, ⟨(m.bitC 25 0 0 (by decide)), ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩, ⟨(m.bitC 30 0 0 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩, ⟨(m.bitC 34 0 0 (by decide)), ⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩, ⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 41 0 2 (by decide)), ⟨(m.bitC 41 0 4 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩, ⟨(m.bitC 48 0 2 (by decide)), ⟨(m.bitC 48 0 3 (by decide)), (m.bitC 48 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 0 (by decide)), ⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩⟩, ⟨(m.bitC 51 0 0 (by decide)), ⟨(m.bitC 51 0 1 (by decide)), (m.bitC 51 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 51 0 4 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩, ⟨(m.bitC 54 0 1 (by decide)), ⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩, ⟨(m.bitC 60 0 3 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 2 1 0 (by decide))⟩⟩, ⟨(m.bitC 2 1 1 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 2 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 1 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 0 (by decide)), ⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 13 1 2 (by decide))⟩⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩, ⟨(m.bitC 18 1 1 (by decide)), ⟨(m.bitC 18 1 4 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 1 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 19 1 3 (by decide)), ⟨(m.bitC 19 1 4 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), ⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 2 (by decide)), ⟨(m.bitC 26 1 0 (by decide)), (m.bitC 26 1 1 (by decide))⟩⟩, ⟨(m.bitC 27 1 2 (by decide)), ⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 2 (by decide)), ⟨(m.bitC 34 1 4 (by decide)), (m.bitC 35 1 0 (by decide))⟩⟩, ⟨(m.bitC 35 1 1 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 1 4 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 1 (by decide))⟩⟩, ⟨(m.bitC 36 1 2 (by decide)), ⟨(m.bitC 36 1 3 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), ⟨(m.bitC 40 1 1 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩, ⟨(m.bitC 41 1 2 (by decide)), ⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 4 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩, ⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩, ⟨(m.bitC 48 1 3 (by decide)), ⟨(m.bitC 48 1 4 (by decide)), (m.bitC 49 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 50 1 0 (by decide)), ⟨(m.bitC 51 1 0 (by decide)), (m.bitC 51 1 2 (by decide))⟩⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩, ⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 57 1 1 (by decide)), (m.bitC 58 1 0 (by decide))⟩⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 59 1 3 (by decide)), (m.bitC 59 1 4 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), ⟨(m.bitC 60 1 4 (by decide)), (m.bitC 61 1 0 (by decide))⟩⟩, ⟨(m.bitC 61 1 1 (by decide)), ⟨(m.bitC 61 1 2 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 19 0 (by decide)), ⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 22 0 (by decide)), ⟨(m.pairC 4 1 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 26 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 1 (by decide)), ⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 35 0 (by decide)), ⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 42 0 (by decide)), (m.pairC 4 1 42 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 4 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 59 0 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 26 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 42 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 11 0 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 0 21 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 25 0 (by decide)), ⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 41 0 (by decide)), ⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 42 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 42 0 (by decide)), ⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 8 0 59 0 (by decide)), (m.pairC 8 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 42 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 11 0 59 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 0 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 0 (by decide)), ⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), ⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 42 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 42 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), ⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 16 0 59 0 (by decide)), (m.pairC 16 1 59 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), ⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 26 0 (by decide)), ⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 42 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 44 0 (by decide)), (m.pairC 19 0 44 1 (by decide))⟩, ⟨(m.pairC 19 0 47 0 (by decide)), ⟨(m.pairC 19 0 52 0 (by decide)), (m.pairC 19 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 55 0 (by decide)), ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 19 0 59 0 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 21 0 38 0 (by decide)), ⟨(m.pairC 21 0 42 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 59 0 (by decide)), ⟨(m.pairC 22 0 25 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 28 1 (by decide)), ⟨(m.pairC 22 0 32 0 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 42 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 55 0 (by decide)), ⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 59 0 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 0 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 42 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 25 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 26 0 41 0 (by decide)), ⟨(m.pairC 26 0 42 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 44 1 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 52 1 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 26 0 59 0 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 0 42 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 42 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), ⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 59 0 (by decide)), (m.pairC 28 1 59 0 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), ⟨(m.pairC 32 0 42 0 (by decide)), (m.pairC 32 1 42 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), ⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 52 1 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 32 1 59 0 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 42 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 35 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 42 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 38 0 59 0 (by decide)), (m.pairC 41 0 42 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 44 0 (by decide)), ⟨(m.pairC 41 0 52 0 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩, ⟨(m.pairC 41 0 59 0 (by decide)), ⟨(m.pairC 42 0 44 0 (by decide)), (m.pairC 42 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 42 0 47 0 (by decide)), ⟨(m.pairC 42 0 52 0 (by decide)), (m.pairC 42 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 42 0 55 0 (by decide)), ⟨(m.pairC 42 0 56 0 (by decide)), (m.pairC 42 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 42 0 59 0 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 56 0 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 56 1 (by decide)), ⟨(m.pairC 44 0 59 0 (by decide)), (m.pairC 44 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 47 0 59 0 (by decide))⟩⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 52 0 59 0 (by decide)), (m.pairC 52 1 59 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), (m.pairC 55 0 59 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 56 0 59 0 (by decide)), ⟨(m.pairC 56 1 59 0 (by decide)), extraU0⟩⟩, ⟨extraU1, ⟨extraU2, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 43 ||| neg 96 ||| pos 107)) (b43 : f 43 = false) (b96 : f 96 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [86, 193, 214] := by
    by_contra hno
    have : (pos 43 ||| neg 96 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1.H2 := by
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
  have b43 : assign p 43 = false := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b43 b96 b107
