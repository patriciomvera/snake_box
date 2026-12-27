import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (.fork (leaf 130) (leaf 638797008801739530532833755139))) (.fork (.fork (leaf 9060786307) (leaf 9866092675)) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (leaf 13087432835))))) (.fork (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 90718904295555))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (leaf 91819355463811))))) (.fork (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (.fork (leaf 1122313) (leaf 40133852209159)) (.fork (leaf 40133852209157) (leaf 79790579942186610048679940)))) (.fork (.fork (.fork (leaf 92918464454791) (leaf 92919001325703)) (.fork (leaf 110512261111943) (leaf 92918464454789))) (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110512261177481))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78624544874627) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 1155085) (leaf 24740957888517)) (.fork (leaf 81000833945388945089052676) (leaf 86321394720901)))) (.fork (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))) (.fork (.fork (leaf 112711552868493) (leaf 112710479093893)) (.fork (leaf 112711552835717) (leaf 112711552966797))))) (.fork (.fork (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 1171471))) (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (leaf 96217938911367)))))) (.fork (.fork (.fork (.fork (leaf 113810124955783) (.fork (leaf 113811198828687) (leaf 120295719893919480815894662))) (.fork (.fork (leaf 120295719893927177397289094) (leaf 79724190736521)) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 85222151577731))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 46731190542357) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (.fork (leaf 86321931657349) (leaf 99516071190661)) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504530632850)))) (.fork (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 47832447000599)) (.fork (leaf 47832446984199) (leaf 87421443301511)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866717087114120544390))) (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (.fork (leaf 119307280507029) (leaf 123317222723171364021371016)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))))) (.fork (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10671595675) (leaf 10537361555)) (.fork (leaf 10671579283) (leaf 12550660251)))) (.fork (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))))) (.fork (.fork (.fork (.fork (leaf 1286173) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (.fork (leaf 103914386186389) (leaf 103914386186381)) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 86441664369572614550765582))) (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (.fork (leaf 35736342749209) (leaf 35736342732825)) (.fork (leaf 123708011454623) (leaf 123708011454621)))) (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 124805644050563) (leaf 124805778268291))) (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (leaf 29140078338053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894341157) (.fork (leaf 88255274414891845003001860) (leaf 99517413531813))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 127004935774343) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (.fork (leaf 101716168335525) (leaf 92919941079177)) (.fork (leaf 128104447402149) (leaf 101716168335497)))) (.fork (.fork (leaf 128105521160359) (.fork (leaf 128104447402121) (leaf 101716168319113))) (.fork (.fork (leaf 128105521160357) (leaf 128104447385737)) (.fork (leaf 128105521160329) (leaf 128152926073696271925018760)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056))) (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (.fork (leaf 103915460010125) (leaf 130303739076749)) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131403384971431) (leaf 131404458746023)))) (.fork (.fork (.fork (leaf 131403384938639) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (leaf 35737416622125))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018))) (.fork (.fork (leaf 1482805) (leaf 93091568025198314593337364)) (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)))) (.fork (.fork (leaf 134702859460773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 1499191) (leaf 65424633258007))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 1515577)) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 106115288703145) (leaf 106115288604825))) (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311901)) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (leaf 64)))) (.fork (.fork (.fork (leaf 192) (leaf 4362592305)) (.fork (leaf 4362592289) (leaf 4362575905))) (.fork (.fork (leaf 8657575997) (leaf 8657575985)) (.fork (leaf 8657575969) (leaf 12953575613))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575609) (.fork (leaf 12953559225) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55531042054213))) (.fork (.fork (leaf 46734143692805) (leaf 125907840344261)) (.fork (leaf 112713432342661) (leaf 125907840311429))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (.fork (leaf 43435608825863) (leaf 47833655336967)) (.fork (leaf 127007083520135) (leaf 127008023109831)))) (.fork (.fork (leaf 118211393151111) (.fork (leaf 137221566992417901101244610) (leaf 137220976660575446774595718))) (.fork (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726)) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 119310502125765))) (.fork (.fork (leaf 119310502109321) (leaf 137826103698209809360273604)) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 138430640403999518663131274) (leaf 121509793849541))) (.fork (.fork (leaf 130306960629963) (leaf 121509793849485)) (.fork (leaf 130305886871693) (leaf 130306960629957))))) (.fork (.fork (.fork (leaf 121509793800333) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))) (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (.fork (leaf 1695823) (leaf 100949364644900102929465414)) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))) (.fork (.fork (leaf 100949364644899552838074382) (leaf 122609439695047)) (.fork (leaf 131405532717255) (leaf 131406606491851)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122609439694991) (.fork (leaf 131405532717199) (leaf 131405532684431))) (.fork (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (.fork (leaf 101553901350691461298487312) (leaf 101553901350691461164236816))) (.fork (.fork (leaf 132506252353741) (leaf 132506252353681)) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 1761367)) (.fork (leaf 52232641470487) (leaf 103367511432038939215052822)))) (.fork (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804250415255))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860575698924233867414)) (.fork (leaf 142057860602721072089448598) (leaf 142057860602720521998090390)))))) (.fork (.fork (.fork (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545))) (.fork (.fork (leaf 66526426865737) (leaf 48933972287513)) (.fork (leaf 66526426865689) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136904298930377))) (.fork (.fork (leaf 123709622395033) (leaf 142662397276985583665217688)) (.fork (leaf 138003542139035) (leaf 138003676356763))))) (.fork (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100)))) (.fork (.fork (.fork (leaf 1826911) (leaf 52232641437727)) (.fork (leaf 105785658228184424664186910) (leaf 123710025162959))) (.fork (.fork (leaf 140202833862871) (leaf 123710025162911)) (.fork (leaf 140202833862863) (leaf 123710025097375))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (.fork (leaf 144476007394360208863641758) (leaf 123710025212121))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98)))) (.fork (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 876496006111077417330701516834))) (.fork (.fork (leaf 15504023779) (leaf 16309330147)) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (leaf 57731139264549) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (leaf 134705544192197)))))) (.fork (.fork (.fork (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))) (.fork (.fork (leaf 1892455) (leaf 135805726941411)) (.fork (leaf 131407143526599) (leaf 131407143526567)))) (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 108807751488355205487820840) (.fork (leaf 132506789404841) (leaf 132506789388457))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (.fork (leaf 1941613) (leaf 110016824881924623630630988)) (.fork (leaf 139104396091621) (leaf 132507057823949))) (.fork (.fork (leaf 139104396091597) (leaf 139104396091565)) (.fork (leaf 132507057627309) (leaf 148707174039094307952623788)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1957999) (.fork (leaf 61029808201775) (leaf 140203907735783))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (leaf 140203907735727)))) (.fork (.fork (leaf 132507191861423) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (leaf 66528306045013)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 64328208916533))) (.fork (.fork (leaf 139104933028069) (leaf 151125025727869210456785108)) (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828)))))) (.fork (.fork (.fork (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511223))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204310323415) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))) (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))) (.fork (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554777))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578019901624)) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (leaf 17114816755))) (.fork (.fork (leaf 17114816747) (leaf 17114816731)) (.fork (leaf 17114816699) (leaf 16846315755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))) (.fork (.fork (.fork (leaf 2089087) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 70927023808577))) (.fork (.fork (leaf 70926889590849) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))) (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4260103))) (.fork (.fork (leaf 4276487) (leaf 4227337)) (.fork (leaf 4227341) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 4210975) (leaf 4227365)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (.fork (leaf 4227373) (leaf 4243757))) (.fork (.fork (leaf 4292909) (leaf 4309293)) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4243763))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4276535) (leaf 4358455)) (.fork (leaf 4227401) (leaf 4309321)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4309323) (leaf 4211023))) (.fork (.fork (leaf 4260175) (leaf 4227409)) (.fork (leaf 4292945) (leaf 4211027)))))) (.fork (.fork (.fork (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (leaf 4342103)))) (.fork (.fork (leaf 4227421) (.fork (leaf 4260191) (leaf 4211043))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4276581) (leaf 4227433))))) (.fork (.fork (.fork (leaf 4227437) (.fork (leaf 4227449) (leaf 4260217))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4211071) (leaf 4407683))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (leaf 4473219))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4407687) (.fork (leaf 4424077) (leaf 4440461))) (.fork (.fork (leaf 4407695) (leaf 4456847)) (.fork (leaf 4424081) (leaf 4456849))))) (.fork (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4506023))) (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (leaf 4424117))) (.fork (.fork (leaf 4440501) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4407743))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (.fork (leaf 4424137) (leaf 4473289)) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (.fork (leaf 4407759) (leaf 4456911)) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))) (.fork (.fork (leaf 4522455) (leaf 4424153)) (.fork (leaf 4456921) (leaf 4473305)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (leaf 4506083))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4407783))) (.fork (.fork (leaf 4424173) (leaf 4407791)) (.fork (leaf 4456943) (leaf 4424177)))) (.fork (.fork (.fork (leaf 4456945) (leaf 4489713)) (.fork (leaf 4506097) (leaf 4555249))) (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4407799) (leaf 4456951))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (leaf 9664815120))))) (.fork (.fork (.fork (leaf 1204235) (.fork (leaf 10201686040) (leaf 1335307))) (.fork (.fork (leaf 1335435) (leaf 1531915)) (.fork (leaf 1532043) (leaf 1597451)))) (.fork (.fork (leaf 1597579) (.fork (leaf 13690830859) (leaf 13691347020))) (.fork (.fork (leaf 1794187) (leaf 1925259)) (.fork (leaf 1990667) (leaf 1990795)))))) (.fork (.fork (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 94567664025616) (leaf 95667175669776)))) (.fork (.fork (leaf 98965710602256) (.fork (leaf 9664159760) (leaf 12550537232))) (.fork (.fork (leaf 9664225296) (leaf 13087408144)) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 113259361976336) (.fork (leaf 117657408552976) (leaf 9664421904))) (.fork (.fork (leaf 14698020880) (leaf 9664552976)) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10201751576) (leaf 1335315))) (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11543928876) (leaf 11678146606)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080799796) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 1597459)) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))) (.fork (.fork (leaf 13825630286) (leaf 14362501206)) (.fork (leaf 1204315) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16644202616)) (.fork (leaf 10939990040) (leaf 12550602776)))) (.fork (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 14698086424))) (.fork (.fork (leaf 15771828248) (leaf 16308699160)) (.fork (leaf 11544059948) (leaf 11678277678)))))) (.fork (.fork (.fork (.fork (leaf 12080930868) (.fork (leaf 1531939) (leaf 1335355))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 13825761358))) (.fork (.fork (leaf 14362632278) (leaf 1335387)) (.fork (leaf 1794211) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 1335411))) (.fork (.fork (leaf 1990819) (leaf 16644333688)) (.fork (leaf 12550766636) (leaf 13087637548)))) (.fork (.fork (.fork (leaf 112161729380396) (leaf 16308863020)) (.fork (leaf 12550783022) (leaf 13087653934))) (.fork (.fork (leaf 112161863598126) (leaf 16308879406)) (.fork (leaf 12550832180) (leaf 13087703092))))))) (.fork (.fork (.fork (.fork (.fork (leaf 112162266251316) (.fork (leaf 16308928564) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 13825957966) (leaf 1531995))) (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (.fork (leaf 16644530296) (leaf 13423370312))) (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 13826023502) (leaf 14362894422)))) (.fork (.fork (.fork (leaf 745539) (leaf 1597531)) (.fork (leaf 1794243) (leaf 1597547))) (.fork (.fork (leaf 1925315) (leaf 1990723)) (.fork (leaf 1597555) (leaf 1990851)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 16309092424))) (.fork (.fork (leaf 113263388508236) (leaf 117661435084876)) (.fork (leaf 13690953804) (leaf 14698512460)))) (.fork (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))) (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 16309141582) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1990875))) (.fork (.fork (leaf 1990763) (leaf 16644989048)) (.fork (leaf 113) (leaf 97)))) (.fork (.fork (.fork (leaf 77) (leaf 17)) (.fork (leaf 84) (leaf 54))) (.fork (.fork (leaf 240) (leaf 224)) (.fork (leaf 213) (leaf 168)))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x9248538431ba1fe00ff887fd43ffa1974050024f4127d212e049dcb33a19e10cfa80fce07ea03f601d6c0f1607aa19b822061122c0639039620e610d7806c5039306e010d8805c44efb8129811a410090a70863743fe21ff50ffe865d0140093d049f484b81277217c8667433c219b9a1d580f0807a403e680fa00c7c0818448b01cb1073086bc036281c980e6e06c402e2277dc08ce82344112015c80824860c422da3ac8201212490a6e8538431ba1fe90ff687fc43fea1ffd0cba0280127a093e9097024ee42f6817c80be605f402fa8cce80b5e336919b82cdcd0a3c051f03aa81d580f04078403d101e900f8807cc03e681f3c07d0049703e921f19103089160146016900e58872d41cc21af00d7c06c5038101cdc0d9a06c402a1a77dc0a3409244233a08d10f7c84530112011300618041243db2116c08b407ca51d601ee90c18852f027f817e04e8085d266742f7743afb33f83fc0cce80fd8075b03c581ea807c895f609248538431ba1fe00ff887fd43ffa1974050024f4127d212e049dc85f3199d018ec0c78063e031c80b800cac333f03ad81e2c0f540818448b01cb10e5c8398435e00d800d8a0734039b81b780d88060c424fa77dc0bfe844a04690402527a0cce85eee840c247702004201212490a6e85384172218dd0ff007fa43fda1ff10ffa87fe03ffa1974050024f4127d212e049dc85ed02fa017d40a88054502a30151c054805d503ab80eb00f0a078703d281f0c0f8a07d543ec81f680fb607dc03ef01f7c080e040b03e9a0fc160dc315a181f2169005180328031c86c2c655c85b802de00b800b7c0656019601f5d0fac862502a98cae80b2e847a023f011f4080683cc4506815300a36321801582127d08280416036e21b750dbe86bc035f01b0c0d9c06d401b601c080e3a0726039b81b340dee06f309e7a119d046885434306211e508c8844c0148017e00a0804f303dbacb110d6486b3432f8198806800683027284ea829ba14e10ffaa4f4127d212e049dc85ed018c214f5844414e10ffaa4f4127d212e049dc86a543532197c0cc406b2035b89b98249214e10ff887fd43ffa1974050024f4127d212e064bc329403eb218180b0a8714438aa1af00d7c0726039b81b740b88860c424fa1175639412490a7087fc43fea1ffd050024f4127d212e064f0328019408119d0d9c86bc036e0127d0954053561c1045363d1053843fe21ff549e824fa425c093b90c16c89a0a7087fd43ffa93d049f484b81277210f809ba04de15bd2c9a50954053518e6310c824921ff149e824fa5929a127d0bfc044c036e215d50d781c4a0a7087fc43fea197449e824fa425c0112c0b6a05c458c005748249214e10c6e87fb43fe21ff50ffc07ff428701974050024f4127d212e049dc85f302fa017d4093e86dc436ea1b790d7806be01b001b500df606fd038101c740e4c073c036b81c6c0df2047602e2a18740904050302d6a14340b3e852d032a85438249214e10ff887fd43ffa1974050024f4127d212e064183218024fa550036e414e10ff887fd43ffa0a0049e824fa425c0112c0b6a0234589385748249214e10ff687fc43fea1ffd0a1c065d0140093d049f484b81277217c80be804aa024a014d4621884ac18e600f310a36314e011a215c80b88872641ca21af006c0073e03a601b680cb4b16d091d24fa5898a11100896044c03dbac62505b031db422e81f59639031cc07990492429c21ff10ffa87ff432e80a0049e8049f436e21b750d7806be039b81b349f8c93e90954045c189287bb8249214e10ff887fd43ffa1974050024f418db818310e6e86bc036e01cf80e98049f429ab17e829ba14e10c6e87fb43fe21ff549e824fa425c00c000ca6060703dda14bc09fe31a503eba16a8d2ec08010ff6862502a98c6780806847e60f30200429ba14e10ff487fd527a093e9097024ee42f68153005608415020b0c5b1061805220283218bd0d1c86620d67053843fe21ff50cba24f4127d212e00ae685c44389a1af8393c14e10ff687fc43fea1ffd0a1c065d0140093d049f484b81277217c80be8060c432d229650b5418ae0a6e8538431b21fe90ffaa4f4127d212e049dc85ed1505218580c7086b6432f81ac80630853c6111053843fea93d049f484b8127721a590d2e865f033281ad80d6826e60a7087fc43fea1ff80ffe865d0140093d049f484b81277217c80d9c86cf41b421b490d7806be01b001b0c13a006d5036d01bb80e0a048d426fa150d0a0e11e60a7087fc43fea1ffd050024f4127d212e00aea82344389a1af8367c08010a6e853843fd21fed0ffaa4f4127d212e049dc85ed1839211f008fa040343eba11c8086c1a9b4245a49650c44053e033b293ec18c414e10ff887fd43ffa0a0049e824fa425c093b961c0843e026e8137809b42c8703eb2c3c860ba86bc037201bd80966847a183101eed0c0e13fa0a7087fb43fe21ff50ffe850e032e80a0049e824fa425c0b2ed0a0686f8435e01b380e4c153c08cd053843fda1ff10ffa87ff428701974050024f4127d212e049dc85f202fa0119d0d9c86cf41b421b490da686bc035f00d800d8606c5037200dd00e28073e03a601b9c0e2606ee038281ca80e7604b342c30171508f407d65859a182c0cb4859b0c570537429c21fed0ff887fd43ffa14380cba0280127a093e9097024ee42f9017cc0aea860c4222011300c0e07b7426901eed0a5e04ff183900f310a3605aa026fa150d0fae84ca4148018940aa60504184421ac90cbe068a034901408289c14e10fec07f803fd21ff549e824fa425c093b90bda099204dca18bd0d6c8617541b07fb422a8133009e8851441a22199034a4080159788435021b0403829c21ff549e824fa425c093b90cbc8663432f819900d6406b8137307ff527d210d0087c2cbc56f50538431ba1ff10ffa87fe03ffa1974050024f4127d212e049dc85f402fa81b380e3a0726039b8119d0b8a860c421a010f856f486530303818180b5a87bb43eb269bcd4dc12490a70863743fda1ff10ffa87ff428701974050024f4127d212e049dc85f202fa083585f3aafda42da019190e88874543a3a0e910d7806be036181b140d9c071d039301bdc0e2a071b039b01cfc0de6037003150c02904b005bf0259081c808cc846743062113009b4060a427304fa829c21ff10ffa87ff432e80a0049e824fa425c093b90be405c557f5a11300ae404e603062bfd00b0c0467430521369414414e10ff887fd43ffa93d049f484b81277217c8f49c12490a7087fc43fea1ff80ffe8280127a093e9097024ee42fa017d408cc82344256010f9296414e10c6e87fc43fea197449e824fa425c0bf280b8887264393a1af00d7c074403898cdd8249214e10ff887fd43ff01ffd0cba0280127a093e9097024ee42fa017d404b005bd17d9a1d110d7806ce038e81c985d06119e0a70863743fe21ff50ffe8280127a093e9097024ee42fa017d40c8c85fc02b9a1c4d0d7c06cf038f01c9c08ce843e19f70492429c218dd0ff887fd43ffa0a0049e824fa425c093b95b1a2f80024fa112c0ae887124389a1af00d7c06ff03a201b3c0c8c82344233217f00a5804de5df1063743fe293d00db88370435e01b140e2403a419bb0492429ba14e105c8863743fd21fed0ff887fd43ffa93d049f484b81277217d00bea2d5b1735216bc5d022b3f17ac217500ebc079203d9018ec0fc687f542d200a315ac41009092485384172218dd0ff887fd43ff01ffd0cba0280127a093e9097024ee42f9817d415a684bb025e00f6008142ed516c68bcbc093e86dc436fa0dc10d7806c3036281c1c0e24073701c400e900550064642fe03ca0306414e10c6e87fc43fea1ff80ffea4f4127d212e049dc85f302fa8112c5e2886bc038381c485d6282a802dd815dd0ae885fc02b521919071086c30e8f0538431ba1ff10ffa87fe03ffa0a0049e824fa425c093b90be605f5037f81c380e88064642fe014b05dd002344233213785df086be01c201c4c055015de0a7087fb43fe21ff50ffe850e032e80a0049e824fa425c01c0c0e7005434306213e429b414e10ff887fd43ff01ffd49e824fa425c093b90be605f50367a1b490d7c06c301c201c4c0e5402a8131d0492429c218dd0ff887fd43ff01ffd050024f4127d212e049dc85f302fa816f00b7c065601960ba80093e844b02da8bac50d7806cc037b01c3809f6056a0232011990d9e86be01c201c4c055015d20a7087fc43fea1ff80ffe865d0140093d049f484b81277217d00bea06ce038e81c985d0608d20a7087fc43fea1ff80ffe865d0140093d049f484b81277217d00bea06dc436ea1af00d7c06ce038e81c980e6e06cd037b8183109f6046402332119d0ae4043e02d685c68201212490a70863743fea93d049f484b812772103808d4046b0236011b40750077c03c181e180f1c078f01e401e4c0f28b94608048492429c218dd0ffaa4f4127d212e049dcad841726a103808d4046b0236011b4093803a803be01e0c0f0c078e03c780f200f260405010204ed50c72508608048492429ba14e105c8863743fd21fed0ff887fd43ff01ffd0cba0280127a093e9097024ee42f9817d00bea0ad3425c812e8097a075303bd81e8c0f4c07ad03d701ebc07b007b30203010280f6a87a74146016905b548328031c86c2c5be6049f436e21b750d7806be036701b500df6071d039301cdc0e7806cd02e2217150c3a02d809fa214dd0a7087fa43fe21ff50ffc07ff527a093e9097024ee42f6817d00bea0434021f0137856f4847602d6a14340b2a03d04186011cc0916a9d027bf053843fe21ff50ffc07ff432e80a0049e824fa425c093b90be605f402fa8112c0b6a05c4439321c9d0e54872b435e01af80d8606c5038701d300daa06e3037e00e100e26073d036901c1805500574430e808d108cc856a42c1010d0087c04de15bd2b7050a7e050b023c0254829c21fe90ff887fd43ffa1974050024f4127d212e049dc85ed02a1a19690a4e062201e820c3008e6062f492ca1ac90cbe19da09248538431ba1ff10ffa87fe03ffa197449e824fa425c093b90be605f516c6817110e4c8727435e01af80db8074401c201c4c093e864641540112c0bf815de0924863743fea16d00b6a0646424fa0e910d8a0dc208048492429c20b910c6e87fc43fea1ffd0cba0280127a093e9097024ee42f9017500c7e032003ca018ec567e1df5024fa1b710dba86de435e01af806c006ce039301cdc0e6c06bf02e2277dc08248467411a2116c08b4a12209248537429c20b910c6e87fa43fda1ff10ffa87fe03ffa197449e824fa425c093b90bda05f402fa81258049804aa024a0acfc56348434021f010e009ba04de026d0ade90a2e2b99168a02b4d3bee860f0184018500ebc079203d901f380fba07f203f1a1fd50d7685a4035e01b500df6071d0393011d80b8885c5428680b600b5a87c242ca80c3008e613de54e80197c0c648338029f048b8201214e105c88636431ba1fe90ff887fd43ffa93d049f484b81277217b40be805f5025c812f0097a075303bd81e8c0f4c07ad03d780f600f6607b403daa1e9d0b4c2c4d4194018e40a6a1b0b164381ead59c4845c03cfa69bc24b28676433d2197c0cce06b2035c8264831c414e10ff887fd43ff01ffd0cba0280127a093e9097024ee42f9817d0599286bc036701b500df606fd038101cf008cc847602a1a18753d1414e10ff887fd43ffa0a0049f484b8037201bd8096684fa023d01e7d34de09120a7087fc43fea1ff80ffe865d0140093d049f484b81277217d00bea060b02ff0b2740b8885c542b9011990d9c8368435e00d800dc8074c038f812cd0cb4859b0b5b053843fe21ff50ffc07ff432e80a0049e824fa425c093b90be605f40393a1cad0d7c06c5036a81bf00dfc073d03832bce829c21ff10ffa87ff432e80a0049e824fa425c0181808ba2c6403062b1c80b8889c90393211990d78056e038a0587829c21ff10ffa87ff4140093d049f484b802b9015b008cc8587436721af038a414e10ff687fc43fea14380cba24f4127d212e00e6e873a435e01b0c0dac06e4038a01d300e5404b34162219690b8a82cc09070537429c21fe90ff687fc43fea1ff80ffe865d0140093d049f484b8154887d4c57d68578022e81199574e2c1642da017110e4c8727435e01af80dc806d5037e01cf40e9604761611a14fc052804b341e8211e806180473108a8244829c21ff10ffa87fe03ffa197449e824fa425c093b90be605f40285135d829c218dd0ff487fc43fea1ff80ffe865d127a093e9097024ee42f6817cc0be805f5032321d110e8a86bc035f01b500df6071d039301cf00e2a047602e2217150c3a050d016c015b40b5a83d042c3216540618047302a904f790cbe4f5a09248538431ba1ff10ffa87fe03ffa1974050024f4127d212e049dc85f302fa0aef908b804af15e5a17f00bfc064643a221af00da806fb037e81c080e78047602a1a18753d0c14e10c6e87fc43fea1ffd0cba0280127a093e9097024ee42f90aa5c306414e10c6e87fc43fea1ffd0cba0280127a093e9097024ee42f901199574e060c5529216d00c8c8745435f01bdc0e6c28280c150538431ba1ff10ffa865d127a093e9097005fc02b9019190b888744435e07268249214e10ff487fc43fea1ffd49e824fa425c093b90be805b8012c016f40b7e04b201700ae090972075303bd81ed50b4cade205c88637527a093e915a68308030a018e93ddc93e90f2c283604908537429c21fed0ff887fd43ffa93d049f484b81277217d00bea2b5843d181eb40f6a87a744f321eb10f56847d03128154c0b2e86a543532197c0cc40338033b8494c245414e105c8863743fe21ff50ffea4f4127d212e049dc85f402fa82b4d0c1e030803090184c0c28063f03e701f740fe8063a03f1aa09c3fac10090a6e85384172218dd0ff487fb43fe21ff50ffea4f4127d212e049dc85f402fa8101815a6860f0184018480c260614031f81d780f2407b203e701f740fe407f4031d018ec0fc687f542d200a31368c100909248537429c20b910ff487fb43fe21ff50ffe8280127a093e9097024ee42fa017d452a284b9025d012ec0978075303bd81e8c0f4c07ad03d780f600f6607b4020501ed50f4e828c02d20ab9d04b00467436720da10da486bc01b001b0c0e8806ee038f81ca819f6851b09bf02004249214dd0a70863743fd21ff10ffa87ff432e80a0049e824fa425c093b90bda29a54222011300f3caaaa42fc0182c0bf8057202e2227240e4c83944233a1af006c0045c025781d100e9806ee03cfa19190cb484df427f80ca00c44051a028d86c2c07a087964186011cc0a4421534317a12fc0d64865f032f019d80806843524b30538431ba1ff10ffa87ff432e80a0049e824fa425c093b90be42a870fa98183155220467422e8117054a4860a42da01cd90c8c86be0e8b0538431ba1ff10ffa865d127a093e9097006ce483b06d2829c21ff10ffa87ff432e80a0049e824fa425c00ca00a6a1b0b153a2181808ba060c4233a1ced0d8a1b4e09248537429c218dd0ff687fc43fea1ffd0cba0280127a093e9097007ab552920b6053e204df437720d8006d00394039c8119d0b8a860c42298117009580300032981e7d0a5e04ff5479053843fe21ff50ffc07ff432e893d049f484b81277217cc0bea05c4439321c9d0d7806be038700e100e26056a01540573829c218d90fec07f803fd21fed0ff887fd43ff01ffd0cba0280127a093e9097024ee42fa017d453e204df437621bb50ddc86ef435e01af806c006c314e401b540e0806db01c801eb12774854343128154c08de047941480141054148616030b818e10d6c865f01ac017e53e8c14e10ff007fa43fda1ff549e824fa425c093b90bda062f435921acd0cbe0662034501a480698069b0351814080568057c42c921658289c09210a6e8538431b21fe90ff687fd43ffa93d049f484b81277217b40a34051b01e821e590618047302910a6e053a009920317a18c90c708624029f01ad91de2065f0249a19ec251408010ff486b2532c2197c0a98065e130e93de829c21ff10ffa87fe03ffa93d049f484b81277217c80bea070a038b01c680ab8058f0b3f0537429c21fed0ffaa4f4127d212e049dc85ed0312811f40c5e82444243a1acd086a0436025a81988402c14e10c6e87fa43fe21ff50ffc07ff432e80a0049e824fa425c093b90be605f5011a21b390d9e8368436921b4d0d7806be01b001b0c0d8a06f6038701d100e9806f501c201c4c0ddc071f039501cec055004df42e2217150a34051b0150015081cc282d802da00f410f2c84ee02ca819190618047303cf2a5a40c1885754303056a829ba14e10ff887fd43ffa1974050024f4127d212e049dc85ed02fc0182c09f6065a43cfa188809fe062f43592197c169a843527bd0402429ba14e105c8863743fd21fed0ff887fd43ff01ffd0cba0280127a093e9097024ee42f9017cc0be805f50569a183c061006120309818500c7e075e03c901ec80f9c07dd03fa018e80c7607e343faa1690051828271464008d10d9c86cf41b421b490da686bc035f00d800d8606c5035d80d900dc8070a038701c500e3406d5037381bf007080713036d01bb80e3e072a039d81049055005c442e2a08b051aa04b3429f80a8051ca8432026faa3dc0ad4055a42baa16a80bfc0476028604ca829c21ff10ffaa4f4127d212e049dca8ed4305815b02c3c14e10ff887fd43ffa1974050024f412f4860c829c21ff10ffa87fe03ffa93d049f484b81277217d00bea059f0219a4ee909ac050b08f3053843fe21ff50ffc07ff527a093e9097024ee42fa017d40480047f0b5b02004201214dd0a7087f603fb81fe00ff207fb43fe21ff50ffc07ff432e8134c050024f4127d212e049dc85ed02fa017d40898286143dca15e008ba0467436720da10da486d3435e00d800d8606c5035d81b900e2806da038f81ca80e76041242e221715084a02d802b9015b40c188586418000c100aa4021805a820ab00f7a93ba429701fbd0b5a84ff023781894090a287b432f819b40d2c069d09eb21628086e84170abd0200429c2171d0ff207fa43fda1ff549e824fa425c093b90bda065e033781a180d560403422b8153009e884cd02e5a185c0c5e859449eb86b38201214e10ff887fd43ffa1974050024f4127d212e049dc85f21423010490d7686bd435e01af80d9c0726039b81cd808ce85c4422e015c80c1418320a7087fc43fea1ffd0cba0280127a093e9097024ee42f9008b008ce86ce436921b4d0d7806c3036280de00dec0735039501cec09cc05c442b9018310c1484ce029984fa8201212490a6e853843fda1ff10ffa87fe03ffa1974050024f4127d212e049dc85f202f9817d44f408494012c016f40b7e04b2025701fbd0fdc862502a989eec08ce86ce4367a0da10da486d3435e01af806c006c3036281aec06c8070a038701cd40daa06fc037f00e100e2606da038281cec0824855a02b500aa0086684cb026b009b0099c054343dea18280520052f0306217e00bfc07b94296a13fc0a08050d423b212390b860574422209f450cbe068a034901408289408010a7085c743fd21ff50ffe84d3127a093e9097024ee42f6819fc0d0406960359013ad0c5e85da026121530082c0ac20a7087fc43fea1ff80ffe865d0140093d049f484b81277210f809ba04de0efba1aed0d7806ce036a01bec0dfa07020233211d80a86844c0286852d8249214e10ff887fd43ff01ffd050024f4127d212e049dc85f302fa89e053bee86bb435fa1af006c006ce038381c480dbc070f01540127d089605b502ba21199058015aa08048492429ba14e10ff487fb43fe21ff50ffe850e032e80a0049e824fa425c093b90bda05f21390a11100896044c024fa1ee50db886dd436f21af00d7c0360036701bb00e04073701c001c6c0e4a0736035f8119d0824845302160116c08b4042d0217010940fdc85c243dea18280a6c059d42d5014bc09fe060c43cea17e04e74851a03e120c3042c284cd03010189009e8862f527d86868100214e10ff487fc43fea1ffd0cba0280127d212e009be8543425f00a4009d6868243422197c0cc8065e019a0100d08e4054c021b020c8201212490a7087fc43fea1ff80ffe865d0140093d049f484b81277217cc0be805f5011a21b390d9e8368436921af00d7c0360036181aec06c806dc037f81c380dc606e701c201c4c0db406ee038f81c140e540412424fa0aa00b6a057442bba17190ad4857d0160017f80b7605ad473089b9809be84334265212300a4e095208048492429c21fed0ff887fd43ffa14380cba0280127a093e9097024ee42fa017d4099c042f029b04ee90948150e08048492429c21ff10ffa87ff432e80a0049e824fa425c010100826043b0112008d10d9c86cf41b421b490da686bc035f00d800d8606c5035d81b580db806e401ba00de00dec070a038701c500e340724039a81b1c0daa06e3037a81bf00dfc0713036d01bb80e3e0705039501cec4c3885b813238127d04a005b502e3299400c1885fe03dca9a2d0b76056a133da15d10a84042204a9053843fda1ff10ffa87fe03ffa143849e824fa425c093b90be805f50242016b508e84eea08048248429ba14e10ff487fb43fea93d049f484b81277217b40ad405c242ba216540b54054a0211810880f3a850d03e120c3008e626580317a18c90c460624029f06c2c1de20487423d849383fd21ac90d66865f033101a7c0d46058e0b27053843fe21ff549e824fa425c093b90c160ec40aed04024249214e10ff687fd43ffa93d049f484b80255016f40b7e04ae03f7a15a80fdc85530312898b80f3a851b0247212350b8604220ae90200429c21fed0ffaa4f4127d212e03c24047d02cba1a950d4c865f033100ce006600244421a84038201212490a7087fb43fe21ff50ffe850e032e80a0049e824fa425c093b90be405c44efa81715093ea59312e62182c4bd025f9426b0134909ec03040299809e00ad4054342baa14b5084414360804853843fe21ff50ffe8280127a093e9097024ee42f9017d44b6084df42ae2108c0afc15d60a7087fc43fea1ff80ffe8280127a093e9097024ee42f9017d40a34051b01500150809b8026c0730a11dc096684f202122166809cc056b02c3013e8305414e10ff687fc43fea1ff80ffe850e032e80a0049e824fa425c093b90be405f50306217f80ad8056f02730161c0ab825ab0269096c10a34051b026e2260829c21ff10ffe828012d304df829c21ff10ffe8280029984fd8201212490a7087fc43fea1ffd0cba0280127a093e9097024ee42fa017d41bea021002a1a12b40b3e4eea08048492429c21ff10ffa87ff4140093d049f484b81277217c80be805f504e8012b008ba055c02cf839842774821009bf04024249214dd0a70863743fc01fe90ff687fc43fea1ff80ffe850e032e80a0049e824fa425c093b90be405f302fa017d4122c0ad303f300fd00fd407eb03ad01e2807a807c703ea01fb50fc488184146016900e58872d439721cbd073086bc035f00d800d8606c5038101c740e4c0737036680e000e16071b039b01cfc0dbc074601c601b100c54064642c7877dc0c8e02344233a2491090a252b42020111c093e82580256011740b8a855c02cf85ad8201212490a6e853842e3a1fe00ff487fb43fe21ff50ffe850e032e80a0049e824fa425c093b90bda05f20209220e10458045b022d01298089404a5029b01f910c1407bc42e221ee10a86860c427f816e00a3405f801f0285d1061805ca030101890256a862f432f86b283fc893d00ec4076503b581db4fc041fe00ff207fc43fea16300b1a1dbe0804849243fc01fe43ba224d442070103c08d4049a024d812700750077c03c181e180f16878e03c780f200f260794020280810092c13b50ec5063743fc01fe44992864503ae01eb80fb407f303f3a2b4c3ba41fe440d085b81087893080eca076b3f010402429c20b910c6e87f803fe21ff50ffc07ff432e80a0048b084ba025d81d500f4807aa41ec01ed0080c05cf1233809c109c4851a028e01508087e24990306a1cdd0e7086bc035f01d100e7a074b03232187c0bf805b40c9f0492429c218dd0ff887fd43ff01ffd0cba0280123ca1af00d9c0707038901c740e4c07370154018390bf8064643a3a0e910d8606c501c400dc01d88207202ba2171908968cf60a70863743fe21ff50ffc07ff432e80a000e1c07440762019190bf8060e439c283590d7c038405510538431ba1ff10ffa87ff432e80a000dd886ee435e00d800e8807390323217f0307412490ff02454424e9f288201212490a7082e4431ba1fe00ff887fd43ffa1974050022df03f300fd00fd407eb03f601d680f1403d403e380f900fa8233b11b6a8e2408ce825811d18907c0c1a8737439c21ce510ae86bc035f00d800a8406bb036e01d100e9606ee02092127d0c8c842d025308f7d09c485fa0178064f829c20b910ff007fc43fea1ffd0cba028002c208f310bc805cc02f3818140bcc05e503de28f7c0c1c85f81201a1af00dcc06ec0271a13890a3404ed09950402429ba14e10c6e87f803fda1ff10ffa87fe03ffa14380d7606cc037f81c580e340724052da10490a6c058f02e1219340bfa042c02cea16a805a8216b43dc21e690fda8515028d013fc42e80f820924853843fe21ffd05000737439c21ce510ae86bc035f00d800a3406dc037381bb8093e84e2422504ca8201214e105c887fc43fea1ffd0cba028011d6017594778060e439ba1af00d760735474b0402429c20b910c6e87fc43ffa0a00113005de02fd013890c8c842d03a32104906c01afe0804872d41cc21af80d8a073603620182908b4104a08048492429c20b910ff687fc43fea1ffd0a1c065d014001010088e041e024fa1b710dba86bc035f01bb00e6e06ea0271218350bce04f809a50402429c20b910c6e87fc43fea1ffd0cba0280036720da10da686bc01b001b140e580744037701cec0c8c860d4307217e80bfa05d642f3854bd083c138a08048492429c20b910c6e87fc43fea1ffd0cba0280011a21b390d9e8368436921b4d0d7806be01b001b0c0d8a06dc039601d100dc606ee038681c7c0e54073b0323218350c1c85fa0326019340bfa05d642e32179c0bcc152f4271a138904200423012a01598093e85bd1cc30492429ba14e105c8863743fc01fe90ff687fc43fea1ffd0cba0280021a010fc0870043b0efba28350fc486bb435ea1afd0d88851702d281af00d7c0360036281b280d9c0702039301cdc0d9a0380039281d180730060d430721919060005f802fe8191c0bf4064c032681ee10bac85c642f2018140c0807bc427f88bf808cc825808c90492429ba14e10ff007fa43fda1ff10ffa87ff428701974050004440229212500b848536016a0150d0fda851a01f0211cc0a44030c07788854d24b28260019c2197c95ac12490a7082e4431ba1ff10ffa87fe03ffa1974050021fb4184018480c7e064203af01e480f6407ce03ee81fc80b9a02e8031d08aa5087e043e021d877dd0d7686bf435e00d800d9c0707038901c740e4c073701d001b780e1e02a80306a18391d88207202ba217190896049f42de816b51cc218d208048492429c21ff10ffa87ff432e80a00442c86ce4367a0da10da486d3435e01af806c006c3036281aec0db8037401bc01bd80e1c0735036381b540dc606fe01c201c4c0ddc071f038281ca80e76060d4307217f809cc0ec4113ba112c0448049f4a97a10490b7e04ce0c1504024249214e10ff887fd43ff01ffd0500225f42b7816d4093e825802df812c80c1484fa4267010493c3e851a028d8135008ee109208048492429c21ff10ffa87ff432e80a000b8c8574416808920093e825802de816fc0964060a427d2133808249e1f42a70e618201209404488223f08250402429c21ff10ffe82801d0102004201209210a6e87fa43fda1ff50ffc07ff4212810102a5e84cb026701ef50c14852f02dd815fc0fde85744154216b00b56079d43faa145c08fa0625028a21a490d26865f033100ce0066006770201a124d08e404b4090f04024249214e10ff887fd43ffa1974050002344233a112c04480258024fa1b710dba86de435e01af806c00737039b01afc0c1a841242c20116830541009092485384172218dd0ff687fc43fea1ff80ffe850e032e80a002468851d028f0147c0eaa078203d101f100f9607cc03e681f3c092e21b3439ba1ce10e72873a439da1af00d7c0360036181b140d76070e038b01c680e48073e037381c4c0ddc07050369877dc0b1e0543411a2119d0a34051c0112011300824845b0216810b80858056a02e121389099485cc02ef017880c54057342e1859d8201214dd0a7082e443fda1ff10ffa87fe03ffa14380cba02800306a18390bf005fe02fd81ed9426c214f435e01b300dac070e038b01c680e48072c02c78286d0bc805e70302817980c0805e503dd215a80b8484ff10b5a14540a34051b028e01ef90f2e87d250ba21b3d06d0952f435f00d8008080224038981bb8090404e242cea108c0b8615d20a7087fc43ffa0a0004688467422201191084a85860a7087fc43fea1ffd0cba028002a1a138d0e0883600ddd0200429ba171d0ff48473029100c3042a684bf01300100d0b968666433386ad8283213ad0d1e86640d090402429c21ff10ffa87ff432e80a000d9c06e6037601c080468846742a1a08900b08051a026501389085a04f80209211910d7a86be0d9b0537429c21fe90ff687fc43fea1ffd0cba0280021a010fc3bee8a0d43e321aed0d88851702d281af00d8a070201cc0150d1436851a028e017900f7c87d2423983bc406181259433aa6c2d0cce065b031181ad43174100909248537429c20b910c6e87f803fc81fed0ff887fd43ffa19740500054502a3817540eae03ac03c281e940f8607c503eaa1f640fb607dc03ef01f7c0b9c05d203b6a83580c1c85fc032321d11074886bc036281b380e24072601b8081c80ae885c6422580b40093e82580233a10d0087e043e0506a145d065c18dd0ff887fd439ba1ce10d7806be03a201c4c0c8c85b419b902484249214dd0a70863743fd21fed0ff887fd43ff01ffd0a1c065d0140018350c1c85f802fe017f80c8c87b743a221d150e8e83a4435e01af80d8606c5036701c080e24071d039301cf0074006f7039b01cfc0de603700273081c80ae885c642220112c08ca049f4255016f40b7e04b2031601f5d0b5a8e610305211f40c6885434279813e90620829002658141040f802444245208e00a740493433ba19e10cc40664034981a30b72c14dd06708672432f81988068016e84341813940a7209d20924853843fe21ff50ffe828002b9016d408cc8258093f0492429c20b910c6e87f803fc81ff10ffa87ff432e80a0040a683ac03e281f550fb807df02e901db520fa1f3c0c1b0492429c20b910c6e87f803fc81fed0ff887fd43ff01ffd0a1c065d014007ea90a3c051f03ab01e9007c887cd01f40125c0ed6a01d421f810f808701df7435da1af50d8486c4435e01af80d8606c5038101c740e4c0737036b81c6c0718039802a1a17150c1a848202c78286d1cc285e602f2859f8201214e105c887fb43fe21ff50ffc07ff42870197405001fdf0306a18390bfc05fb0ff821b3906d086d2441721af006c006c3028d81b580e2c071a039601c340e3e072a02c78286d0b8a85c442f3817980bca056f0a97a159808080e614241059f8201214e10ff887fd43ffa1974050002344233a15c8044805c44a9da1c99085a06bc035d84128201214e105c887fb43fe21ff50ffc07ff42870197405000737439c21ce50e74873b435e01af806c006c3036281aec0e2c071a039f01b9c0ddc070d038f81c140e5406d302c78150d0b8a85c4411a2119d0a34051c011201130057004124216810b8085804e242b3013291cc285cc0315059f829c21fe00ff887fd43ffa197405001f4f0306a1cdd0e708739439d21ced0d7806be01b001b0c0d8a06bb036e01c580e34072c03a201cc80ddc070d038f81c140e5406d302e2a17113ea61f814fc1a1d7c3ea81fb20ffc058f3eff07f903a79ebc8201212490a7082e4431ba1fe00ff887fd43ff01ffd0cba02800fab841f40c8c875b0326016d80c94064e0efb8127d04688467443c008b0095e04ac02092150d083c041f028e0178c09c485d642f5817a80b3e05660b5b07f803ae81fa93bee2a360ff007aa41ec01ed083ec12490a7082e4431ba1fe00ff207fc43fea1ffd0cba028002fb87ca90ea807aa43da0174c0eca907d0307217f00c8c874443a2a0e910d7806be036281b380e4c073601b8017110b6a0572024fa7a4c23341fe03e4c875b43af923b8201212490a70863743fe21ff50ffe865d014007af13d70863a0f63a1af00d7606dc039601cd43bee1f01011a2119d3e06049f4df581298088e044a030721711082485fa0393a0e51085a54a608049ef4105f0538431ba1ff10ffa87ff432e80a000da486d3436181b140e54073b3d7d0402429c20b910ff887fd43ffa197405001edd030721ce50e768360036281bb80da602344233a107808ba045c02712179c305410090a7082e4431ba1ff10ffa87ff432e80a000c9805fa02e2217590728872a42f380d800d8606ee036901389083c08d20a70863743fe21ff50ffe865d014001c980e6e05c44326060e83fc01fe40ede877824690492429c20b910ff887fd43ffa197405001de5491a21d780f2407b203e701f740fe405cd0174077d43d2286bc036701c980e6e05c44307215c8046884664efba1af50d7e86be01b001cd80dbc049f422e81170305410090924853843fd21ff10ffa87ff432e80a000d7606dc01ba01c500e6a049f4255077dc151a060e42ff01ee53cd004124112008d10d9e8368436921af806c006c3037f01bb80e0a1e1f428a814680a3607c243cea11ccf2ac10090a7087fc43fea1ffd0cba02800202008b02a7684674267010c80da4860a4361816190e54056c0b8902004201209210a6e853843fd21fed0ff887fd43ff01ffd0cba028002092104c044802344367a0da10da486be01b001b0c0d8e06d5037f01bb80e0a072a02e2a171105a0056f0f0fa14680a3807c2423b81fd50a4404244186012f80a0c868d43472197c0cc4065e033b019c808068493423e0da2829c21fed0ff887fd43ffa14380cba028002722138d1bea04d2427b85438100210090490853843fd21ff10ffe82800237808e008e404730249a1f090cf0851a03320198c08068425020920890098c02344286a1b3d0d7c1bf208049bd70fff0402429c21ff10ffa87ff432e80a000b6a044b02e221c990e5486bc036181aec0da46f6208048492429c218dd0ff007fc43fea1ffd0cba028003f6019190e888746435e00d800d9c07260dc021afcded414dd0c6e87f803fc81fe90ff687ff431d818f00c7a063e0194018e4368a07e601fa01fac0eb4075b03c501e2c07a807aa03e381f500faa076f4ed7a10d0087e0a0d43f12145c0b4a751609248538431ba1ff10ffa87ff432e80a003ae81c930306a18390c060607032b8194c11301ca84ecba1af00d9c0726011a212982e2410090a7082e443fda1ff10ffa87fe03ffa14380cba028001ba01c580e340a5b42c7817780bba04e24272213490864042f02168167c08ce8368436920d800d86070d038f81ca80acc0e610b8b04024249214e105c8863743fe21ff50ffe865d014001958065805bc0dd3a18350e6e8738439ca1ce90e7686bc035f00d800d8606c5035d81b700dce06ee038681c7c0e0a06d3052ca119d0468844a02528111c0a868412428d03985085a042e0271239882b3414e10c6e87f803fd21ff10ffa87ff432e80a0039e8846f023980f810a341d2e432b00cb0374e860d429381ce90a8686c30e0b0492429c20b910c6e87f803fda1ff10ffa87ff42870197405001c930306a18390c0e0657030301ef10fc89d07429386e010d7806dc037c0296d093e850302ee017780954050d4d3781bf10fc486be021f81bb4272414e105c887fb43fe21ff50ffe850e032e80a000a8687024381a1af00d7c06f8052da1bf00a0605dc0a190248429c218dd0fec07f703fc01fe40ff687fc43fea1ffd0cba02800e1d81f89087e1c5b0e49818350c1c830003018181c0cae06060329822600fc89ca84128072f108f4047b023e8124d0fca8676433ba19e50b4e065f0331019940b8a869d034e01aa80d34072642c5816e8056806bc02bca1c680aa4167a0c6c87f603fb81fe00ff20244419c219cd0cbe0664033b01a480698069b035581ad80d3c02b4031c2162ce45c100909248538417221fed0ff887ff428700a00370086bc036e01b9006e80a5b424fa177809c484d24217808b0259c14e10ff887fd43ff019740e70873a4df59bab8124214dd0a7087f803fda1ff10ffa865d01800181c0c0c07bc43f2214bc38de82500249a11580af4857b42a9016e40fca85a702e2a159d072883600e1b024842492171d0ff487fb4dc021af00db80a5b424fa175c095405cb4249a13340b6416e8428a218680c4c4f7a04908537429c218dd0ff007fb43fe21ff50ffe865d0140016e00cac05bc0dd3a18350fca8250039da11f40d8a0244436980ce108ce865f0229819d80cfc0493414c012d0255c080108048248429ba14e10c6c863743fc01fed0ff887fd43ffa197405001b5e432f819780cec067e034501a480d3e06ab035b049650c7086724d85819880fda868e035181470377a0493414c012d008f61bd50dfe216e00cac032c02df012ad0c1a87e44229811500e6e873b422b0100d0d7806c503de2104c0d7606f60369813f90824842a08cf053843fc01ff10ffa87ff432e80a0037329b6e416a01f9537d6060d4303818180f789ac20fc904024249214e10ff887fd43ffa197405000737439d21ced0d7806c3036281aec0e5406d302e22129804688438021d8412829ba14e10c6e87fa43fda1ff10ffa87ff432e80a000c4406530289a14510c1a8502426581ce50c34052301b0014190ddc04be04e10538431ba1fe90ff887fd43ff01ffd0cba02800128016c836cc1ba70dcca194c0c1a8738439d21af80d86072303951b798249214e10c6e87fc43fea1ffd0cba0280032b00b800c1a849f439ba1af036e412490a6e853842e3a1fe00ff687fc43fea6db905a807e54dc021af00db8049f429a86de10c0e0a5b43de2175c0a5e05cb42668189828a414e10ff887fd43ff019740e44072602db85c4829c21ff10ffa87ff432e80a000c1a865a439ba1af03a6414e10ff887fd432e817150c6a839441b00742810021fe90ff6847c023e8100d0b1c054c05910537431b21fe90ff6833803510496509168244433c219e9096804b5023e011f40cc806670409a0d400d72054c02c7018e1059083240b270402429ba14e105c887f903fd21fed0ffe9578421a05b602a26179a0c77a15100a8a054602a380a900eae078503c381e940f8607d903ed81f78080e040b02e7017480eda843f021f028350fa6851702d286c250a34051c03dfa0fc108e6030c0d858496509168244433b212d00a7c047d032f81f5d0d641a9b4311062e82e3a6b7c31b408010a6e863743fd21fed0ff899440ce020c000c0e065703030194c0f7687d6429786ab035da84720239869bd0968047b024520ce10cbe065e0b0f96e8829ba171d0c6c87fb43fea6b500fae9a5d4d4da0b500968047b01f82121906708675432f8199c0d5606b6035a818e1132485ee02f785cb8124214dd0c6c87fb423e8091106708672432f819880cec067e035b019f00c709ac00249a12d008ac05b909570492429ba14e10ff487fc43ffa0a0004a004b502d901494093e84a2436e21b75088806bc035f01b380d9a60e604908492431b21fe90ff684aa024a069bc353607d74d2aa11f404888338432f819d80d6c55ea0400863643fd21fed0ffa85950d2ea0b5007e09a7f092ca09110cec8678433d211f00cbe0664033381a880cc60350035c8100d0b1c063842a6018582c9c09210c6c87fa419c219c90cbe0662033b01a7c0d6c06a30249a16380c7085b2030b05928100209210ff487fb411c011c809268677433c219880cc8066b03318100d08f804cc02aa01154213414e10ff887fd432e817150b388726435e071a829ba14e10ff687fc43fea1ffd0cba028003eba11f40aa61a3102e2a1c9d0728872a4395a1af806c006c3036281bf80ddc073a0383009c10c1c8543425f017e00bfc07b74296a13fc33ca050432fb053843fe21ff50ffc07ff432e80a00343e86bc037601c080e3a073c01d0009c10a8685ad4ce086348100209210a6e853843fd21fed0ff887fd43ff01ffd0a1c065d014001b580dc804830259a114c08ca19f5013821bb50dde86be036181b540e26073d036d80e400e86047602baa4ee90c6885f802ff00c410f6e8504027f858a4cbec14dd0a7087fb43fe21ff50ffe865d0140012f833b0060e42fc017f80f6e84ff0adc209210a6e87fa411c0124d0cec865f033700ce00d0419490245214ec275c14e10ff887fd43ff01ffd0cba0280039c21ce50e7486be01b001b0c0daa073d036d01c7c0e840705023b04ee90c688543414203108124212490a6e853843fd21fed0ff887fd43ffa14380cba02800306a1cdd0e708739439d21af00d7c0360036181b580db806e403a601bf80e2606ee038281ca804e085c442e2a12f805b005b5024fa12a80a6a065a42a1a18880520197703eba120c08fa04b3422e011940f7685754297817e00bfc052d43dba141009fe197d411c0124d0cec865f033701a08329213ae0ff6824445afa0ce10998065f2dd10248429ba18d90ff487fc43fea165405a8059b01f8212cd08b8046503dda15d50bf005fe03dba13fc32b8865f033b01ad809268638411c018589ef414dd0b8e87fa433700ce00d0406b20275a652424b2848b433c214f80cc8062e418c21ab00c2e05ee0b9707f803fc81fe904700472088d0492429c21fed0ff887fd43ffa14380cba02800265864900c1a8737439d21af00d8606d6036e01b9006e8074c0395013490b8885c5429a016d40cb4849f44e8012cd0b36120e09248537429c218dd0ff687fc43fea1ffd0a1c065d01400181c0cae0653026921eed06e886ea4375a14bc0d7806be036181b380dfa0702039301cdc0dba071c02a1a17110c1c84a702ff015c8093e852d43dba11990a0804530256027890b3e068741a221f5d0cc40664023e81a2c0d285b9608048492429ba14e10ff207fb43fe21ff50ffe865d082703ba4246885c442e2a11a808d6046c0236811b80750077c03c181e180f1c078f03c98101404080495024b01d8905b002d0021f810f8141a83c4428b861a909aa04d70c51863090c06612a0a7082e443fe21ff50ffc07ff432e80a000c1a8737439c21ce50d7806be01b001c680e58074c037e01cf40e3e074202eb245100bd6065a42cf814fc0b5a850a01880634829c20b910ff687fc43fea1ff80ffe850e032e80a000b9805fb030721cdd0e70873a439da1af00d7c06c3036280dd006f006f6038701d300dea06fc037f01cc80e7a07050369813490a68060702a1a196930e8863302ef818790a4c04e6027ea119408bc45160a7087fc43ffa0a000a1a05e34296a0ae004f084f508cd0538431ba1ff10ffa87ff432e80a0030708603032b818180ca6184a42fd818390e6e8738439ca1ce90d7806be01b001b0c0e14071a037f01bb80e3e070502ae05cdd0b3e39860a7082e443fe21ff50ffe865d01400296d0bac86bc0396a1b380e6e06be030721b340ae4144e08cd0200429c2171d05c887fa43fda1ff10ffa87fe03ffa19740500060d439ba1ce10e72873a439da1af00d7c0360036181b140d98070a039601ccc0e9806e7037e01bf80e64073d037701c7c0e840705036985ed804e084be0be8817590bc81144032d217b10a5c053f029a015480efe97de03c6a16b50ab6847d0316818d10af006150188214102fd8865f032f01aac2dd085cb42660152c0806847201222165127ae19ca0fec07f703fc01fe40ff487ff426981a580d3a06af09eb2162805f0854b0abf053843fe21ff50ffc07ff414000b500aae061d02320143008cc844c09950537429c20b910c6e87fa43fe21ff50ffc07ff432e85cdd05e004c70262819540c6803c043bf21e550b5a84730186014880b2a050649ef2197c346c14e105c887fa43fe21ff50ffc07ff432e814680a3802a0026d839850780861e03caa19690b2a0314023980c3027bc85d6432f817ec0bc686a202a50594829c218dd0ff207fc43fea1ffd0cba028002dc01958065805bc02df0195005c0060d439ba1ce10e72873a435e01af806c006c3035d81b700e14072c039981bf807080713039e81bb80e3e0742038281ca82ed203b003b101d900ed4076c03b681dcc0eea077703a710408201212490a6e82e443fda1ff50ffe843f021f010e008760a0d428b85d590a8a054703c38127d0b6a52b209248538417221fe90ff687fd43ffa48d11d86055b023501df00f060793024a81e350f1883c442d1811f40aa6171842e185cb40bd805d64b9ba14680a3803c047e68795829c21ff10ffa87ff432e80a000a868270426381314296c14dd0a7087fb43fe21ff50ffe865d02658135c0c6a079543128165d0d4a86a7432f8199c067006950245214e828a414dd0a7085c7417221fe90ff687fc43fea1ff80ffe865d026980a000b8c8e6102d6a150d0c6882900b702132c2dc805d6415400c41099e0ed742b9a14100a4c077f4222017e00efc852f027f85ba10cbe0338033f81a080d2c02444275a11c8098482ec02a582b083fda1a280d240502051102e443fe217ec0bbe15ce0a7082e443fe21ffd0500027042f600bc02eb4100909248537429c20b910c6e87f903fd21fed0ff887fd43ff01ffd0cba02800104012e4097404bb03a981d500ef6077d03d181e980f5a07af03d981018081405cf02e981d9513cc843f021f0145c0f4e85a50b512195805c0060d439ba1ce10d7806be036e00e100e26049f4154016d408963b5e09248538431ba1fed0ff887fd43ff01ffd0a1c065d0140056cd05b005b50b3d8127d0db886dd436f21af00d7c0360037601c740e4c0737036b81c2c0e3607170138217150c1a848202c7839850c0c065302ae059f829ba14e10ff487fc43fea1ffd0cba02800255014d42ca6060d439ba1ce50e7486bc01b001b0c0e9806ee038f81ca80cb4827042e2a18880a34051c0730a0f410f6a8595023980c3027bc865f019c01ac80916853e0c5d02004124214dd0a70863743fd21fed0ff887fd43ff01ffd0cba028001800181c0c0c065303cfa1ead0a5e161e013821bb10ddc86bc01b001c280e2c071a01b401ce40ab8058f0307217e00bfc057203cf2119909fe04530ae0208e008e40493433ba19e10cc4066403438198c09e884cc0807053843fd21ff10ffa87fe03ffa19740500051a028e00f410f6a84730186057e40c1c8737439ca1ce90d780360036181c280e2c071a038f81ca80ab8058f02e2a39850b2a059f49ef211e80cbe033804890492429ba14e10ff687fc43fea1ff80ffe865d0140017e00bfc057203cf213fc0a4415d2435e01b380da8036c038e81c9808cc847602e2a12b02774859509ef2197c0670068d03590091109168505429f0143c31741fed0ffc050e036b01b900e140716038d015700b1e15c00259a11e80906824442ca80ce10cbe4f7a092487fb4229812b00b3e07ac423e8154c04888b5f419c21330183c109a04908492429c218d90ff487fb43fe21ff50ffc07ff428701974050005c4439321c9d0728872a435e01af806c006c3036b01b700dc8070e01c201c4c0ddc073a0154009c10c1a851a028e00a800c0c03d043daa15a808e6030c02ba211940896049f4255012cd08f404834122216540670865f033b01ad827bc849342d906388201214e105c8863743fc81ff10ffa87ff432e80a002abe84ba025d81d9509c486ee41b000da007280739011a218350c1c8572032b05c48201212490a7082e443fc81fed0ff887fd43ffa14380cba02800a8985445092c04940170048d1080e040b02e7017480eda95250306a18390c0e05fe0a9da134906e886bc036701c98046885720b89053843fe21ff50ffe865d0140054bc0468857202e221c9d2a520e520a7087fc43ffa0a000d9e8368435f00d800dce06ee155d053843fe21ffd05000737439c21ce50e7686bc035f00d800d8a06e7037701b4c08ce823444e80aaf82012103491dc1fe42a1a076203b692348201212490a7082e4431ba1ff10ffa87ff432e80a00298086560196016f00b7c060d439ba1ce10e72873a439da1af00d7c0360036181b140d9806dc01bc01bd80e5806fe038981cc80e7a06ee038f81c140e5406d30233a08d10898044b02730127d081e020407618119109f684cf02eb217ec299882b80a6985140272414e10ffc07ff428d0147009a8061e0bc70538417221ff10ffa87ff432e80a000b8c857342f1015341cc2139208048492429c20b910ff887fd432e852ac0b8887264393a41390d7806be02a28151c0f0e06dc03898127d089615d208048492429c21ff10ffa87ff432e80a000b6a149543c38102c093e86dc436ea1af00d7c06ce039b81b3408ce944e0c1b0402429c20b910ff687fc43fea1ffd0a1c065d014004138152285c5420280810289a85cc02fd818390e6e8738439ca1ce90e7686bc035f00d800d8606c5036600dd006f006f6038a01cb00e7c074c037f01cc80e7a06ee038281b4c08ce82344226015b4057004e60a270516808c884d202c2a138d0a3802a0032d20b30315c14e10ff887fd43ffa197405000534027da35a509a804c70296854389f807fc829c21ff10ffa87ff432e80a002880060d43072296d0ae406bc03670234829c20b910ff887ff414001cdd0e708739439da1af00d7c0360036281b300e28072c052d81b9c0ddc06d302eb2119d0468844c02b682ab905c887ff4267817ac0b0a11920a6e853843fd21fed0ff887fd43ff01ffd0cba028002f6817cc0be805f5048b020610f2a83c4439621cb50e5c828c02d201af00d7c036001b601bec0e3a0726039b81cf00d9a06f7037901874279e05c442e2a0b602774859502d501de927dc0467411a215c80c18860703030464829ba1fe90ffe8434026e813780a1a03c0423980c3027bc865f019c01ac80916853e0c6507fa433b01a7c24b2858e0339216490cc41a8e0fec07f703fc01fe40d2c069d02c50562829c218dd0ff887fd43ffa1974050006560196016f00b7c060c42ff01398277405c642b9008d108cc84da027d846483ff01ffd0b5a8e61021f048d829c218dd0ff887fd43ff01ffd0cba028009cc217cc0bea0818439621cb90d780360038381c480e4c0737038781d180550064642fe016d00c188573476205c4829c20b910c6e87fc43fea1ff80ffe865d014003ba425408737439c21ce50e74873b483ea1af00d7c0360036181b140b70037401bc01bd80dfe070e039201cb00e66073e03a201b9c0708073d03a581bb80e3e0742038281ca80da606464323817f00b6805c6416804bc8264e05d649a7008d10898135c428d014700a84061f0c9f053843fda1ff10ffa87ff428701974050004e44271a1329099e0294029b0543829c21ff10ffa87fe03ffa19740500043f021f00aa0131c8f6c42b9a11300b76057d0730816b5266c05ec4138218cc099482940c9f05384172218dd0ff687fc43fea1ffd0a1c065d0140017a8099e0634429b0192c2a1c14e105c887fb43fe21ff50ffe850e032e80a000b98130e02b503db10aec85df02f1011300c9e84e602a1014fc09c882704232813f4269414e105c887fb43fe21ff50ffe850e0140016ec0c5812fd0233a0b0008bc0573426901788271414e10ff887fd43ff01ffd0cba043f021f039840b5a861c0c690538417221fed0ff887fd43ffa1438050003000954817590bae12db42bf81610060805bb02b9a119d09a4056402f103984138414dd0a7082e443fb81fe00ff487fb43fe21ff50ffe865d0140017091ed882d402d5015280bbe05e203caa1de90c9e828c02a100a5009c883c0421a011cc061812b5432f80ce00d4403540245a1651096a16ce0a6e85c7431b21fed0d5606b6035d0172d0c70862402990196c32940b910ff887fd43ff017300c0805c247b62169c154414dd0a7085c74172218dd0ff487fb43fe21ff50ffe850e032e80a000c1a860e42fc017ec0bfc05fc052da1df90c8c86bc03a2a1d190d9c06ec038101c980d7c0360036680e000e4a072e050da17900c0a060402f3811900a6c077f4233a119909fe0434021f828350888057201e22145c0b8885c642d28170905a807954929214680780847307788496506708672432f819880d56068e1dd50248429ba1fed0488848b423d812d4249c14e10b8e87fa43fe21ff50ffe865d01400150d04e08290025f013ad0d048684432f819900d5606ae02e5a185c0bde054b0bb70492429c21fe40ffa849e03a7a12e0555412490a7082e443fc81ff10ffa87ff432e80a0015a603b003b201da80ed8077303ba01dd40eec077703a7028e0242284b6025b8127d0db886de41b821af006c006c5039b81cb807480818152b0538431ba1fed0ff887fd43ff01ffd0a1c065d014003ad90868117e42f9017cc0be805f5040c2137409bc04da039621cb50e5c872f435e01af806c006c3037d81c080e0e0712038e81c980e6e073c03a501b340dca06f701c001c540e36073f03a681b780de4070f03a301be80718050302c7846f40c8c85fc02da018310b8891d1467da10e40878291a0924853843fda1ff10ffa87fe03ffa14380cba0280024fa14b00a86864f429b2187d0608050a42b50128c2bb412490a70863743fe21ff50ffc07ff432e80a00235282e00196016f8093e854342b5016d4094a0574480882a88201212490a7087fc43fea1ffd0cba05c442e2a16d4093e853508c9a182c0c0c056a08cb010490872332e0804841a020e05758201214e10ff687fc43fea1ffd0a1c065d0140019690c18862b42ff015b00598059b027301614096684fb021384638201212490a6e8538431ba1fe40ff487fb43fe21ff50ffe865d077484100216e0a46420d0106c0878043d020e01d8d0edc851702d2843e50c72104e02e22171505b005b5089621cdd0e708739435e01af806c006dc01ba01c380e28072c03a601cc80e7a06ee038f8127d0a6a1131032d24510101485fb08a1815a82bac1ff86efc14e105c887fb43fe21ff80ffe850e0140017300bc6863302d6a18790598051a0162209c108c4134a0ff88606052da15a80bf615d609248537429c218dd0ff207fa43fda1ff10ffa87fe03ffa14380cba02800306a1839060006030303818180ca605f802fd817f81436876741dc2296d0ecc872d439721cbd0a5e04ff035e01af806c006c3037601ba80e16071b036f00e3009a4055c024fa163c04e084aa05aa90c18249214dd0a7082e4431ba1fe40ff487fb43fe21ff50ffc07ff432e80a0020fa060d430720c000bf005fb02ff017f00ecc8646452da1d150e8c83a4435e01af806c006c5037601c980e360717039700dc00b88858f050da0b600b6a05e50302018140bce05e6024fa2d54077087674138212a80a5e04ff028d00ed108e60b5f41222133008aa0338427a2197c3434100909248537429c20b910c6e87f903fd21ff10ffa87fe03ffa197405000427021c810e80428042b03b1a1db90b4a1070083e818350c1c85f802fd817f80bf8076643232296d0e8a874641d221af00d7c0360036281c980e360717039700dc00b88858f050da0b600b6a05e503028127d0b3e0767425501dc909fe3f1e0a70863743fe21ff50cba0737439d21af00d8607440395019190b6817120924853843fe21ff50cba104e02e2216d420c28737435e01b700dc8049f429a84b38249214e10c6e87fc43fea1ffd0cba02800306a180c0cae0a1b4396a1cb90d7c0360037281b780966127e0a7087fc43fea1ffd0cba0280039321ca90d7806c3039601ce80c1a8603143704024249214e105c8863743fe21ff50ffc07ff432e80a000b70100e4170016f00cac06540761818350e6e8739439d21af006c006c3036e01cb00e6606ee038f81d080e54049f42da8171920220412421c810e80856042a02d6a39840bd80634413820bc0405410090834041c0ae904024249214dd0a7082e4431ba1fe40ff487fb43fe21ff50ffe865d014003eed05b005b402da8170c0c8c874443a320e910d780360036281bb00e180737039700dc00c1a860e450da127d0bce05e602fc017f80ade06040302812a80b7a076642b280ee10ece877243b7213fc0aa605a207e3829190836043c013821d8d0a2a051a028e011f40768877942398189404888597419c2197c352c08010490853743fc81fe90ff687ff4212810e40ec68517023e8b628201214e105c8863743fe21ff50ffc07ff432e80a001f18841c0209210e808540f9a439ba1ce10e7286bc035f00d800e88038403a581bb80c8c82a842fe017880bbe027042a1064f829c21ff10ffa87fe03ffa19740500060d4307217ec0bf802a8452da1af0383c100909248537429c21fe40ff487fb43fe21ff50ffe865d014003b5d083404124213810e40874042a03b1a1db90a2e05a507b4212500b7e0f6c435e01b280e6e022842ff060e831ba1ff10e1c074419bd053843fe21ff50cba0f5c439ba1ce90d7806c3038701ca81eaa171a0a7087fc43fea1ffd0cba02800793860d8249214e10c6e87fb43fe21ff50ffe850e032e80a001e60060d439ba1ce50e7486bc01b001b0c0db80378037b01bfc0e88071f03828127d0c8c84a50227817f009cc0573427e015a90a6c05bb07308543831ba1ff11e4e8737435e01d100c8c85fc076205738124212490a6e8538431ba1fe40ff487fb43fe21ff50ffe850e032e80a000c1c85fb02ff017f00ecc8a5b432321af00e8a8746436501c080d7c0360011420e000e5c025002528286d0bc80604030280ee10ece853602978150d0a3403b4423983bc409268456025a011ec091684ab419c2197c33f4171d0cec8678432f819900d1a06ac042c05cb829c20b910ff887fd43ffa1974050007124389a1af00d7c072c039c0286d0c1a860e42e6017f052dc14e10c6e87fc43fea1ffd0cba028002ba215dd0bf80ec3032321d110e8e86bc036181cdc0710060d42bf856a829c218dd0ff887fd43ffa19740500065602df018350ad48737435e070e8201212490a7087fc43fea1ff80ffe865d0140035610e6e8738439ca1ce90d7806be01b001b0c0dac06dc037201bfc0e14070e038b01c680e580733039f01d100e9806cb037181b9c0dfc0713039901cf40e9606ee038681c7c0e0a072a02c7820601c54049f42da817190b888e7c4226826390846042202722150812a41009092485384172218dd0ff887fd43ffa1974050004124727a0cb00b780656032a016f80ad40e5c07308150d09c884a502950149c131c85e20995053843ff01ffd0a36051c0b5b02e443ffa39550a9a056302eb209a02f640b910ff8857342b3217ec0aac175a0a70863743fda1ff10ffa87ff4287019740500064642fe014b00c9e8e3e02a1a138d099c14da08048538417221ff10ffa87fe03ffa0a000a34051b028e0187d05e005df0271215cd0864056a42b3016ec2d6c1009092485384172218dd0ff887fd43ff01ffd0cba02800255012501c1685bf0170012c80ad4064642fe016d00ae68576420f808a10a5605434327a14680a3805df0c3f0402429c218dd0ff887fd43ffa1974050005c442e2a0b600b6802d00323214d41b060df2428d8150d09c88df506d0841283ffa1310098c14b608048537429c20b910ff207fb43fe21ff50ffc065d03b1a145c1b84840406ec8377814b605d6432d2189c6b541ff10ffe85fb01320153c6b4c14e10ff687fc43fea14380cba05ab02d381538090605664259a37240c56055d42c1865a829c20b910ff887fd432e8180c05e8196a08048248429ba14e10ff207fa43fda1ff50ffe841245a8036850a34051c01da21de51b3284730186015990b4e054a03b92165108fa06a24351a197c0cc4067603390124d096a121e0804853843fe21ffd050008570271a10bc259c10090a7082e443fe21ff50ffc07ff432e80a00199605ad432d20900062804b34405210b4046005fb0271215a80bc415d608048538417221ff10ffa87fe03ffa197405000572015c035a5083c0412411422d40098a04ec02b30296c0bac8543432d2146c0a3803140b5b0538417221ff10ffa87fe03ffa1974050004e24272214680a38061e02f18296c0bac85ea0cb50492429ba14e10c6e87f903fd21fed0ff887fd43ff01ffd0cba028005dda17b40be405f302fa017d41030877943b721cb10e5a872e4397a0a300b4806bc035f00d800d8606c6036501b5006d806e2037601bd00dfa0702038381c480e3a0726036b81b940dd406f701c001c540e360725039f81d340dbc06f2038781d180718058f060e81d8d197c8cf0420981134089c09ac424fa1d99086a047c067d817110b6805720323218310c0c0607018000ee10ece85540297813fc09980455027a21099068886640cd90538431ba1ff10ffa87fe032e816f405c005ad0323216d02e34100909248538431ba1ff10ffa87fe032e8104905500cdb024fa16d40b8c85c442d6a16ec0b78056a0323217f02b9c12490a70863743fe21ff50ffc07ff432e80a000928022842ff018311996064642da0c50829c218dd0ff887fd43ff019740a6a02e0032982d400b8a85ad4120059f8201212490a6e8538431ba1fe40ff487fc43fea1ff80ffe865d014003231084a040404d620aa008e4043604c720b600b6805b503232127d0a6a02e0025502d400b8a85ad4120012cd0b3e845f03110194c0ece860c42fc017f80ecc84ff05a6a197c067006b20245a14f818c412490a7087f903fd21fed0ffc07ff45232104c13588435023e031a0093e8c58428d01370076884770186011cc0848824442a500ce10ce48674432f819880cca069f035181a5c0b2682b042aa858e8201214e10c6e87fc43fea1ff80cba05b504c7217190b88842202d6a09510b78052c0c8d0492429c21ff10ffa87fe032e81250189a05c642e2216f42d6c10090a70863743fda1ff10ffa87fe03ffa14380cba028002da019190a6a02e002a1a17150b5a8bc2029c21fe40ff887fd43ffa19740500060c432d217f80ad8056f02cd80b300a5a84b342c28131808a603b842122137d0aa8046f026580911084c8338432f866a8201212490a70863743fda1ff10ffa87ff4287019740500051b04c182f9517fc0a4641080108808ea0474026fa2639093e84d242da014cc0c8c85434303814b50bfc183208048492429c218dd0ff887fd43ff01ffd0cba0280020200aa0131c85b402da81919093e8479429a80b8008fe05434259a141c085a137e0804849243fda1ff50ffc050e0247a12350b54062b05eaa101008fe02a8024fa16d44c74100909248538431ba1fed0ff887fd43ffa14380cba0280052321211095a04ae02e2216d00c8c865a4305818180c0e056a0269015d50846137e08048492429ba14e10c6e87f903fda1ff10ffa87fe03ffa14380cba02800306a18390bf005fb02ff017f00ecc8a5b435e00db00dcc06ec037e81c080e180712039302ba41634872d439721cbd0d7c0360036181b340dae06e5037501c6c0dbc074601c6019190b1e0603032b819580c0c06530303817110b8a8767416c016d40ade02d0027f8127d09540b7003b1a146c09c884e342a1a1349085e052d4283848d8100209210a6e87f903fd21fed090a0517059d2109416a0056603b722d5416be82380239080e8100209210a6e8b4d432f80ce0090e8244425a810d840741fe40ff6847a023e8167c3b941009085c0218096702004124214dd0cbc06760201a124d088a0524025a812890cf8867d4331019940ce406850245a1058275c14dd0a7087f903fd21fed0ff887ff428700a0008c604d20259a138d09c48483428d01470097c059501da21de5061805220239814190d1a8348432f8199c0d3e06a402c705928201214dd0a7085c7417221fe40ff487fc43ffa0a0014368a1042f20179c0bcc0604042521d1d09c48515028d0146c0a3806c3025f013290768876343bca0e200846030c0291011cc0b4c056a02ba215980a0c82d803b721a350690865f033381aac0d4805cb42a585948201214e105c8863743fe21ff50ffe865d0140015c80b888656032321d1906c0072e050da179c109484e2428d01078265412490a7082e4431ba1ff10ffa87ff432e80a0009700aad0548a16b80b5e03f802e221c990e4e8394439521af00d7c0360036181cb00dce06ee036901ce810300a1b411a218350b9805e701120113014ba138e0ffe8438021d8a468201212490a7082e443fe21ff50ffe865d0140011080886075d023321b390da68916035e01b140e580744039d8286d0c1a860e42e60a24851c02a3414460a7d14ef04024249214e10ff887ff414001cdd0e7686bc036281b700da602344233a0890089620c20a7087fc43ffa0a00122c089c10310402429c21ff10ffa87ff432e80a000c1a860e42fd817f80bf80a5b435e01b380dcc06ec011a2119d0448044b041c01049143682680425213890a34132a0e58074414210492429c21ff10ffa87ff432e80a000e74873b436181b140e5406d302e2a171904688467412c0129824fc100909248538431ba1ff10ffa865d020921aed147086bc02d7016bc0e4c17120a7087fc43fea1ffd0cba0280035da1afd0d8886bc01b001b140e6e074601cc0288c1030060d4307217ec0bf828420a7082e4431ba1ff10ffa87ff432e80a00483c14e105c8863743fe21ff50ffe865d0140018350c1c85f7103302e4431ba27a03fe410090a7082e4431ba1fe00ff887fd43ffa19740500058d021f010e00876079701e601e690f36079c03ce81d480ef40412435da1afd0d8886bc01b001b140e6e074601cc020600c1a860e42fd817f00bac86030c8d07f903ffa1d95087c1e5a0a6e853843fda1ff10ffa87ff432e80a00099609d0435e01cdc0c1a8300027c01eed0a5e04ff09e9049243fda14380db80374024fa1170269412490a70863743fe21ff50cba06ce436921af00d8606dc03a201ca8093e8646417005c4829ba18d90ff487fb43fe21ffd0bda05f402fa80fc10fa6828c02d209968100214dd0c6c87f903fd21fed0ec8076a03b601dd40eee077943b72100d051805a4032f2198d0cbe0664035901ae013240638432d8188c18c414dd0ff48616032e0632829c218dd0ff887fd432e815dd0ae885c442fe015a90b7c191a08048492429c218dd0ff687fc43fea1ffd0a1c065d0140024e012a6041244b221250094604a502530113c091e848d42a1a171109cc05aa021780cb00b848536418204fc8249214e10ff887fe03ffa0a000450849f42ff011fc091a847942618149809be84ef426704e78201212490a70863743fda1ff10ffa87ff42870197405000404020f01074089c044d026fa123509cc049f4269212b4095c04fd42e22181c0b68191a080484924499a1074089a233a08048492429c21ff10ffc07ff414001049085a042c026fa123509460228426184798201212490a7087fc43fea1ffd050004b802c682458046884420455a146c482c14e105c8863743fe21ff50ffe865d014001b390da686bc036281cb00e76081842fb017dc30641009092485384172218dd0ff007fc43fea1ffd0cba0280011a2119d11d2081842fb017dc0c86064401e401fa90c188224022581cdd0d7806bb036e08308201212490e58872d439720e610d7806be01b001b1406d806e6037601c08070006de0362021680804849243fc023180fce03e4046621074088e048d4256049f8201212490824883842160128c246c100909248538431ba1fed0ff887fd43ffa14380cba028001120112c089804124216811680858022c026fa12350994850702a1a147c1070863d0a6d0538417221fe00ff887ff414001e5c0f34879b03ce01de80bac872c435e01b380468846741120112c41c412490a7082e4431ba1fe00ff887fd43ff01ffd0cba0280037621bb50ddc86bc035f00d800e580744039180da0072805d6411a217ec0bf407e701f2019190cac05c4425305b78201214e10ff887ff414001cdd0e72873b435e00d800d8a06bb036d01bb80da602344233a088008048492429c21ff10ffe8280028d8138d09c8842d020f0104908d6046c091b0260107d0402429c21ff10ffe8280039ba1ce50d780360035d81bb80824842d09c705384172218dd0ff887ff41400179c0c0604e3432321bb10d781d120a6e87fa43fda14580a44061b0a0d0402424921cb907308360036281b780d88049f41160412829c20b910ff887fd43ffa1974050006ce41b421b4d0d780360036281cb00ddc073b040c018350c1c84e342f3817ec2eb40b910ff887ff42f9017cc2eb40801049087f803e381f5009268403433c21990331c0b910ff2076503b681de02eb4080104908330033b8100d0fb0124e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 2048 code 11279 13326 == 0 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (0) := by
  have hr := Replay.Compact.run_sound f s0 2048 code 11279 13326 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (neg 38)) (extraU3 : Valid f (neg 8)) (extraU4 : Valid f (pos 42)) (extraU5 : Valid f (pos 27)) (extraU6 : Valid f (pos 120)) (extraU7 : Valid f (pos 112)) (extraU8 : Valid f (neg 106)) (extraU9 : Valid f (pos 84)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), ⟨(m.pinC 0 1 (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [1, 2] (by decide)), (m.upC 0 1 [1, 8] (by decide))⟩, ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), ⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩, ⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩, ⟨⟨(m.upC 1 0 [0, 3, 5] (by decide)), (m.upC 1 0 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 3, 33] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), ⟨(m.upC 1 1 [0, 3, 5] (by decide)), (m.upC 1 1 [0, 3, 17] (by decide))⟩⟩, ⟨⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 5, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), ⟨(m.upC 1 1 [0, 9, 33] (by decide)), (m.upC 1 1 [0, 17, 33] (by decide))⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩, ⟨⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), (m.upC 2 1 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 34] (by decide)), ⟨(m.upC 2 1 [0, 18, 34] (by decide)), (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))⟩⟩, ⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 4 1 [5, 6, 0] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩⟩, ⟨⟨(m.sepC 5 (by decide)), (m.upC 5 0 [1, 13, 21] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)), (m.upC 5 1 [7, 1, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 1 [7, 1, 37] (by decide)), ⟨(m.upC 5 1 [7, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 37] (by decide))⟩⟩, ⟨⟨(m.upC 5 1 [7, 21, 37] (by decide)), (m.upC 5 1 [1, 13, 37] (by decide))⟩, ⟨(m.upC 5 1 [1, 21, 37] (by decide)), (m.upC 5 1 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.upC 6 1 [2, 14, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 6 1 [2, 14, 38] (by decide)), ⟨(m.upC 6 1 [14, 22, 38] (by decide)), (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))⟩⟩, ⟨⟨(m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), ⟨(m.sepC 8 (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 1] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 26] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.upC 10 1 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))⟩⟩, ⟨⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 12 0 (by decide)), ⟨(m.pinC 12 1 (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 8] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [8, 4] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 13 (by decide)), ⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 5] (by decide))⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 29] (by decide)), (m.upC 13 1 [12, 5, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 5, 45] (by decide)), (m.upC 13 1 [12, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), ⟨(m.sepC 14 (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 6] (by decide)), (m.upC 14 1 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), (m.upC 14 1 [12, 6, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 6, 46] (by decide)), ⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩⟩, ⟨⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩, ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.upC 17 1 [19, 21, 25] (by decide))⟩⟩, ⟨⟨(m.upC 17 1 [19, 21, 1] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩, ⟨⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.upC 18 0 [22, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 2, 50] (by decide)), ⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 27] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.upC 19 1 [18, 17, 51] (by decide)), (m.upC 19 1 [18, 27, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 27, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.upC 19 1 [17, 27, 3] (by decide))⟩⟩, ⟨⟨(m.upC 19 1 [17, 27, 51] (by decide)), (m.upC 19 1 [17, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩⟩, ⟨⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 18, 54] (by decide)), (m.upC 22 1 [18, 30, 54] (by decide))⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [18, 6, 54] (by decide)), (m.upC 22 1 [30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))⟩⟩, ⟨⟨(m.sepC 25 (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 1 [29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩⟩, ⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩, ⟨(m.upC 27 0 [26, 25, 31] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.sepC 28 (by decide))⟩, ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 26, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 26, 14] (by decide)), ⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), (m.pinC 31 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pinC 31 1 (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 27] (by decide)), ⟨(m.upC 31 1 [29, 27] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩, ⟨⟨(m.sepC 32 (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 41, 49] (by decide))⟩⟩, ⟨⟨(m.upC 33 0 [35, 41, 1] (by decide)), (m.upC 33 1 [35, 37, 49] (by decide))⟩, ⟨(m.upC 33 1 [35, 37, 1] (by decide)), (m.upC 33 1 [37, 49, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)), ⟨(m.sepC 34 (by decide)), (m.upC 34 0 [35, 38, 42] (by decide))⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 2] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [35, 50, 2] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 42, 50] (by decide)), (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.upC 35 1 [34, 33, 43] (by decide))⟩⟩, ⟨⟨(m.upC 35 1 [33, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)), (m.upC 37 1 [36, 33, 45] (by decide))⟩⟩, ⟨⟨(m.upC 37 1 [36, 45, 53] (by decide)), (m.upC 37 1 [36, 45, 5] (by decide))⟩, ⟨(m.upC 37 1 [36, 53, 5] (by decide)), (m.upC 37 1 [33, 45, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 1 [33, 45, 5] (by decide)), ⟨(m.upC 37 1 [45, 53, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))⟩⟩, ⟨⟨(m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 38 (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩, ⟨⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [36, 34, 46] (by decide))⟩, ⟨(m.upC 38 1 [36, 34, 54] (by decide)), (m.upC 38 1 [36, 46, 54] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 38 1 [36, 46, 6] (by decide)), ⟨(m.upC 38 1 [36, 54, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩, ⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 39 0 [38, 37, 47, 55, 7] (by decide)), (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [37, 47, 55] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩⟩, ⟨⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩, ⟨(m.upC 42 0 [40, 46, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [43, 34, 58] (by decide)), ⟨(m.upC 42 1 [43, 34, 10] (by decide)), (m.upC 42 1 [43, 58, 10] (by decide))⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩, ⟨⟨(m.upC 43 0 [41, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩⟩, ⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))⟩⟩, ⟨⟨(m.upC 45 1 [47, 37, 61] (by decide)), (m.upC 45 1 [47, 37, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 62] (by decide)), (m.upC 46 1 [47, 42, 14] (by decide))⟩, ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩, ⟨⟨(m.pinC 48 1 (by decide)), ⟨(m.upC 48 0 [49, 50] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩, ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩, ⟨⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.upC 49 1 [48, 33, 17] (by decide)), (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))⟩⟩, ⟨⟨(m.sepC 50 (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩, ⟨⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩⟩, ⟨⟨(m.upC 51 1 [55, 59, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩, ⟨⟨⟨(m.sepC 53 (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 37] (by decide))⟩⟩, ⟨⟨(m.upC 53 1 [55, 61, 37] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 37, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.sepC 54 (by decide)), ⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 24] (by decide)), (m.sepC 57 (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 41] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), ⟨(m.upC 57 0 [61, 41, 25] (by decide)), (m.upC 57 0 [49, 41, 25] (by decide))⟩⟩, ⟨⟨(m.upC 57 1 [59, 61, 49] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)), (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 26] (by decide)), (m.upC 58 0 [59, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), (m.upC 58 1 [59, 62, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 50, 42] (by decide)), ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))⟩⟩, ⟨⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 57, 43] (by decide))⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩, ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [62, 56] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [62, 52] (by decide)), (m.upC 60 1 [62, 44] (by decide))⟩, ⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 52] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.upC 60 1 [52, 44] (by decide))⟩⟩, ⟨⟨(m.upC 60 1 [52, 28] (by decide)), (m.upC 60 1 [44, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 57, 29] (by decide))⟩⟩, ⟨⟨(m.upC 61 1 [60, 53, 45] (by decide)), (m.upC 61 1 [60, 53, 29] (by decide))⟩, ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 62 (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩⟩, ⟨⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.conC 3 (by decide))⟩, ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 2 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 2 0 2 (by decide)), (m.bitC 3 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), (m.bitC 6 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 13 0 1 (by decide)), (m.bitC 13 0 3 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 20 0 0 (by decide)), ⟨(m.bitC 21 0 0 (by decide)), (m.bitC 21 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 21 0 2 (by decide)), (m.bitC 21 0 3 (by decide))⟩, ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 2 (by decide)), ⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 24 0 2 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 4 (by decide)), ⟨(m.bitC 26 0 0 (by decide)), (m.bitC 26 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 26 0 2 (by decide)), (m.bitC 26 0 4 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 3 (by decide)), (m.bitC 38 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 0 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 40 0 2 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 41 0 4 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 42 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 0 (by decide)), ⟨(m.bitC 46 0 1 (by decide)), (m.bitC 48 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 4 (by decide))⟩, ⟨(m.bitC 49 0 2 (by decide)), (m.bitC 51 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩, ⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 1 1 0 (by decide)), (m.bitC 1 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 2 1 0 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩, ⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 10 1 0 (by decide)), (m.bitC 10 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 14 1 0 (by decide)), (m.bitC 14 1 1 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), (m.bitC 22 1 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 31 1 2 (by decide)), (m.bitC 31 1 3 (by decide))⟩, ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 2 (by decide))⟩, ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 36 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 36 1 3 (by decide)), ⟨(m.bitC 37 1 0 (by decide)), (m.bitC 37 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩, ⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 42 1 3 (by decide)), (m.bitC 43 1 0 (by decide))⟩, ⟨(m.bitC 43 1 1 (by decide)), (m.bitC 43 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 2 (by decide)), ⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩, ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 50 1 0 (by decide))⟩⟩, ⟨⟨(m.bitC 53 1 0 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩, ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩, ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 2 (by decide)), (m.bitC 59 1 3 (by decide))⟩⟩, ⟨⟨(m.bitC 60 1 0 (by decide)), (m.bitC 60 1 1 (by decide))⟩, ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), (m.pairC 4 1 7 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 8 1 (by decide)), ⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 28 1 (by decide))⟩, ⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 32 1 (by decide)), ⟨(m.pairC 4 0 37 0 (by decide)), (m.pairC 4 1 37 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 1 44 1 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), ⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩, ⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩, ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 37 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 42 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩, ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 56 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 7 0 59 0 (by decide))⟩, ⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 37 0 (by decide)), (m.pairC 8 1 37 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 1 42 0 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), ⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 8 1 59 0 (by decide))⟩, ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 37 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩, ⟨⟨(m.pairC 11 0 52 1 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 1 22 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 37 0 (by decide)), ⟨(m.pairC 16 1 37 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 42 0 (by decide)), (m.pairC 16 1 44 0 (by decide))⟩, ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 16 1 59 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 37 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩, ⟨(m.pairC 22 0 28 1 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 22 0 37 0 (by decide)), (m.pairC 22 0 56 1 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 25 0 37 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 37 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 37 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), ⟨(m.pairC 28 1 59 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 0 37 0 (by decide)), (m.pairC 32 1 37 0 (by decide))⟩, ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 1 42 0 (by decide))⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩, ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩, ⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 59 0 (by decide)), ⟨(m.pairC 35 0 37 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 37 0 38 0 (by decide)), (m.pairC 37 0 42 0 (by decide))⟩, ⟨(m.pairC 37 0 44 0 (by decide)), (m.pairC 37 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 37 0 52 0 (by decide)), ⟨(m.pairC 37 0 52 1 (by decide)), (m.pairC 37 0 56 0 (by decide))⟩⟩, ⟨⟨(m.pairC 37 0 56 1 (by decide)), (m.pairC 37 0 59 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 42 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 56 1 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 56 1 59 0 (by decide))⟩, ⟨extraU0, extraU1⟩⟩⟩, ⟨⟨⟨extraU2, extraU3⟩, ⟨extraU4, extraU5⟩⟩, ⟨⟨extraU6, extraU7⟩, ⟨extraU8, extraU9⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (0)) : False := by
  obtain ⟨k, tk, _⟩ := h; simp at tk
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1.H2 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 u4 u5 u6 u7 u8 u9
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
  have extraU2 : Valid (assign p) (neg 38) := by
    apply CertH5.negOk
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (assign p) (neg 8) := by
    apply CertH5.negOk
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u3.mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU4 : Valid (assign p) (pos 42) := by
    apply CertH5.posOk
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u4.mpr trivial
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU5 : Valid (assign p) (pos 27) := by
    apply CertH5.posOk
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u5.mpr trivial
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU6 : Valid (assign p) (pos 120) := by
    apply CertH5.posOk
    rw [show (120 : Nat) = CertH5.slot 55 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u6.mpr trivial
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU7 : Valid (assign p) (pos 112) := by
    apply CertH5.posOk
    rw [show (112 : Nat) = CertH5.slot 47 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u7.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have extraU8 : Valid (assign p) (neg 106) := by
    apply CertH5.negOk
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u8.mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU9 : Valid (assign p) (pos 84) := by
    apply CertH5.posOk
    rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u9.mpr trivial
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (assign p) (C5Leaf.link m extraU0 extraU1 extraU2 extraU3 extraU4 extraU5 extraU6 extraU7 extraU8 extraU9)
  exact C5Leaf.block (assign p) result
