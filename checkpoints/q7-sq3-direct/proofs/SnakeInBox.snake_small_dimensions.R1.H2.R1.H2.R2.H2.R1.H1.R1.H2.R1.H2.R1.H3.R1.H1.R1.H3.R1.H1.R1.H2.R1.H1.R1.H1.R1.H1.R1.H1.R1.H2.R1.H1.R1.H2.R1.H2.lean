import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348867587)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 12645390409731) (leaf 21441483431939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 1122313)) (.fork (leaf 22541666164743) (.fork (leaf 40133852209159) (leaf 40134925950983)))) (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 40134926082057) (leaf 84122371432583)))))) (.fork (.fork (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 92919001325703) (.fork (leaf 110511187370119) (leaf 110512261111943)))) (.fork (.fork (leaf 84122371432581) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 92919001325701) (leaf 110511187370117))))) (.fork (.fork (.fork (leaf 110512261111941) (leaf 92919001391241)) (.fork (leaf 110511187435657) (.fork (leaf 110512261177481) (leaf 118482109776547054372307076)))) (.fork (.fork (leaf 118482109776551452418818180) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757)))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 95117487743109) (.fork (leaf 119691183188135269071143044) (leaf 1171471))))) (.fork (.fork (.fork (leaf 43432789794823) (leaf 43433863536647)) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044590043146) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 113811198713999) (leaf 120295719893927177397289094)))))) (.fork (.fork (.fork (.fork (leaf 79724190736521) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114908697043081) (leaf 114909770817673)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))))) (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))))) (.fork (.fork (.fork (.fork (leaf 100615582834823) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113)))) (.fork (.fork (leaf 48930482233365) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))))) (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 15944730714125) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 1318945) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677861009) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))) (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))))) (.fork (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528088969221) (leaf 29140078338053)) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)))))) (.fork (.fork (.fork (.fork (leaf 100617059377319) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 57727112241189))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59926403964965) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 130304812884139)))) (.fork (.fork (leaf 130304812884133) (leaf 130303739076749)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))))) (.fork (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131403384971407) (leaf 105015105872015))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (leaf 106114751783057)) (.fork (leaf 132504104607919) (.fork (leaf 106114751766673) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 132504104607913)) (.fork (leaf 132504104607889) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 29140480991253) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 1499191) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258023) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 35737953542185))) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825)))) (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))))) (.fork (.fork (.fork (.fork (leaf 68723839311917) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 139101174472885) (leaf 139101174472877)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 106115691372719) (leaf 140200686117047)))) (.fork (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))) (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))))) (.fork (.fork (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))))) (.fork (.fork (.fork (leaf 124807926014083) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))) (.fork (.fork (leaf 42336097181701) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 117111478853765)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992909299906) (leaf 136616439954784637960077444)) (.fork (leaf 136617030250594996665729156) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 47834057990151) (.fork (leaf 56630687883271) (leaf 98531217785703672605851654)))) (.fork (.fork (leaf 137221566992414602499211398) (leaf 137221566992417901034094726)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259986953)))))) (.fork (.fork (.fork (.fork (leaf 57729259970569) (leaf 57729796874249)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (leaf 59928551710789)) (.fork (leaf 42336231399437) (.fork (leaf 51132458688525) (leaf 51132727140421))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 44535388872717)) (.fork (leaf 51132727140365) (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 1695823) (leaf 44535523139599)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609439662223) (leaf 131405532684431)))))) (.fork (.fork (.fork (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)) (.fork (leaf 1712209) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544)))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))) (.fork (.fork (leaf 64327672045651) (.fork (leaf 51132995624981) (leaf 64327135158341))) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 64327672045589))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 134705007206597) (leaf 121510330671253)))) (.fork (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))))) (.fork (.fork (.fork (leaf 65426781003847) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 48934106603545)))))) (.fork (.fork (.fork (.fork (leaf 48934106505241) (leaf 48933972287513)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 142661511833270045606740120))))) (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 1810525) (leaf 68725718556749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 139103322218709) (leaf 143871470688569400049107100)))) (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 52232641437727) (.fork (leaf 69825364418591) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212121)) (.fork (leaf 123710025212113) (.fork (leaf 123709622460577) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 7718363235) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 59930162520101) (leaf 64328209031237)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 57731273269289)))) (.fork (.fork (leaf 57731139051561) (leaf 108807751488355205487820872)) (.fork (leaf 108807751488355205487820840) (.fork (leaf 108807751488355205487591464) (leaf 108807751488355205353373736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 136905372803301) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 136905372803273) (leaf 136905372803241)) (.fork (leaf 132506789159081) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))) (.fork (.fork (.fork (.fork (leaf 1941613) (leaf 68726792429645)) (.fork (leaf 59930162339885) (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)))) (.fork (.fork (leaf 139104396091621) (leaf 132507057823917)) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))) (.fork (.fork (.fork (leaf 69826438291503) (leaf 61029808201775)) (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759))) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 149311710744885116767158446))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132507192107241) (leaf 132507057660081)) (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720)))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440055) (leaf 151729562420147570182111414)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136904835801273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675))))) (.fork (.fork (.fork (leaf 8523833435) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599003)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 69827243663455) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))))) (.fork (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303956250817) (.fork (leaf 141303956119745) (leaf 141303419248833)))))) (.fork (.fork (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))) (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))))) (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137)))))) (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4243773))) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4424073)))) (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4407695) (.fork (leaf 4456847) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4456871)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4456873)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4424125)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895)))))) (.fork (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4407755) (leaf 4407759)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4522457) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))))) (.fork (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440573) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))))) (.fork (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515)))) (.fork (.fork (leaf 1531915) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13825064971) (.fork (leaf 13825564750) (leaf 14227767307)))) (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9866182672) (leaf 83572547584016)) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296)))) (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760))))) (.fork (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 113259361976336)))) (.fork (.fork (leaf 116557896908816) (leaf 9664421904)) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))) (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 1531923) (leaf 1204283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856)))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 98966247473176))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 14227767331) (leaf 14228414548)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980)))))) (.fork (.fork (.fork (.fork (leaf 12550766636) (leaf 13087637548)) (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 131952938975276) (leaf 16308863020))))) (.fork (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 12080472116) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))) (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))))) (.fork (.fork (.fork (leaf 13423370312) (leaf 13825065027)) (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692)))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035)))))) (.fork (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 113263120072776))))) (.fork (.fork (.fork (leaf 116561655005256) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (leaf 131954818023496)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 116562057658446))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670)))) (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 123159530176596) (leaf 14227955796)) (.fork (leaf 131955623329876) (.fork (leaf 14228021332) (leaf 16309190740)))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe45394298814c82260a4676210a12d86c2a1a1443ff114e50a62053208982919d884284b61b0a909c0cf2513348130c09e20b89144913ee0a5f0298110850b1c452d2273400087ff1132c096c0a07229001fe00e2c0e96077781ef81f3e07ec1e59876083ff069408a36c27021f88ec687ff9132c1c7e0722072781ca40e6407011e598721828f21ff81ffc0fff22201132c899a44cf2272838fc0e440e4f039401ca40e5a072e072f21cc50e64070122248697188948aee02c70395989ce84b6059701c8579668a4e051f8291809fc09fa02f482c980e4c8e4e43962f2f90852ea2a899a3ad4889f44cd2267913788000c44921381114222541ff81ffc4440226591334899e04b62264a29980920091e0453910f91fde858e89290ffe213b0e9787ff111383bc43ff887941fe61ffc44401e15110850b1c44a44214821d8087213c846a3a1a900da0130c225c309c00fda4a4a0a3c87fe07ff03fe81c6c0e9f077b83e181f4e07f107f7a3b190fbabcb34d2e22c98149c0a3f05230f2f83f5511ec0a3c87fe2220110850b1c449407fd038d81d3e0ef707c303e1c1f4e07f103f94482828f23ff88880427003fc01c581d2c0eef03df03df81f3e07ec03f681d817966848644fd047d43d8c3b19796699e3027f027e80f52ba8a1ecd07fe07ff111d81fde8b2e88950ffe2220109c01efc07ed0ca50f0a884d8859409490100588800486435d235d923ea06a403530359c0d6c06c0035a813050980c455222d21024085047820802c4400413211c4083811ea0802c4400260a1301128c44ca700c0b2e701b07fe07ff81df184e0391a193d10861ffe444005330297c0a620490204c21cc016ad10fa1ffc43f00fa107fe07ff910bd87941a5c42480dcf10ad00e46039401cb80e62bad44243217a621141ff81ffc0fff07f7a1fe40ef00f7e03f683979800085760243265288192dc060ffc0ffe220983fb81fde87f9074b81de01efc07d003f68919c8000850484d907fe2137109d8879443f021f6227dc14bc4098604f06940880ac27003f9440187ff90a180e42850475a907fe2138064d11ff40e36074f83bdc0ef80f8607c383e9c0ff443f107632281c86963c5e0a08e01a0ffc0fff03ea309c039541ff81ffe43e5072301ca00e5c0730878707fe213803fe81c6c0e9f077b81df01f0c0f8707d381fc40fe40ff621e5a54841d8cb806425b01380279088760354a1f750d5406ee1c03c39ea1c943c683ff03ffc1ff6c2701ccd07fe07ff90f0884d81cc60ffc427007fd038d81d3e0ef707c303e9c0fe20ec65c03212d809c040984c9a2678c0802851e43ff10e7d0d4806c0037d0130109828c474623266c90ddc86aa0354840d8104c8946210307a986eb108150a3c8b5f43ff013f813f407a947b32ed10188e8c46430aa58583ff10a1984e00ffa07fd838d81d3e0ef703be03e181f4e07d403f881fe80ffc43752037a44c1090c86ba46bbb0d440d480d4f03eea1ad81a9c047c61b288f783ff064d120c286a4035b01b0008f888f761b1012191aee8d4f06a710d942260427b1e2f0401428f21ffa1ac410050a3c87fe0243235dd1a9e0d4e03760e01c34a8c34b427e027ec1ecc87a942380231c41341ae91aee86a406a781bb063c0c7de86228bb611f9232781a4c8696428281944195e0cf60340832b82ee212920842818950ffc4322204c269710aea37e403f5212190d748d76435ea1a900d4c06aa035b037380df406e506ff811f1188c8c47618121610191c2d5e0ffc09be0797241880ffc06b6037d011f1188e88b6060b89ea00f52a89903f5306096fc869720ffc430703d4a14082a42040148ae8b08d11ee88c7215904e5064f0141485e2952185ff0625431b216a2138c12190d7486a4035b023dd08028486435d235dd0d480d4f035b0353884e411f20ffc07ea453b10abc81309a5c615f03d99163c054408d2a1a050d048d07432883298195e0650032d019e01a4c0cf7033905dc4138e198d079f228d808a404004200a4a4822ba08f7423e211a008e008b604132209c08108486435d21a900da00a67444781430108e89ce449bac0684ef0114808028486435d235d90d4806a606b381ad80d6a047c447ba233d081211c60a3c87fe026d026f809ba0f2e479f212600a1a2f6102002457485240b1e21438469438361c300e462102108520650432aa11f10ca20656045b033d80cf451f6080084a8025ca337919be86510653019400cb23616020422c788e1c1ff81ffe0e46039401ca80e5c07300398a3998193e050584d904014260213050850041c104d07fe07ff81d4184e01c8208c84b92168c2d5e09c405798131245a1068c098a0f6308108428a3f307ff908b50a5a1130427101378137e04e1071f81c880e5207010392a1c9176460721612623098168c0c4746fb237dd0d4c0d4f038001ba0652c86010b5d062548c1818d9848c8aee20be9ab08243218950d748d7743520353c847c8c8e2c23051e47ff81ad81b9c06fa05abaa264188c8c4742c201c99185e0c3704fd812601c9c851683410fff204c215e434a005740577038fc0e440e4f039481cc80e020e565b741075084348fff210c8c41c3934eb520f6c14791ffe04b620ec10818390c18951ffc0fff07170397948ce28bb42bb100016dd013c80ced9074c83aa189609fc0590796705e90877a17a01bac86ec43520353c1b9c0dfe20fc8919e0004189583e4406f42d729168168c16380c6d41711d6a018080af205742096b80da09e105f183a4409860b8907910bd241d98001062547ff03ffc83b20e5e6000215d8087219db20ea0645031b415d20774189534ec19db206e06368312a18b9b8143ffc09b41130522d0919d09c404de04df838fc0e440e4f039481cb41cbe0732038081cb10e4a87244aff1069d0ae81ab060be906a92bf48b5f4312a31d80c240c7702d7237390dd286a40354037580dea05be42fe0c068312a18d97b0037ee1ffe0e5760c1a15c815dc0e56453b4198823e223d96ea8842902340209c816091134df7051e42a202c7847be11a54340a1a091a0eaf61432883298195e0a3f05230194019cc0cee0693019d80ce417716cb110620312a37380df433d04cde85ae8b19862587ff905dd09c404e11d918721a04c305c482de85e920002eb51c06c3ff841a238ba0a3c8fff20aba69400af20aee02ba038fc0e440e4f039481cc80e020e56439621c8576468591025b0f25d09fc0726605e9036e075414791ffc0fff03fc01c581d2c0eef03df03e7c0fd80e5e60002f09d0fd08760425b01644792e84fe04fd03d3d0f62bb4406232311d186e061c65930ffe07ff8295814ae40986098838b81cbcc0004ca5015da061483440ae804864b8c40f0a0879047020c286a406e701be816ae8b46083002d7d0c4a90ef0623a31190c2805be461b365b82d504188080286b606df011f16ea88486420c835dd0b0c8d4f036e8af68312a119081ee85aa0830a1a900da80dbe037d10401184c1060087783119191c6b220ab80c474877a17900dda85420354016150dbc2bda81ea10a516af05840830a1a900df415fe188f0d774b1db7018597014142bfc40dc6d5506254533a59690da086d246d321a901a9e06a806eb01bc41bf60df7037ab69aa06484868533a1b410da286d246d321a900d4c0d4f0354037580de20dfb0378037dc0dea40ad0623a6a50b0742d7d0d748d7743520353c2e7206ec2c4d0486435d2dc050d481718359d0512024321ae91aeeb70143520353c2e720ddf06f301be80dd8194d2c1d051e44db812a025c42d7d0c4a8a674b2d21b491b4c8d4f0354037dc0dea0c475b12818d9186c119b2c1d07fe07ff03ffc1fec8fee42bc873085afa18950ffc0ffe07ff901bd16ec0b7702de018d00c6a0718038d01d341d3c077903e001f441fbc0ff645b703fb90e608c9f0248042411bcc86a406a38375880ec0f165b0a8f4ac3b1485044f3a076243ee2eaf513ee194870870ffe202b2299814be35dd203001fe41d2e077807bf01f400fda4000545da4180c9541ff81ffe04900390039180e50072a039701cc51ccc6cfa7dca3fb120002feec7fe4bffd064f900fc8094876d07b78e08478343ffc808a40424743900f039543ffc1cde403c1c8d38211c0821ce601e43bb81f3c38210f11040145afb001980328412024a01254092c081602068f8947f7a8596021d0fff10a5804864dea21ae91aec86bd435201a980d5406c606e7037981abc06c806ff8267d671aa94959e58dd5444fc100516bec007429a029bc0a700539070f01d080edc07b603e701f480fac0817020701e116ef2ff0e7042f4b67ffe380d5b0a81e107c4a38247f7b3abe7f9707665b0a87559ffa84018200a11c87f96bfbb1ff92327c7fe2881e040f8e084384c1ff9fe4c100516be87fe1ff1214d014de0538029c838780e84076e03db01f380fa43fc80fa9040145afae0fd7c4a3fbd42cb042d1090c8494024a81258102c040d035d26f517bcc86a408ae8dd541ace06c603650fee0afec3ff80ef0f9f20ef8f9ba0fac0817020701e11221c07c8424321ae90d480dce059737f383b80e0843c2c2d7d16f40b7b7045040145afa1250092c092e03b821659ed14100516be87fe07ff03ffc096c3f24429a038780e200742074381db80f6c0f6f03e703e780fa087d203ea21f581f5c081702dc01ca9193e3f271fc8210e40bd239d802432421c303414791d6ebc97429302938147e0a46027f027e80f4887ad42f48fd38321e055c0260213050960092f025001e690f22bf4f42ca81f217eb686a806d301bf07ed6060646f3a1bd90d4c06aa035683598de4417c07ec48de7435301bc0329a1a940533a27b8310cfd29280486504328819d4132c8442222906b2037a811510c0c86055fa521108111e05f005f7810b410ac8e7220c49b860852087603e42418c0c0c86055fa0012190d7486bd435201aa81b9c0dff671b0b2607cbaf2f80f948bfb0830a1a901ace06ca03680377c0df408ce1f98a1448ca6c189514ce8486435ea1aa81bfe0636463b0188509ec13b613ee0a071e598eb791f981ff81ffe3ef61f7e2fc281c7e07200391039181c9e0728039481cb40e5c0e5f0398a39980e02279d072b26cf91ffe09f705038e8a4390c2d7d0c4a87fe1f7ea2dec0c140c16075382dbc18bc0ffb4282017a5c5ccfa3dc1fc3ff80ff2077807bf01fb43294a2ee1ffc0fff02980404d748e0dfb46ff21a901a9e0d5f0360035380dd80c9e074b81de07472397a080287fe07ff816387d00be8e5f6c210481c1e077c43bf03919193efa3e0ffc3ed407fd81f51c1fc100516be8fff064f8fac114de0538038803a1c1ede0f9e07d70205c0e54bec41e1c07c89f610164075bc281c08720486435d21af50d4806aa06af81b401b9c0de60de5a37fc08a885ad5eeb818110ae0442e47e60fff1f5401c800e50072e073309e7563d42d7d0c4abe8f43050305818cc0c67038e81d481d4e0efa03e281f541fce0ff705b7831787d2807645f4931808503810e485a411c8745289f7703f3e257c550ffe07ff81fe41c5c0e9703bc03df80fa007ed072f285040ec0bc2a02c83c2787ff0f9507cf63abe1b9b878987ff8f9b9193e3e72438803a1c1ede0f9e1f35872a87ff8e0841c8e87097caf07fe07fd81f51c05c100516bebe57429a029bc0a700539070f01d080edc07b603e701f480fac0fae040b810380f08b6151bfb8eb79c1081e347c4af8be08028b5f43ff03ff81ffe0412024a01254092c0e0f073781db41ddc077843be21df8102c040d072321d99193e3e251b0a81dc10eaa843a0282812190d7486a4035b037383796847c42d6af79915bc4a4670420788078301e150e72e0924f3a3c311e1a01d140ee0f0ae0a9c3e1d4283039fc0ed80f7a107d0e0843c14f8591d0c0ede07b701f3441f438211e0f3e0f422a81cd81cfc0748107d0e08439c4100516be86255e9e2124409280495024b024b80e0c0e6f03b681dd81ddc077a077d82058081a05b902dd0f73d0b1c3dd21ef30f74c090c86ba46bb21af50d4806a6035501b401b9c34284379037fc0b5c85ad43240ddc89abc12190d748d76435ea1a900d4c06aa0363037381bcc0d5e0364037fc671ab3cb113f062542fb0133820fa18da0b20e096090cb755058f0ee79ea181d996c2a07555eaca10a40a0a0b2e1edb242940b5abdbf024321ae90d48057068510486435d21af56eaa06a403550a5241bcc0dff7b31051e43b922b987b2a84fc04fd81da90ed290a502ae016b90b5abd9e435201b500a84105e46a781b7415ecde2a0a24099f44eba11959e64365c0dc805a84312a1928191c13e20c4a86045ebf907e9ebc016b520c606255ebca2ed8370eaed30d73a1a051a0e86510657834980ce4198d03b42f5f40c0886481ebfb65b835233d08513856a04cfc1800230633c54d6506c888c1b38d8312a37391b9e86e84374a1a900d4c0d4f03540363c1bf60d8e06fb81bd46ef006254dc3abb4c35ce86814683a1944195e0d260339066340ed0b3c559e5817f84682181a20c60b2e024321ae91aec86bd435201a980d5406c606e706f2d1abc06c806ff816b5671ab3cb044fa15c06eaa29490c093d3f4503810e4321e12fa0eaaba2944fbb99b9e9b238180e180714107d0e0843844f4a07042078a03b283c3c0f100f06039c8f4a908e41a29428110856e97380d554c3a29825b0f48d1cdc0ed703baa0fa9e89216387a3684851e8e8164039a44d5509ca4b8a0b203d144503810e425c623dd0c9b918983ad03afd07d4e6147a14874007bd84b8c0eb4ba6c44fbbcb49e8421d2507d483e9080288af022c0116408b4074e02050103079e407344503810e42250047a435b21ae10d4806a806eb0361821f09c2a0a3c84721d2ca27dc149c0a3f0523013f813f4073c439f217a432fa19a71e67af34079c023bd4d490de646f3a1bd10d4806a606a7837581bf60d9606e381c001bee374e461384cd4144c9626164cac9a1d1cb8e342148f2f81d1e8b261c02218586b4e12bb544ca13b509dc933502890251c30a46b22080088fa453b0b4690d028682468321944194c0656706d39ee41f50b5f43ff03ff81ffe3ca545bb81c681fec8fee43982327c0af2279d1d6207dc8200a1ff81ffc0fff11f98f25d08220e9743a821c81193e057913ce8ee943a2c18950ffc0ffe07ff8f1ad0a9c3ba503fb03fbd0ef00f7e03e801fb41cbc994a1e36a15c80aec07e25e100141078543be403d8aeec076880c464623a1870186e0c171964818d91e9e8c2603f4229d8117e389151c7a500911ac456e74b28a66517707fe07ff03ffc78a80fef43bc01f401cbc8fb65e13a15e010ec053005330404d23180dfb46ff21a901a9e06c006a701bb1d1cc32780ffc0fff1e2781f51e1bc3ffc78883c311e1a0f12132680aee1cad0fff13ce81dc07856395a08028b5f47ff829bc0a700f6f07cf01ca90f90857902f501655a80417a9a8041cc509201934707f0fff03972f0b03ed41ff81ffe0f87439421ee532689e76326883ea0ffc0ffe03273a3583ff03ff81ffe0fef472f23ed90af0a2aa08008b5e42a2011b47820389152260a9585f248a77029e029d8775c05b5420421868cd6c23e916bc86244a01210b410ac065043292329d0caa8cae4328832980ca806560657832f80cc206810687033580cdc0cfa0348019981a7e067a034681a5842123b650477266b50af4061a030c883a00b6a862d4463229dc0b4205f104870acf87ff01ec576883bad457b8151077603bdb4214ba778200223e916bc86244312a3ff87122a44c152b029dc0a782f9242daaeeb8173c0408432821949194e86554cd6a1944194c0654032b023580cc206900333034fc0d1a21090483a15e808f2845c02c4a3d3d0b4a06160316a188518dcd95a1bfca0c633db046c72b50ffe03f4229d8165eb891437021b89085267860ffc0fff1d9683fec0ea0077c07c381f500fe407fa0398ae019092004e0025b0e9b134b88504064f0678c76aa84290a01210b410ac065043292329d0caa86510653019500cac066103340335c19ec0681066b019b819f406900333019e80d1a21091db722c980fd48a761db283d99138e3a891d4507a98ced8ed910ffc05441db281fa90af43a74107387a9853b3a9d8312a1ff81ecc89c71da203119188e861c061b8cb240c6c87a9461301fa914ecea2676a287fe05930e8143f542d7d0c4a87fe1d9e03d9976880c464623a1870186e3891453b0c8b83f541be90df886a403540351c1bac0d8609e41148820022d790a882a5602368e2455f24a340053b814f014ec23ff0c24a1021173c66b61ffe0c9f1d5e81c801c8c0728039501cb81cbe0e6676430fff1b0a8e479d69a15c834b8bad4425b0141009c205e91d6f0eaec76208694434b21950195e066606572a4f9d7ba329d0ca806661084811e5116c241c07ff8e24535702f1a029d09c180e588726459301858513286fa46fb21a900d4c06dc06df93d39d79065110d02865103322a4f820022d79549e86644332a19990ca20ca6032a01a040d20068c1d6f810210a8c0aa6453b829d8758c16d60a78e2460cc28cc74328819580ca00d17068f834981a0c140275a1361534a93a6c452f814c4d9f4100116bc8ae60ca22e24514ee053c053b016d50810857a0236233b83ff03ff81ffe0ff647f72eaf439843ff9d1d412400af2e9b21ffe04290a01210b410ac065043292329d0caa86510653019500cac066103340335c19ec0681066b019b819f406900333019e80d1a21091d3f229d8751e0e4e447d2147916bc91a54236823b9117e045d04e30241d582685a6051702e79c22c3ffc13bc09c71d4481c99321e67c611f4851e5649822fc11dc88d60483a456d0a1c0c1e024f09ce87ff81cb10af40b261d3a01c9974ec91f5090d0fff10740e4e944ca1be90df886a40354036180982b82b098107fe07ff03ffc74b28bd6038c81d380ef407c103e903f7c0ff48ff703fb2397d09c40c9f107d0d8543c541ff81ffc3a344298014c820268dfb46ff21a901a9e0d5f0360035380dd83a471d21a1f41193e1f520ffc0ffe07fda327c3fcc3ff81ffe3a37464f838b81d2e0778072f2e8e46c2a1e262790192a226d07fe07ff032787f7c1ff81ffc0fff1d1483fec0fa80ff607f7a1cc5700c84e0707f0ffe07ff8e8106c2a0788078301ce40e120e47478b01e102260078943c681d980f1805900d9f214040f02ba1142148418021dea32a0800a69f0d1aa2b980a882a561c48a11b449b00555429e08d01c11c29d9c48c12d809c20b5f4312ae61473ee860a060b0319c1c7c0ea70282017a4bb6c3ffc73d6870d03a001db41ede07c2039421410261886d04901a44085afa3ffc73ca8b7702de01c69cb043ff8738e8710074381f410bd205901cbca429420c606064302a2fedce741570090c86ba435201ab01abe06c0022a21305099a223a0c4a8486435ea1aa81bfe0636431ea6a091f9810051ffc0fff1ccea104008b00459074ba10280e40850402f48669c32fa16561cda81641cbcc15700b20269f421489c4c08a8b99a46f32379d0de886a403530353c1b0e0d9706cf037581bf606ad06c70371c0e0006c2130c888e907d21410321ee0320c4aa3b7430321815476a06a405ff02fec0d800ddf08e0a681909809a9406eba18f80c4286a60533a367c13dc14761ffc0fff038a81d281ddc0f9e03f6a1fc00fea072e4c9ba14111eec8fcc16be862547ff03ffc727a396545bd02dec0c140c16031903a9c16de0c5e03fca39991fae85040593381f85afa3ffc72b88b7702de03a780e60850402f4b84382f481411cacc8d011ffc3ff872a08e8703e823e5d164c380002d6adf882d7410050c4a8ffe1c9fa10401d2e8e8f4cd3867fd164c05ae45a306b210c900c8e0302a47d8b08c6cf9321e833611f4851e47ff03ffc15ee0a761c7801c801c8c072a072f21cc00e640e66072ba9c800a0805e90cd385958712284290a0129c4c0ca086524653a19550ca20ca6032a019580cc20cfa0333019e84212390646f321bd10d480d4f06eb01b08229004c047272253c08da08ee445f81174138c0907451704f1830321815720086a406eb037ec8d8c2d7d0c4a86c006ef813054dcc85c906eba1bb10d4c0d4f0372837f84e4a85f6026610f18200ae31508200411074f03a9c0814040c0747214100bd2197d1c498157008a8a7131c6b822390d5886ad435201a981bac0dfb06f391b185afae3291bcc86f443520353c0d5c0dd603610227d098284c0425899dc83032a2b5099a06a4036004c185afa18950a0805e91c5c22de816f6060a060b018c816de0c5e1c0e862185afa18951ffc389d43bc23bd80b7220cd436021b050d8486a403530353c0dc80dfb06e381bc00dd006f40303218154e4a85f6031b21920212e16b216be8ffe1c21a1f411f4c07d602dc01f2915cc38924214b8919c480a95968d4500910ac065043292329d0caa86510653019500cac06610687033580cdc0cfa0344819980d0a067a10848151070a007ad5c2e2357d0d6086b14359235990d4806a606a781aa00d5406e4037881bc01bde06c206fb81ba40dec04c04260a18190c0a84b01392a659c094005f606170621822a2223c088438520852816b1167c10630567a17c03034169020c644860a3c846d0477222fc08ba09c6083dab04d0b4c0a2e030d0c790095c13c616be8625507d22f7907141ff81ffe0e3703a801df01f0e07f20398ae0a5c05c19400cc8066a03348331c34c80907446b0169808ecb6354163094704a3187b82820630833c6113d090d05050eab316053c523ff0811078d5b0a8ddc1ba4417a40c4486fa46fb237dd0df886a403530353c0d500d47037801bd01b0c13c822a50fff0723ad855c044dd203ab417a5066c1ff81e2eb8061bb4374885e7994583ff0d85478bc16b533feb80042f4876686e721ba10dd286a406a781aa01bf60df7037ab7f49bbc81f21214adfce666c18160b5c85ad459f016900a0a37da45db0df940f948486435d2dd540d480de655a705686fc50a76058f2d1a8312a121955ba86ba45a301a9035908de6255d377f03e522b986f1a0486435d235d90d4806a6035b01b401b8c0ddf06f301be81abc06c80372810010a3c86244312a15100b5091d74885a19002c62064806470425d08520a6743022c8c00c448af70286017c0132e07a4460b8161011ec888f044fa11a0134c04d944a78de5d0ca20cde0350825dd12ec8528049b018e80c5a8d3e469fa32980ca80cb606538211c20442d790ffc0688068b8347c1a6e056e42bd02fd90ba216360a3c89fb03d2212190d748d76435201a981b7c0dc603728de0108ca678a212e16a2090c86ba5baa81a9052920de6270b043a221d0bb60302a1819188c8c47432310e782b8013605ffc18951ffe376846330319c1c7c0ea710a10e6691f981ff86ebe9013464f837fd0ea00f8703f9118283ff03ffc3a40375947c3a6b5c39441ff81ffe374f03901ce9976906258200a355c0d6c0877421288f69ba521428312a1570168edce6165c6ea60ffc2aae0ea107fe07ff83b191d7e075a075b81d900e0807340390a327c0af2bc161ffe091f02480721831b22d3c2d641ff81ffc0fff03fb03fbd0ff007f9038b038b81d2c0e97077781ef81efc0f9f03e801fb00fda0e5e43b0224780c9c051e47ff073a10ae4057802bb03ed90fc4b6da45db08fc90d2c85050657832b82ee2361c1b8683d3d13f6dc1a0c4ab6e808428daa90c5c17180b9d96bf9b0f058bc6dd4b6f20243218950d748d7646bba1af50d4806a606a781aa81bcc06fa037901bb02c228dff6d3506254317012190d7486a40366837980df4dafa6d54971814cf062546a3a1a951a9c86a9435201a981a9e06aa06f301be80de40dfe0377362a9b4c014140c4ab6ad5b5e812190d748d7646bba1af50d4806a606a781aa80d6c06cd06f301be80de406ec06ff811f121de16114623ad89413ac06364b0505148312a42151a8e86a546a721aa50d4806a606a781aa81bcc06fa0379037f80ddc10ef6c5536aa4b8c058bc533c41880c4a8de6037d012191aec8d77435ea1a981a9e06aa037901bb02c228dff0877818d96c4a311e1ffc058e028285acd0b2805440340a1a091a0e87e8432883298195e0a760328019900d100d26034f032fc0cd20d1e0697819c82ee2177542728d994331a1b3043cea1448252410851b2c818956c90162f0533a1470090c86ba46bba1af50d480d4f035501b280d920dff02721922828f218951ffc0a4e0523013f00f62b65545130d968230618da0c80610e118e477e352285a66c670c370c6d04004200a23e9252410851b208241d6c9088b6046388e21104c888651f11062035b01b280da0047a4533a460cc92c3ff80b4c04865b1d81ae965241e760c48844a0c97015b92ede85fa6c37044802370917820021128325c199f0bb7a9e94081085f20443899686232311d6c4a06364b9c972c85afa189518ec06120603a16f917f4659e0b1c36192d33058e6c33062d459f97c587ff01770176e5ebe110e471a0a3c87fe07ff03ffc08e409fe1aeca299814be05311aee8d7d40fec0fee07f7a1fe00ff20716074b03a5c1dde077803df03df81f3e07d003f601fb41cbc84864d9ea3ff9ad6c1ff81ffe0490071f81c800e440e46072781ca00e52072a039681cb81cbe07300398a1cc81ccc0701024326cf515dc0e56442f327e87ff03ffc0e0484901c5d23f3020021ff81ffc0fff1ae1a1014080c0701470301c180e180e1e038a01c590e300e36438e81388193e05790aff2d4f83ff03ff81ffe359203fb03fb81fde87f803fc83a581d2e0eef03bc01ef81efc0f9f03e801fb00fda0e5e52338d6810ae4057802bb03ed90fc4885e645706ca46cb21a900d4c0dd606fb043bd44cc3ff86b2c0ffe1acaad6680b20d662176c064e5177177543271dba842f03ed90c9c05e8517704014312a1ff81ffe353042cc016700b3c074803a501dd41ddc0f7a03e683e781fbe07f003f921fd00fea072e464f815e409c4193746e72373d0dd086e9435201a981a9e06a806a3837580d6806d506df81b681bee06b2037a8d5710852085e022a21f693fbe844608260d4f1104c859202272377828f22d7d6a74353c03ed243bc0c0a86065aa303f3d0b2233d103f0a22780bf8079c42df226dc0bea07944fdc2b2791f94100551323540423321068105e115208028586495dab32942844f482098b0d20b1c0595059301f691f9eb3d1171c81f856a12089e0f39040145afa1ff81ffe34fb429a029bc0a700742074381db80f6c0f6f03e701f481f4c07d443eb03eb80e548c9f02bc8d3fc6a26858e02ca82c980f90b50e1f2f350103e42d4181f2e859119e88b8e40f94889e03cd2cac848982f1a331b059019590a9585f24332f0f9505e808860aae8214821780f908595221b062543ff03ffc684a850602848285c1cfc0740076b81db41edc0f7b03e081f081f0e87c607c7018c00c62072852310327c0af234d342c70d37910bc05950f730595059301ee50f78b2b212260bc6867a22e390cc68d1047bb4d2d867a087bc43520351c1bac342a03dca21780b2233d1171c83dd9697a130c4503014041e8c87ac444f01e654a2459920ab806d146d3a1a980d540dc7037533cd9a2a22fbc695e8429042f01ee50bd0d09e69208bb603000d2981e8c90ef45030375933ca4c3209ca05e80877a17900f728dd643520357c0d7c06c6036804c310a0207ac591f81e6517fc0f764d6881e41133eb469094d34835a468cac83dccd09d27a48d474352a1a900d4c0dce0372816b50ae016a20a3cb46a5a13a4f491a8e86a9435201aa80d8c06d006f301bb826188501050301eb11e8cb46b44db8599119bc865106770223d43bc4aac3cccd19c3dcc1005088c596211f48590152b0be481eec8bfe03cca6adc35801ab810848a47d120e8479526c0117026188f46591506d29a180d1000c0a8de6437aa1a900d500d470372037581b4c06e91a1504c310b5a87b942d4216406564d0d2113c1e66176c05e803dca164054ac2f920877a3dd91bac86a4036804c310a02089e03d6267e83ccc21780f7285e80302ad09d4606379a27a4104c684f0ddf67af0401545e28248200a2d7d0ffc0fff198d2124409280496049701cd81cde076c076f01dd80ef40ef603be23bec0efc08160206816e40b740e46522f0327c0af233e54214821785162877043292329d194c065406778339c0b2a062542ae017a067ce95f90831818150c0c8bef08c18aab5666c8dce46e7a14040d4806a603b521be00de033c119a7218b85f74483820c6ce966772858e136001654164c07704773acf4465642e39178d01dc9331a089e0ed1062546e7037980b5c8604431e9acc8573322c82ae037181b9c0b470b5d0dce5293062559e2a18000bfc099f451386368312a181109b285f62bb9051e4312a13140bec04c2031b217f865841da20c4a855c19d8a1640163e07704773a17a19b4ca9584d80336f0773ab8e45e3433a419cea37ed0d480dce06f30ab4c2d742ed80bd0198d03b821da15f24089e0ee533904374a1aa00dea060559c881dc16564198d17c901da117fc1dca0a9cce2e20c286a406f301819555a18160a3c862542ae037391b9e86e84374a1a900d4c0d4f035401b580daa06da037a82a180c0c860545572153517f60bfe031b21da10bec09b70cc6aca7c767c18950ab8334b45db08fc80ee090630afc818190c0a91831556accd91b9c8dcf4374214b00a0206a403530353c0dac06f806c701bc00db4334e431702fec17dc854d04cf211402acc18950c6c861d510f332703b4accc90bd010630afc818190c0a85f008c181895666c8501126c01da908da308e03b4257980bfc23411d9f06254623a3119184c43860ee0af9203b9241880c4a8dce02d7216b5090c8b4605a79b24993c81858140c106202ae0355c0d580d5f0365010f008a884ec4289088e83ff03ffc660484550737039fc1d0c074903a703a780ea08ea6075381c81193e057902710b8090bd00745442f016405596269f1d1d051e43ff03ffc647c0e3f03910393c0e52072d072f81cc00e62873207330327c658a885e02150a2c51cac865043292329d0caa8aee0328832980ca806560330819a019f40666033d084240bd0059516a7a297809bc09bf0392a1c9164c08fff058f8b24c0e4c89c60b1923ffc185e32bf072721870186e15fa45afa1895184e0615475b329945db0ca7995e426dc0a2c04a809a9051e428b012a027943ffc64fc2d4f426d0297809bc09bf0392a1c9165628590515d051e47ff83959653e072c593c8c46c2bf20726472723119093005160254011b4185e04b8490984f4858fb1a887ff816384d8023f202ca8e5687ff8c9e0652a1c9a168c31fe64fc328842cab291851b19e687ff817a064f22d4f43962136809bc09bf058fb28187ff839590b202f17426d01378137e072543922c5bd44843ffc0ae40aee0d2e2c8ac72b417a1883c14791ffe3254072b22bb80b2a05e816a7a297809bc09bf0392a1c91356e14d64d0e8337919be9abe0328832980cf80669192c01cb12bf2311b062323939185e0516025418df845f8b00951d88444562b324f1928a2b99915c69700b20bc5e1ffe04de04df81c950e489ab70a6b2687419bc9abe032888424647e2c02422f0164107cc1640cfd41ff8645085720c9a2694034b88579042f03fe81d3e0ef707c303e9c0ff4c8ae140c06160c450c26030a23ad82c8aac982c82abe86a7837dd44cc327816be862543ff0c0006422320c42c70c8710c140c1618c00ffb83ff0c85c0fba87dc0aff31d283ff0c84d1fec85e863a531e51448b1fe83ff01de41dee8efa18f68edf83ff0c7450852320547fda3ef909c4c59e0ffc31dc18ed01ff863d831d203eeac59514bc319c02d6a16b963e8106205afa1b600df4c64a0c4a8dd6437621a901a9e06fa06ff27178271316183ff0c7a00fba87dc2bfd07fe18ee83fd820c0c7820a3c8518046b0112848bc2d7d178c0bce0b7d04e262d907fe18ec23fd909c49e860ffc059503eea138863a48c3f367d04e262ff07fe18bf22ed8631884da052f026f809ba04e2079723cf91ff40ffb074f83e181f4e07f103fd03fd80fba85950312a1ff8633805ad42d72c6a00fd495f90830a2d18188e8c46435202c18191c06d8031b215691bfc90a827a50400571c8947c5e34319f0204222f80a7a049949c30b5e4236012a58c442d7d1b9c86e843520353c1a8e0dd6036d037dc27a4055942ad2311d188c85ca02ec05be83ff0c6140fba8595467d21fa425c2170913d42d7d0c4ab17f43050305862c83efa4f42b80a62bc84e218bba1f440faa0f8f42f42d9998b9a30380ff8315f0fbd316d07df01f702bfca8a6356e1ac0482b316b13d0b16185afa18950c140c1662c905e802ca849f8243417a00b2a15f90c412e024830104c82f42e0283ff03fe81ff60e9f07c303e9c0fe207fa07fb01f7516be859518a7a2f18179c64ae0800851e43ff09b0061403106446b011b41ecc8501188d81fa95c722f1a13848c449331a3009020423cf9104e053d051b0c3300b5c8b3e188e81ea5625c047942920293c3666c38a16bc86244330a19890ca20ca60332019b41a3c069d0845a257d0b04888602d8018410c728e022918093648290b5f4312a57e4188e8c46461301850186e061c475b0400428f2b8e45e34097744bb21021149e0a47020a08e010b1457e544cc10010a3c87fe11a00c2f50cc286624663a6adc0ca20ca6032b03cf90ca006640336819e00cf80d1f067b819c409ba040844138c3300b5a85a418708c2986162097743d4a3d993fd604dc051b0c0747974147916bcb0cf02daa257d093804bc45238c34d08bc09ce4275213c0183c9cd60ffc07a944e30281986442d79174c0ba70b19040146e721a901a8e593211f48b5e44ab816d50a7c049c173e0241d58268c2f0afc8c4682002147908f088ef4d5c0293c091c21094810a1991082a0651580f051e4330a331d0ca20656033c019f00ce209c604bba1480278c100148e60408449b01178341025da080087fe0201011b04680305a03f5215e82bf2289903d4a91cc611c0f3e426e8c1c460d6308c1ecd1ab70d5f233285af2c2010c3405b5449b825d919bc86714328819580cc80cc74247051e583b21985198e8651032b019f00ce204f442900977922a0848d162e86654653069085afa1404146c0c4746232185182ec2d7916be87fe02548255809580f3e47b3216d50a020a3605bf0311d188c8c37030e066ec2df414790ffc2e390a8983cf909ba3046023c223bd149e2109445f825dd414e07a944ab03cb9140c051211a10f6683ff019850cc486510653019e00cf80d1f034c01a7819ee302c44ab0b0191ecc89c70bf701404146c0f2e580e214300a2407a9445f824dc4e7414790ffc097744bb213700a400a4707972c0381ecc89c70280828d8603207a942890299d4698a3030da10b5e431228d29126e060e02daa18b5152c061802c6219102ea42d7909e284f444e32186893fc1ff809b409be026e812f112ee8f2e479f212a93d2c1ff810bc2fec44df0137409c40ffa074f83bdc1f0c0fa703f881fe81e5c8f3e42c80a2b8356e1a1d0d5f2a4f820022d790ffc2fda4249024980ef20ef7477d0b809176c09764339232bc1a0e059017c909a7c3b8c100116bcaeda57dca14d40a6c0a6e03a081ed40f9807d103ea8b665176c059002aa21a050d048d064328832980cac066403440343c198e2109023cabef04d3e1f2611f48ae60f27ad8983122bebd181c0629031501d440ff82e0245db01641670c18915f448bd6062b0315c0e980ff7170122ed80b202a5617c909a7c7e34100111f4af91422b022b80e9a0752170122ed80b2008ef4663a19581a0c269f03a322b98eeccbded176c23f2469321a510d2c8651032a032bc0cc2066606570164011f4851e4d5c0bdf511fc08ff02472442884984149611410055e6887c003e28b8090b202f5b17afa209c0a7810ef534f81bb90f7486aa0573046955da606a90c900341d104c8caf033906634089a1e620a3c84dc38ef040042042bb4c4d3e1eea0800851e4201011b0151e10ef534f837590f7486a405730501d0da0068146832341d0ca20656065781968198e06720447844fd2a26124e0423a293c0f308f575603212f135ee0501051b024dc1e3e8a67428907a2847d218915e4e859a059b02cdc1fbc0fe70240818a00b2029f4134f87e09785a16385e30a44c152b02c981fae8a76171c846940fccaf1a0cc6aedf8328291c54a144628080088fa428f22d795dbca4ca4201014f015cc1a2742ab256251edc10015dda8402029e046285e0815fe5c050b5f4312a1828182c0590152b0b4685d94849c173e042990b482ee14280828180f688f564236867e85d0c845e03288b82d716416405dba118a05afa18955dbc860a060b01f995dc007b44280857e4311467e8113c1e8249948400457308f10b1cc1ff81ff40e9f07c303e9c0fe207fa5d8b0ae62b1306ba435ea1a900d540dce06ff816b94bfc16b616bca44c152b016d5151c15525cce85901457010015d2e896e1722a19440cc20cd70340834385d401c0d45730bacd108c2456227f0400447d22d7908108ca7465721950195e0666034281a5842120ab6023c211e511ac27060e338b928810c100116bc853c020a812700aa8847945d389bdd084c100116bc87fe173da10080a782a5608d2815510fc88ba717440902048289019482b07fe02542e3a847d214791ffe065d0332019a8112e21090483a28b848bc221905b410015cea8421042308ce0468090fe0800851e43ff010210ca08651033083378097889b7079f26ae05114089e0fc92e3742c80b9150ca20661066b833781a1c28ae0200223e90a3c8b5e44bba1370149e0479420a844fc08108ca7432a019980d0a1ab814450241d4e0c0ab6048782438127e8a7705c30ace8328019901a4c210911f901ff854ac2442491086adc0fc8889e1e7d0cde508c2c1182c809b0047e40976466f219c50ca20656032801990198e910e080088fa570d28fc91a4c8694434b2a5fd0ca2065406578235c08d406580333032b80810923a120f0400447d225d919bc86714328819580ca0066406638842451d88475447d8235c91dc14790cc20cde067b012f1149e0a47023aa277c4e74100116bc8fff16cc8b53d092409260382838380e6a0e6e076b01dd0100e072242480a7881dbeadec16f4a16380b20b7560a3c89fe15128754847d2b759165c0754442f09a7c0ee28b260773229d85a3486814683219440cac06640663884243570a4ea5ba813b80ea90472042f09a7c0ee28ae6163a016b90b5a8b3e02d2014791ffe054416d9ab6d85a34868146832341d0ca206560657819740d100cc7033906ae0097089b7044b23e482ae81578524494065b522d1a453b03b99168c106143520357c1bcc2a5920e7051e47ff81a051a0c8d07432881958195e065d03440331c0ce41e4f1695212e1136e225a08008b5e47ff814d40a6c0a6e03870387c0e820e8603da81f300e52849014f10b6187c7c241d121c090f0ac908fa56a98b5b85ae08b2e059303ad91f2c885e134f81f2515cc2d1a4340a34190ca20656033201a20198e21090f27a93a963a0b0216b54147913ee09fe10a00eb6847d2b54108e4085e134f81f2515cc0aa64340a1a091a0c86510653019580cc8068806878331c42121e4f02b2211e5121c241e0b1c059009dc0eb689d50eb68200223e91ffe2d034202010f4087c087e0220012080e028e06071781c70092029e20388ab4a45a6c8590169b2217858e805ad42d22d3589d50e07923b01c4915cc0544169521a210d128651065301a041a4eaaee15cc41da0b1c2d0605970381d10bc0b260713a29d85a32a3f24693219440d022d1a14418712857320c496842a84449c60712457301510234a8681434121944194c0688068782b5d0ac885a4059f05ac828f291a03854147913fc0b2e1c0f062447ff8b3750c52062a038f01d441d4c073242480a7880fbcace842c708e5059e4a14759e32cf005970ec78239021784d3e0b2603f2a3f5914ec2a56234b051e566f211c813fc085e02c808e504d3e07e545732a5889dc0ec787ff8b0881c7e0720072781cb41cbe0702154c03ffc59a229220e49051e4262813705966848c165ea1639662c100516be855c02e4010642a143ffc58e805ae42d6a73a00e428b1f165b872c965a0b1d00b5c85ad565b8418d569c2d7d0c4a855c58bf0fff59610fff163f8b2ac39642cb80b2a0721472b2b225291ca2c859362c8507ff8b1e14a3e2c9e129121538367ca8f750b108cc4ff4c1a5146708654537d2c851644ab22951628650432881984591e6cfa0a3c850d045f883a51c943ffc140c0501039329bd472743ffd64043ffc1caca522484d977187ff8b208163c395a1ffe0b1f136c87219637a163851640fff163b839590b206ece39d01c8620c60605563984869355a9c78312a82b549d8064853910b2616238a2c816be862547ff8157058942522561aab1300e42a69f14e3816b90b5a906145a301a901bbe0de6037d018190c0a9a9405f72aab50c9006204623a16d80dfc8501035301be430ec141434d04ac639d00fff1360072187ff810a45880ac2b161a839590aa2a68a1ffe0429161ca1648164e0e56442f072187ff8b0ac586a1df41cad26d846e721ba10dd286a406a781aa01bac06da037aa6fd87ff8247c0e428486442f01ae91aeea7021cad050208f90401428f2124047e62aaa422a839fc0e92074e020501030555c847204ff0aae95fe41479145c279a19bc86714328819580ca006640663811e508baa4d6167c16ba19bc12f208008b5e432803498ff04147929ac84980286833792902337e0a3c8b5e45afa18910c4aab0d558b2ac981d1ca9c702d7216b5167c0b4602d201640359087454320019280c900c8e0302a37991bce86f4435201a981a9e06ae06c38363c1bac0d7e06c701b681bee1611544c818810a580501039e2305c160c0614039f21569155c84a602df211b408520a8702e6817685622ab0f42f8013145716ab8d449b8170457628651033201a784212062d450f0aec908bc045c566b13cb08eb051e465b8198419bc0cf6068701a84574e0475429204ea828f218911ffe0474022f01170088a13bc4567215a45726895608f5a12e1196c85280523832980c740d3e0c5b0400428f210214e0c865245172b7b85af21ff91a3410010a3cab6d55bca11d008bc045c159aa19442c968956020429c190ca48a2e04478329819ac245e0a3c8b5e54bf816d5126e053e1596811d5091c0524159aa944c27542d7956c4297f02daa24dc0b888d2e4328819900d3c21095643045e022e02d7d0c4a85900d6421d150c80064a0324032380c0a8de646f3a1bd10d4806a606a781ab81b0e0d8f06eb035f81b1c06da06fb858450c40852c060b82c180c28055a4557212980b7c8a8702ed0ac450be02b354328834b82c96924f248d0400447d219400cb4066402042241d089047ae080086614328819400cb40408444791eb9355816b90b5a8b4605a7a73b8312211b44e7684754320019890c5a8ca602f8818341a5e1712163e3a3e0a3ca1091476214391c44ac3d08a0134a130e04d9113f2b01535589a7d0b5a8429042f01d1515bc057002aca181523ec1b6a0c4a8e8e556581d15538e05ae42d6a169055ba8af705a309ced0c900c8e0302a1bd11a9e06da06fb8584551320620428081cf1160c073e42ad22ab908da0429054388d000af4058a468fa9b4c348418950ab82ad346f32379d0d4806a603720371c212a16a20c4a855c0303218150c7a2aad45a3aa50c6fdc217815ccaafa14ec2ac245db8177047e4976f42a323ef8ac4867490aac990a527126c0152b0151047e415560b1c0595059301d151d1e885e053b09b0054ac269f11f90469474746b5c39a418950b5c907f0b5b051e54f10aa7d0b1c2aa344ff01641514caa852754399e27702a9855372a96154b8aa6035ae075903b083af94dfc27dcd9f46b5c733c100111f4851e45af211c813fc2a29442f09a7c54fe8456045701d300e8c88ef457301985198e8651032b034981a0c23f22b050b5e43122a93917ae05ec062b0315c1f8c8ae6152e0a2c054d62a6f08318181952e01816164c07e942a20a9594e0437390dd299a7435201aa0140c0dd606fd81bd40c0c860554b4a223c27fe0b264a1f1061435203798535c18160a8805554340a34190ca20656032801990198e2109523f08fa43122a891141c0a0f02840313c0f748ae61491010010a3c8f1f505a2137047e48bb702ee034990d2c86510657819d419ec069c065708d38081085460bb7a29d81eee8c1f151501e89140c8e920930273e0f70074403ec83edd4dfc2cb89dc423e90c48a9bf42cc81668166c0b37047f81204189c0628150b86b5c75f411c85418859003eca8d1c163e3f3a1b9c86e9435201aa00deaa2b60ffc0fff14f3213145160842914f404f480fb2a69f03f022b983498a3f242ee034990ca20cb70687034d817ce0ac742b3214f0222c2b983498a3f246932349d0d2c86510653032bc0d020690065729c286a3a91bd4dc414791e4e84dc14edaa2f927a48d47535901a901bcc29900c0b07d94fada217847e48d264693a1a510d2c8651065301950195e269f034081a400ccc0cae0827a2b994e1416b50dd286a8037a8181952d2181608009d2c41c90a76154d1063537b0666518306064302a17c035ae298b53650d4e4354a353c0d540dfe0377289b944301d75535a29785195299d0803051e42c70a679085228b0145f03ab90eb884dc0573076a1176e05dc054f81540bb7ca6654ce410914414a2c0517c29960eb9299003ae2a4880a880ae60dc3a2edc0bb817ae391113d2421b010c41a9ca7720d5328ca42148a60927a484360218835390d52a6b24ee5295742c70a5bd4bc434990d288651032a019840ccc210908eb040154b8237390d4806ae06eb037ec27fea59a529e18960c4aa6ab05fd816b90b5a863d4e770dce54b2a1a91456c109044fc37391b9e86e8435201a981a9e0dd60378837ec0de00df709ff86a5032ce188252a8a69f149128af8312aa490525a269f14a5816b90b5a863d03241ac886e72a4e4cd3c18950ab805ae431e82d1d20c286a41b8d08fa43282329d0ca20654033081998421219bc120f28e8525f0400428f21235498c100111f4a1090483a11e5390c82c60d4828ad0f25051e45afa189509b809b703c923cd90bec05f55243291e03c92a290243417f817f48eb64d84100208008401447d2147909b828ed459301f614a3e269f07d7aa3d8120e86644332a1999199c86510653019500cac0661033a832d8194e0674147ba1490111e04241455a209c0810846c02a50211d12de04a92531041e0811216208f10b5e446b06ae143f4a27a42d8012680b8005c1460324ed519908fa50848241d08d411d60a3c8501050301eb90f4a849802868a360424686644667219440cac0cde033a819d1467c19850cc48cc74328832980cac0ce6033b019c4131e84b8425409868ff486ae1463c1005512e84094edb08fa4ff4882a9093220ab091904bc847d2947c4d668fbe0802a76d4204a87683ff03ff81ffe0fee07f7a38b81d2e0e5e54542297cd9f4852420049dcd3b6c6e1d4d808fca1bac0dfb513723a208030ffe13ce8fb68200aa25d081204244edb06ba46bba1af50d480d4f0355037980dd80dff030329bcc302c28180c2c311e29928486435d21a901bcc28865105129227a504004d0e8829c3fd204085084913e82c80913047e4689e184c188220c004864aa391cd927604868243235d91aee86bd43530353c0d540d5e0376037fc27fe227e242a147a16bea84f543081815175c277b54352164814fe055a436c22b7d3bcc2b7c0a9a86d646d7a1a901a9e0dc606e701b9942bc10050de886f646a781aa80db40d66022a220dc0b2a156a0c4a855c0318018c4168e05ac456f05a8841b845494180a1250d628d4f036d016542acc100508a888370223015610db086d9436d21a900d4c0d4f035d01b901b8e06f0037401bd00c0a84864312a15700c600b4702d6215c08ebc18950b240559436c21b690d480d4f037201ba00de805ad481a86058200a18951ffc276d428481428142c0a170386039f81dae0f6e07bf21f040f8c0631078329f35500a859213ae02099500c0559436d2353c0de80605444782fbd3fc4213c200c9f480c0a8bef0200a223c4ff0082646a3a1a900db010d61367a2b7c86fc10010802851e45af21078109e044e022681098109c26cf43cca1a90136e0d97037882ffd32ce05cd04fb01eb109f804a8028b0135919dc8cef43288329819bc06520693810210b6a849c025c210b00b2a71fa08028de653d921a901a8e49ca08028b5f42ae018191bcc8de7437a21bd90d4806a606a781aa81a8e06ad06c701b540db40d66041321151109e088e42aca1561133e859205cb8a8685afa15701bce86f443530353c0daa06da02ac21720543414790930050d09d5040045af21268093242760c4a8634031a83a788c542d7d0c4a85ea13caa2f7c0c680635074f14c98312a3ff81ffe278713bfa14240a14074003b683df90e508490043b014108fd43ff81ffe0eee03f6a1cb9092008761378993787ff09d541d2e077841f50b5f45d72777835201b582a6c2b7c090c854d48508d7691be950e86a781aa832328dfe037713ff82ae012190d748d77435ea1a901a9e06aa03560357c1bcc06ec06ff811510c0c86055379888e86a3a1aa50d4806aa036c037980ddc9bf608028b5f47ff89d2d0928049507378391910ec190f12ff0fff139a21c81092008761378814104e26062542ca8311d188c85ae42d6a31dc191c06254d64218d94d4c8dfb5237a3b582bd0b169393a297c090c86ba46bba1a901a9e06c006f3035380dd806065362a6e6938fa9c81362c18950ab80bee431e8475c2d641410d34418954de2059502820676c0b5c85ad53898311d188c8c7706470636837d237dd0df886a406a781aa01bac06f406c309b983034239811ce045d42c50400447d2117008bc406e0d480d4f036c037980dd8060649fe06058200219400cf811f708110666489a05b5845f811b447742d7d243218961b9c86e84374a1a901a9e06a806eb01b080dea0606428202d7d098084c15058017242df41b001bbe0de6037d013050c0c8c4742501a9482cb127882c9041850b5a86a406f312698328832980cc2066542470b5f42ae01b500db00de602ac215650c0c85c802c90a868200a10e010ce209a08f0a415330d0400469321a510d2ca338432881950195e046c033081998195c241508110469120f0d4746a721aa50d480d4f03550379909dc37390dd286a4035401bd51dbc1895169e94fe476e86054352037380ae016b208029d3f12760110408028fff024321154115e0458022c839b81cfe0e8603a481d381d4c040a020601c814bfaa66e45db017a00bd210ef42f001d150e728dd646eba1bb10d4806a606a7837981abc0d7f0366037f8113c0e76425a067e80e7c8501027d227bd187c8e7e0c4aa3b546f32379d0de886f5435201a981a9e06a806c38365c1b3c0dd606fd835f81b1c0d9606e381c000d840df706d3098640e72a64a02d622d3c0c6c8a2702fb0227818fe84c4061381848affc18950ab8262c4503014040e78873e4236898b84c78063645a3a2d3c164c16b60a3c8624463702d181d1e88bf0477a19850ca2067c034f018b50c320a2f09e904a8044f0e76828f218950ab826000747a2d1d18ee13350623a1cf10b2a08bf03a2a227848982510073b26adc34e66b120a0826100312a16b90b588b4f031b2289c113c96420c4a855c130009474168e8a674317017d818ee0621444f01475098809ee0268a11402604189533fe8b4649b30625439d294a04a9885040cbe859584aaa07455226097b9164c19ff42d722d3d2a04147916bc862542ae03a3d14ec25bd51dea94744b080de646f3a1bd114ce86a403530353c1b3c0dd606bf036580daa0dc706ef01b081bee054105a3a18b80c7a0c77099a822780c42873c428ea9651117e050d04ef02df80b98a35e04e3816d5125e0a8e04e7265a02aa416b90b588b4f08f622d7d0c4a855c06f32379d0de886a403530353c1b2e0d9e06eb01be01bf606ad06bf01b541bbc07000361037dc0c6c888e02a081151113c2590452b018f80c780a260310a96510b6c05cc430ea12f44f7c2d7d129c05be42ec897e85afa299d0a3aa589430f01848226213ea16be8c7f4310a17d00c3816fa0a3c8b5e45afa18950ab823bd528e837991bce86f44533a1a900d4c0d4f028a836780dac0db606db837581b2c0dc706fb82adc168e862e063b84cd4111e089e0623a18850e788e76428ea16a4117e09b6030e08d540b7c854c05bf015c50b6a8bef02e804d682ae0165410ec05ad422a215c0111c8605528a06ad828f218950e7284dc129501d1549da859502d6a16b9169e253945a3018d91bf686a406ef837980ae06b360c4a8e8f528f894b4477a8de6437a21a901a9e0dfb06fb866f431b414044662846d0e7d244c128820b485db017a00bd20745505a0739922603ffc1caca5103b51051e450fa3818312a157014ac0c7e0d3822d1d0d480dc751dba1a986f3c194467b48fc947568fbe47288fca0a3c8b5e4312217b80f2c87e943cf21ea109b80a76045f893d546aa04a909ab0400428f22d7909240926049381d951d9ca0c9426e019d9236612e20800851e445f81434093024e111bb091cc20447fa5029c1ae91aee86bd43520353c0d540de60376037fce40c418c2bfc8ed6110e082e432c219650ca20ca603320198920ac2d3c31b423e90ca08ca74328819500cc206660d5c08424120e8479423c2117008da7fae41f4249603c326cf9080088fa428f22d790c488fff0503014040f4c8f5e4236867e44670234012398925c0810845e049b023bd0cc286624663a1944194c0656032e819900cd4069e032c833dc0ce208971084857a10978948c044301480148e05b54483a245d09d48b4e0306862d8547a43f8e9f891dc0b5a8b260d9f228180a020c3f0831810010a3ca46e0302a8ed40f008781478722fbc17fc0efe4236822fc1dfe89b60d12091cc46aa051602042223c095a135a2bfc10614352037988f6419413468865103309ab883520de691da8181541680bfe078f267e43c741370efa41ff81ffc0fff07f7a138872f41ff81ffe0f874271072883ff03ffc0ef884e21c8d07fe07ff81c0909c438de42129279484f0400428f21088108c0478452788425246225de1a4c8694434b219440ca80caf033081998195c2109020029054d2ec4f208fcc23e916bc8fff11e20909c227e86614663a6adc0ca20656032d019741a3e0d0602aa229dc14ec05b542bd012b03a588847448b044c828f22d79149e210943322194419bc068104bba155109584a4e0ca08ca74328819500cc206661084913f920008fa847d2902041561ab80483a19910cca9abe03288329819bc066e480306614663a6adc0ca206560336819c412be25da415671ae14ee0a760c24a8e1d0af40651119da19840d20913f465301995084c1104200c2d79176e05dc0b6b0400469321a510d2c8651032a032bc0cc20666065708425059416b50b48106142b721a911cec2edc0bb85dbe1b9ca0d70dd119200340a34191a0e88fb0246819440cac0caf1061819900cda06880663819c812ec974e023c2663412be848a024481514daac2b982b120ae60cb4a689d1a0c98e7390d062542ae01819476e863d0352108c86eb037ec8e6c2d7d0c4a86064302a17d80bea0bfb02fe018d9340616fa1a4c86944328819500cc206661084a0f5859301858afd4209908789a721a8f05ae49c585ad86f32395820022d79081086525078a32980b6064c617de181616bc8b67430708fa4483a8dc51c441479280486504d1a21944091a066111dd05a009110b5e468b8347c1a4c05b542bd233b822201479091c045d46d50b5f4312a357d1acc86a403552358886610df82360235846e22365422ea36d8200223e9110e04442037051e51b2a12380b400479424421989194c19a611f4851e50b12241d149e0664485184c9833c219e50ca206540330819991a7c37581bf606f624370cee4677a1944194c066103328842423cc1264110e263a20560a3614cf08bf0477a4f282744164919f416d51a4c8651034c85dd851b230682fb0636868ba8cd834644a48090c93d224fd0b5e45cf02e7c58bc34990d288651032a019840ccc210908f1051e45af2189143f4a27a42d80170416fe05c202e008c0408f088ef429481490421288bf057d019910cca866646672333d0ca20ca6032a01958195e0d0e034501a380d420690065381a180d40228e1167218e80c5a85a502c621864ff5c299d0da0902b43520351c9e94100111f4851e4312219850cc48cc64663a1944194c0654032b019400cba06640335019b40cf0067c034001a100d100d1f034f035180cb2065c067b833ec1a1e0d1e0351019f81a2c0671034d08424120ea2841152a162045960582445f01021459c8448048ba28f80a44051a329d07fe07ff03ffd143410010a3c862443ff03ff81ffe0b3f057d018b50a340641030c81908122e8bbe44e3813a445628402041f8112009708ae7055b01370088a15960800851e47ff81021105c888702b102af80a220ad60295226dc44bc10010a3c862443ff01631451c8b3f057d018b50a340917421002a5d0894056a0322a14940a5004ea05df22718097089e612bf040043ff03ff81ffe0582445f010210a940ae7055b0ac7831221ff81ffc0fff02d302d3815ce0ab60316a2cfc563c23e916bc862443ff03ff81ffe225742be02bf815f608ef4330a1989198c86510653019500cc80684068f834980d3c0d0f068b0241d0b6a8b9e05cf816310b4c0b4e057382ad80c5a8c6f158f0400428f22d790c4887fe07ff03ffc442e04784477a6ae00a52052102920293c421288bf045f02be80afc06644332a1999199c8ccf4328832980ca8065606578335c19bc0d0e034501a640d420cb6032f033bc0d200ca7034a01a180d40040842daa2a58173c05ce02e801631108e8bbf425c224fd4430062d42d282b9c156c044c4563a131826a42f9831d4100111f48b5e4312219850cc486510653019400cb40664068f834980d3c0d1e0483a16d5173c05d005cf81631122c0b4e0423818b508108b3f045f014f42c14100111f48b5e4312286d5173c21da4330a19890ca20ca60328019900cd40d1f069301a781a3c21090483a16d50b8205c002c02841c167e04084316a321c190c09174210058a82002147916bc862443ff011e111de8a4f1084a22f80cc8866543332333d0ca20ca6032a032bc19bc068e034c81a40194e06940350010210b6a85c102e1017000b008b3f0316a32180b148bbe442304b882002147916bc87fe10cc811e111de8a4f1084a22f80cc88665433321944194c0654066f01a640d200ca7034a02c5d08108b9f0423016d50b8404b8177d08fa45af218910cc286624328832980cc80d1f069301a781a3c0907458ba2c59173e0b4e02daa18b50b8205c0059f858085af218910ffc0ffe07ff816d0181c0c0f0304018240c52062a038e01c781d4c0efb03e301f580fe807fc02d902d981ff487f843992327c092004e202bc885100fbca14650a3a1578200223e908d808d60483a19910ccc8651032a01984194e82ca080087fe107d017750f188699434d219440cac065003320331c367ca13a4216010a8204484f428f43b1d0b2c4ee2427e0ec74282a140821c91e185971359828f284d913fc20fa0f190dfe34e30501050303d9d42461eaa0800a0fa03c622178367c8501050303d9d0f54a117108e8848d0cca866646530195019f40ca710858408847d2842408f28478422e011a8483c24d808bc04e9423ca33d923a2842608008661433121944194c0650033e033dc42160408449b01178274c235c12ac279e11f49c690a3d08be02c0a3479194c06621055823e90a3c88be023ca1605091a18e80d1d0504367d0400432801990081088fa4e43011e508b8241e0ca08ca743288195019ae06750673824f8c9cc23584774151008da058a42d31a348204214f1062418191bcc86f4437b21a901a9e06aa06a381b081acc13c8226d06a406a78351c1bac06c209e4114b83ff03ffc0e0485791c6f040145afa1250092a25fa0a3c84ca452384c886a7835389e4415105534100111f4851e4340a34190ca20656032801990198e04084483a10549f8422dc343e82ae0a3c84dc3f710479445f040885afa1754175e18160d7486a441191acf0a3d08fa504e071ad08008b5e4332219990ca20654066f0329c0d2809774bf71fe08200223e90a3c8444050f8123808f08479422e0243c08ba206a5044a33790ca20650330d0dce06f3049c42d74100116bc862444bba598408420408432821949194e86554d0e81944194c0654032b019d40cdc06900673834fc0d1a095f44c3015e80a920ba60264a162517cc05a50c5b0e8e07e381e9940c816610e988f5e83ff03ff81ffe0cde466fa19c10ca20ca6032a01a1019fe0d0f068b02ad815ce056642f91ff38200223e90a3c87fe07ff03ffc0ad0203310092337919be86704328832980ca80650033201a100cec0cff06878345808108ab6057387218120e8444050f87fcd0be4049a132d051e43ff03ff81ffe0887024c812f119bc8cdf433821944194c0654033201a101a1e0692068b02ad815ce1acf0200223e90a3c8ffe0483a123408f28416045f015950ac88be60b450400447d2147916bc89774bf70800c081084ac0210872180b6a8478434a212388ecc23e90ffc0ffe07ff81941194e8651032a033f81a1c068a033301a1415ce0ab60e35a23e90a3c84440247011e5121e045d053f05648503014043d0c100116bc86614663a19440cac06500693019c4d76442502dac100516be862547ff815700e9407f0062f81cb90fb4993746e72373d0dd086e9435201a981a9e06a806a381b581bac06ad037801b680d6406f509e904130359a845443032223917dc8409041b816d80ab08adf0a9b1fb00fd521d200eea0f7a03e683f7c0fe876a20a0c0e7e076b83db80f8207c63b510400447d22d793d6a9f8f44070203c08aa0456045701d300e9a07510477a1985198e8651032b034980ce209774a6b05fb81cee85b544ab874c439ec100116bc9f82429a814d81d0c07d102aa2341d195e06720a6b076e87a3c100111f48b5e4f7187dad09240927076b01dd009788cde466fa19c50ca20ca6032b019900cec0cc70e35a147908880a1f131d08fa45af218913dfe1f5b0fac2221c093204bc466fa32980cec04c844c722f5c141c76a20c48862c03f71da88200223e90c489f35450703dfc11fc04800e3b870353e7e0554453b829d80ac005610f84276e40ca209774328019901a4c04084256105b8f9e025dd2fdc7bea19bc8cdf4328832983426867602f9107c820022d790c489da845eb02f5c0e9c05b10f92a7be812ee8cde4328819400cc81ecb081104004f84219440ca00664020427c59198e86560338825dd29ac095603d4274c43d94100111f4851e4e430241d08880a1f02470132508f0867642108329819be25de197c0661033a81a040aaa855442b0829d83cf0132611f48b5e4312214200bdc76a2080088fa428f22d790c488ba704230706c081085b5482a81941194e8bd702f7019440ca80661033a819983570090742221c3d85af218911ffe05b40314818a81d4c07fc039927b043da88651066f053583b741eaa080086500332010213d9a1513044f0f3f8338a1958f5cc100111f4851e42110211812ee8671432b0331c390c7a5e093204bc466f219c50ca20656032801990198e174e07b3a1404d9f42d790c489e9545b3816d00c52062a03a881f9515cc1ea74912a658d24841a06080088fa428f215100aaa868146832341d0ca206560657819400cc80cc70339071b42044241d091c11e208008b5e4f05079ac3ce68cde466fa19c50ce48651065301958195e0650065f819d8198e0d070f3a22b9835ce8556491281248124e0a760f3c0263d158c263a0a3c852402868287ced741dc4f0e4100116bc8977425e253582fdc0926024c9e498200223e90a3c8b5e429a814d814dc07b503e601f250aa88ae60340a1a091a0c86510653019580cc8068806878331c3c9e09074222012380ac8890f08f308fa428f2123408f0848902450ad782002147916bc86244f0e22b9835ee995e05eb817b00bda05ee062b018983c488846020421941194e8651032a032f80cc20675034081a440ccc0556453b078a508881c6820bb051e47ff0786509928a1f0b45040042aaa1a050ca20650034401021107e15b20f740fc603f01b54820022d790c488ba70423010213836065042daa194417ae05ed07e32343815cc159a080088fa45af22038101e0456045701d300e8c88ef457301985198e8651032b034980ce20d0604bba5fb80aaa8ba70b6b0400447d22d790ffc0fff0ed4210f810fe09060380a38180e0c070c070f01c500e300e364403011f83b52885e0ed6877600b6a8d26432883378ede415102aac2a383ba405544683a32bc0ce476f216bc8a760713a76f80aaa86814683a1944195e0d17068f819c80af409774a6b02e981c2e8589450301690cffc15803b7214d6070ba2818d9f4147919be8671465301958197e06760663813250a48050d0463047982f9012682fdc91c709911ad71c0f1bfa0e3b875f83aa2853c02170221c09320554425e2337919be8651065301a100cb20d0f0349034bc105c88fa45af218913b168599059b82b390be40a8e0b6b0ab6047d22d790c488ffe0547070c00b6a85f202e222b39121e06380b450400447d214790c488d264693a1a513836865106530195010ae0661066f019d419ac06660673834fc12ee9513042301084107e098602aa2155514ec056002b0813250a480a3e050f8144008f01c880eaa8241d0c5a8b4e122f07fe07ff81dd80f9c6efa11f4862443ff03ffc3a54859802cd02cd80e92077607bd81f381fbc07f14396a6b5c1d7c885e3a710dce4374a1a900d500dd606fd81bd4e40c74c10ca20cde0a6b059841e9c8f5f44ff9b3e8200219401a3e0408423602a3c2c5410051ffe1d020e068744508521d194dec8747d1f3c0b2e390b040147ff82cb838fc1cef47439cd983ff03afc0eb40755075b81d881d8c87343a110b5e42ab2155514ee05b54d09a2e9c0ca20cde12ef1c1143282329d0ca20654066f1bfd83ff073510852085e0bb8a1941194e8651032a033780cea0ce70e73871f839c2840147ff8735c39b607fe07ff87200390a1ba9039801cc50a0a6cfa165c0ebf03ad01d541d6e073438790ebf03aa83adc0ec40ec6439a1bfb874383e78102e1bd40e55040147ff839bcdebc100111f48b5e4e338723114ee0a76055f815800ac20a9e02daa727d19bc8cdf4328832980ca0065a0332033981a2e0d1f034c01a78197e0669033b01a740d44040842bd012b0395c090742370211d122c162a0a3c8624450f826590992849804c3211880c2204884294818e80c5a861802fc05d48200223e916bc89774b30812b0174c04084cd6a19490caa8ca6032b019800d20068d046fa15e80914162616bc855448f482a38d0ac2cb8164c1d7a279a147a0ffc0fff03f924ea8397443bc8e6c3ffc374a1c820ffc0fff03b683dbc1f0e872849d5075a820022d790d028d074328832bc0ca00d26033905dc4d76425dd084271aa3570241e08f0848d38b308c627e10400447d2147938b08cde4338a19440cac065003320331c08109ab8089fa1238483c100111f4851e45af25fb812ee85b5425602a38174c143b0204215510ca08ca7453b015800ac20651032a066b50cea0666067382358130c0907450f84c9820021ff80ec40ec6459301d7914ec11c30e0d870c0081091e938030b5e42170221c09320554425e22a3819bc8cdf42daa1944194c05f20342019641a1e0d2f02e222ad8105c8aff159d0400469321a590ca20caf066f032b82ee20408424c84bc820025dc408108a8f0aab040045af221780aac8555453b8684d0ca20cde04bba2e9c108c654e0ca08ca74328819500cea0ce70dd11b3e83ff03ffc35ee8429042f05dc50ca08652432aa32b90ca20ca6032b032bc19bc0681034801a340d2c1bdd459703afc0eb40762076321c850e680755075b9b968200a3ffc37a61bbb473781db41ddc0816072324188de5c100516be8a6f074383dbc0f9c0f9e0de38eb782ae01ab01abe088e08a9054408d2a29d80a0a057a08af211a00b1485a4218307f14396a4ea875f41ff81ffe1bb2039001ca00e5c07300398a6898d9f41ff8374a1bad43f924ea875fc1ff837500f8707632141485a44ea80eb40762372d07fe03a824ea839a414790a020a0603ac23abd0930050d025ca12a0248c898602f9098f8dc922cb8164c11a60ebd0b5e49d50469514ee05b54d9f21404140c07584757a255c8f6c100111f4851e45af21ff81ffc0fff0d9806d500f220ecf070b01e550e488f2e479783c99092004e2064f82b982b121ae74340a34191a0e8651032b032bc0cc8066d034403498198e06720cc686b612e9c1a274246811e108f284690245012240810841504bb2257d174e05d20add051e43ff03ff81ffe04dc0d7b838981d1c077203e501f980fc20f7603f123f1c1cae87e4424801388193e1b234296012190d748d77435ea1a901a9e06aa06f301be80dd80dff23630887024c8490425e414791ffc1b2a426e06bdc34b81f8a0ffc0ffe07ff81e550e4885791e5d15470c6d0401428f21ff81ffc0fff022086b9509b81af7074701dc80f9407e603f083dd80fc48fc7072ba1f9135f09af907af21404334e16560533a28d8146e0f374d81a2c98341c3efe0c4a85ad42d7241791a9e06ec06fb843bc188e8c77359119f82cc31ad70ebb040045af22b982b121ae74340a341d0ca20caf0693019c82fdc0977425e216d50932425208009407244d07fe07ff03ffc0f220ecf03caa1c911e5c8f2f079322b982b121ad6075722cb89d54689d32d28d06432b0331cd5c457990be457e2091c45020da0299e21200b5f42ae10a08353035d8243418950b5086364c8d06e5847d26adc357009074333258900cc8866643288195019bc0694331b148e0a3d06614663a19440cac06500693019c4cc6c2d7d0c4a8b2e02d6a37391b9e86e84374a1a900d4c0d4f0354037580de20dfb0378037dc2c2286f508778311d35280c064cb3a175817f605be4309063685afa18950ab843ba080088fa4573056240a8812214340a1a091a0e86510653032bc0cc80ce60677034980cec06720483a667c08880408429e066900932176f42f919398200a10c810dc209a091c11e60d48355e0ddc47360c4a855c0368037181bcc0a6745a3a18f83034351d0d480de6084813c582002168008ba04764244211b0110c1022227e10220ffc0fff0d2b81cc50ae8395e0ffc057902ba87e483ff03ffc1c8e85791e2f07fe07ff81fc50af21cb60ffc0fff042f0562432d2868146832341d0ca206560657819740d100d26069b8331c0ce4198d0cb98225815ae856d42a28bf682820786847d214790ca08ca74328819500cc206660483a123808b823ba0a0805050ead0ae633a50fff02828721829e0221c08bc049d0477a20b9244e198a16bc8650465721944195e0cde034b050ec2fdc16d6165c1c8608008b5e432803498248e102214ec1a09445f0221c0932484a2332680a11de98e70ce30625431b24705243837fa08008b5e48f499fd85930669c2d6c470c287617ee213b085e0b32233790ce28651032b019400cc80cc72e9d04c142602251c128c40ce1bf68dfe43520353c0d800d4e037611488533a1a9036842cb876342f3cca941858587c1a900d500d4706eb036188a4412882df437ed1bfc86a406a781b000df406ec0623266c8623c100111f4851e442f027f82b1219694340a1a091a0c8d074328832980cac0caf0332019b01a1e0cc7033906658483c31dc623c117423cc18951bac86ec43520353c0da00dfe0533a18f031b42d7d098284c042ec82e582df419490caa8ca6032b01a400d1a5c661b9c86e84b2986e982fc812a809a884ba424c84c285af212a4089204ba44d3a1359098485f9024d05b58247011e108f288b7022e0243c121c04084210998582002147916bc95130a1d826dc32d6102208d810220a3c8b5e44bba25d909b8093f453b82e18567c357d0d628d6643520353c0d540dd606fd837dc0dec46c60800851e42a302b5d107e083e04bba293c23c412f1093816d62446645e27921a0a16be86254323017585ffc1001080404990c8ba474025e410011a4c86964328832bc0d020cae02042488c0a8c19380ead19200b6b07fe02f481fc8328465220c7418b60c4a855c031f0bee83ff03ff8c9341ff8328a85e91fed191816bf14020911191786eb21bb10d480d4f0368035dc1bfc1013098604868c26051e8a0105558312a16700b3a16b20ffc0579057787dd8337033bc12bc135a0a8a05f9091c8552883005be83ff03ff81fdc10f81fdf05e91fdf0625451b813d40c6c8c2709db0d26434b21944195e068106571917835306fe8c73040185e385be820021021280455d61ffc05040c8703d3d0bd2626620c41b0209ca05e90c8426378c61c331d0cac341a315898f40533a114816be86254c7d21a900d800de6037d013050b920b9631d30d470c7101005098284c04252113285afa18950da48da64c31a353c0d5005c905cb037dc0dea160b0c430651241f0656198f0826444fa1a950d4c357a0d8286a603670514823684f48251017d4319a04c1436021b050d8486a403530353c1b0e0d8e037a0301d0bfc04c4022884d0845304f211a8e8d4e43520353c0d8c0de60362058702684630525244f2208028b5f4830a1a900d8006d006f30130509808a674250840cc09980c0742ff02fdc109c05be425aa375d0d4c35fe08028b5f4c3a8626c279004c04c4f21a900d5c0dd60c3da16f9081204b1113f06cd036801450533c2d7d0ab8617216be855c0c350623127908d474354a1a900d540ddf06f301bb830ce615630ce040145afa157030ea04c142602251830f686a406ef8379817dc0c0745fb816f9109c463e08028b5f46a383758104c89670b7d0b5f42ae01b010d8286c2435201a981a9e0dd6037801bd0c2ac14480940186314cf0947083101b0008a413060da086d243520353c1a8e06c209e404c186a3a1aa50d4806aa06ef837980ddc0bee02df22fdc603c2d7d0df4979b435202fdc1bac16fa132c84ca44db098685af21ff80b6a85de46932194434cc3ff82ed807b1451b860f00a020c372c650ffe0280830dc2f26182b442f05dc50ec0865042ca019440a8807e84340829d82d668bb72237051e45af22d7d0c488ffe0c06a27f813f6076042ca015100fd08a76055321a050d0486510653034980d3c0cbf068f034bc0c5a8b3f0830016f90b9a05b542ee17c5831225ef02eea957e0ac48139429ba8681434121944194c0d26034f032fc1a3c0d2f0316a57f816bc8ffe0bed85fac0b6a97ee03caa144814ce86d246a781b841bee599a0a3c84dc024d04bc85afa3ff80ab805cd0a1d816f90f3a8dd642ff01a900da00ddf06f30299d180e851217dd0b5e45afa3ff80ab8047202ca015100fd08a76059f85f140b6a85cd0a1d816f90f3a8dd642ff01a902d2e0ddf06f317948200223e90be2060c0889217110b0484140487046185af23ff8176c05dc05db816d51a4c8651033085eb41e9e974103b021650bcf429d8bb7c2d7d2f400621437d237dd0d480d4f06eb01b480b7c8a6745fb81448bcdc3ff80c2c07e8453b01510bb7c15701bec8df743530353c0de006f405f70c07828f22d791ffc0b7e02f205e080ec089fe042f05db81e9e969945db816d51a4c97414328866187ff016500a8807e8453b05dbd176e16b34340a19440ca017710bb7014791ffc0f4f44fd96998200210b8851447745af418542bf218860a3c8b5e47ff013f02e2c8bb602ee02edc0b6a8d264693a1a510d2a86964328832980ca806560657819840d020690033301a34195c174e03b025cf50b2805442e7508fa428f221782e900907423513cc820021479091c0478423ca235c116e10220a3c94c442470117023cc14142e6290622e73119a22370b5f4312a37980df40c464623a1918171e301e2c3417180b96042142d7e5c9616be8d474354a1a900d5406fa03771613847ba418508d006a406f701be8188c8c474617830b915ee054402bd0b178312a323cb19410010a3c8ffe0b4281d812d60842902170215c0810865043292329d0caa8cae4328832980ca806560657833780d020d2e0677833e819ce0d3f033d01a580a0a16b30b6e83d3d2dd48515028e01e75136e04a8025ca4a1d093005f9026104d48830a1a900d9a06d006f301be814ce85144243235dd2b660d4f0376160e85af23ff809ca09c60b6622df80c2a05e402daa311d0a8a0dfa42a921aa814ec06b909b287e887ff05afd0a2a051c03cea12a009e28468047ba1ad92c3486a406eb10ef82ae0596c20c286a406ef85ae117dc588e080286b6023e223dd118e4b921ffc059408cd11a587ff055f82cc2166403caa1e750a3805fe028285a650a240a674368236990d4806a806eb01bd421de0c0742fa858b90b285a5e1ffc15db1e9f040142ae0144814ce86d04368a1a900d4c0d4706ab01b54210a0540022682099088c04a50463841d85afa3ff808e4085e0abf059840f2a96634503014482cc8079d428e017f814ce86d04369236990d480d4f0354037580dc20df7037a843bc180e85f50b17216f9186c0621430b0b2f8afe051e87ff054347a7c147909b804bc44bba12680932491a0a2458ba14ce959b2c230454420c099e836821b491b4c86a406a781aa01bac0dfb06fb81bd48d8c1134413414790c488661066f01a8412ee89764527814a00a400a47023aa18e809cc062d495684f186a781bb0877c56242044189520c286a406e7016b5191c105f2c230625432510a6883106d085afa281814ce86d0436921a901a9e0dd60b08a30d82df41950653c351d0d5286a40355037980df406ee2c1d0c0742ff04c485afa1ad90d7286a40355037581bf405be461b0c468376037dc21de311a0c4a90ef062321918603c2d7d0c4a848646bba353c0dd810ef062321918186c119b180f04a6133f106021df08cf08f909b7025409778623a418837d4147916bc850d026e0126029ac95e64920a19c9110e0ac60657857941a0e05b542a29049849b014f041744a8828f410011a4c86964328832bc0d020cae0824a15182044147031b43ff82a1a0760448f055e10ae4057602bc01f891f6c957e0a6b01e552b1214dd4340a1a090ca20ca6069301a781a5e15ad03cea11442b68064e0830056a5144e10620312a3798090c86bd4355037fc0c6c85fe2b15048646bba1af51a9e06aa0376037fcacd41479136e04bc449b11998ad3a4188363414791ffc04d24268a24bc097889b703cea41881bcc09ae0830158a86a786d285af22d7d0c48862542f8017d40bec05be431b217340c8005b54316a24dc14ee060d0b8910ef180f0b5e4328232b90ca20caf034081a580aac8555453b815142dac33790ce486510657819401a0e53762a8a14cc4a909574829e05568200a157020c286a403560357c0d8c06cd06f30115120bc8d4f06a701bb02a900486435e21af50d5006aa0362837fc2aa48409022682239098810ef05afa1895234606064945817d890bc100108028ffe041325444104e0795420425359222619422306404e1bfe86aa0d7b041e0a908147916bc862447ff041850d480d5f022a2110820bc8d4f06a7054440f2a850d026e0126029ac8cde466fa49050ca20ca60254833b81a4c069e033b05481132c8be602f9018b50bf016d6252442160a3c86244830a1a901abe045444478110824828996426b22f980a3218b60a3c89b723210401441324214088c11520800851e45af23ff829a6850e022e0123808f2866143312331d0ca20ca6032b019401a4c0659067b819c41a0c14d603caa5374299894e402042107820c0146102daa1734287604ac03cea25d917fc092f0a5901f89280e3eda16bc89360a460221809d485b545c3882e820023ff80ae4057602bc01f89252e3eda0a3c84dc024c04bc87ff050482870147c03caa5310299010600327043bc20c6181616bc94c002daa4180a30c23e90a3c86944a33147587ff017342876079d45ff01f892938841e0256025d9125e14b30a310fb688300100516be85be4826017d42946844604132351d1a9c86a406a7837981bfc10130c0d10630303214b8202684d246fda1a9036343ff828b00fb6424321ae91aee86bd43520353c0d540de60376037fc2098518e091a08d608f1051e449b011780978897645278291c12ae04794330a19890ca20ca6033c033dc138e273a0a3c8cde4338a50510ca20656022f13f38200214791a4c8694434b219440ca80caf033081998195c101742042123408bc11e6284c8654024691d8880993ff8573142a828f22d7d1ffc0b7e049b816f909788bfa04db879d8200214791ffc14444328819400cc80408480ba117827f6848d0573011e50fc48cc745ff019580f3a867128770ffe066f01a042876079d45ff01f8915cc05450aab051e44db812a84bbc10011ffc057202bb015e00fc48fb64a1504fec283c840842a28194120ee15560a3c92234340a502c683434990d288651032a019840ccc047842349017820022d7927f604084328232b90ca20caf034081a5894a4100127b4147a0a3c84dc024c0501909788cde4338a19440cac0664066393ce85731223828f2143409b8049827df0400442b010b420441895246005fe0c6d10c516bf051e422f014f00aac86814683219440cac066406638405d091a11e60800851e425e2337919be86714328832980cac06500332019e019ee0cc702042405d08bc048d04e7211d508d4271e19bc86714328819580ca00664066393cf857b0b0f8200a10c4086c209a0810901742348123423c413a90cc48ca619ef04014218010d44134351d1a9c86a943520353c0d5406fa06ff01bb88d8c3ffc196e0d0e02228acf8312a4ec90b38074a02d7214149b244d99080288af022c03a782756050511ed12c30c4b040149b384e11115e0458022c81210090a0e9e020601cf90a0008f6435b235bd0d480d4f03570365c1bf606d2037401bd00b5a85ae49c58189509f28a674647031f831b418950c940a36031b2227d0c7a05700c0904014312a4db026cc8509028501eb10a000a67436821b491b4c86a406a781aa01a8e0d6f03590421408a8847c447ba106808e0209a0c4a859c03d8216b90a004d9213bc4cca0a0a4d6608ca11f208028dce437421ba50d480d4f03540351c1ade06b2084292e889490421485a418d918fc299e0802862544578116008b20484024283a780e788502047b21ad91adc8d6f435201a981a9e06e406fd836580de006d2037401bd00b5a85ae499a818d90c940b4f0533a14488ebc189518fc0c7709db04014990222bc08b00484024283a780a0a08f6435b235bd0d7286a406a781aa81bac0dfb037a11b28312a4c25210a8d4746a721aa50d480d4f035501b401b9c0de6037d037f80ddc05ad4848016740a0a11b14312a14240a14299e08028625497c214240a1405050533a1b491b4c8d4f0354035bc0d64047c447ba11510834434a080286254282846b8090c859c02d7237390dd086e943520353c0d500d4706b781ac808f888f7422a21068084c209a0872480a080288af022c012101d3c040c039ca281c08721128023e21ad91adc8d6f435c21a900d4c0d4f035401ab81bac0dfb036701b481b0c10f808d18473414ce84c044d7889f835b235bd0d480d4f06fd81ba00de810820b5b0b5f42ae016b91b9e86a6036a836fc161c858642e505428200a219810de209a0c90181619f48ca61a7d051e45afa18150c0c8bfa02f8016f925160790428681370093004bc466f2337d0ca20ca60673019d8130c263e0aac9223029e040882ab229dc2dac417c6a741b601b9c0de60557a16b9160e435a16be85f5030322e384cfc2d790ca08cae4328832bc19bc0696025ca24dc2dac10050d74925a435201b60869c406034a412190d7486a406e70379824d216b6109e209a0c4a8d77435ea353c0d5406ec06ff8413092dc1895090c8d7646bba1af50d4c0d4f035501b940dd80dff082601815239a40d220ea181a080286ba46bba1a901a9e0d5f036c0353808a8855a441b8826849b85c484ab0215c0a8c12234423a1a050ca2196a0a9016d608008b5e44ab0255c84ec19443284337919be86510653033980cec426624701022110c20ba20f015ba11f489360916210b8110c09764483a474466f42d7d0c0a860645fd10f2849b014f0085c09764908082e865306598204214f0085c155a10ae05460aab0400457301510234a91ce0aab0d4f0dd906054303217d80bea063645fb85be82540145826b4444c33e420b9097891b30cb30664120f0dcf437421ba50d4c0d4f035401b540db406b2037a843502ad41a906a3c18951ffe0509028503e380e508f0645038299d0da091750da504ad09e90d4f0de906ba46bba1a901a9e06c006a701bb021f04522093012e60ae0181612ac08de108f0400466f219c90ca20caf03280341c23861022140e4626119e11ea0802844d2157111b42daa1a050ca2349a0ca80666120f0b5f4312a15700b50862e032410a0832886648339232bc683c14f085142d7d0c4a86064302a17f017f643ce2368337e085c09360230082e842b82a3c2aa42d7d0c4a90f80303218150bf805be42fa017240c6c84c146fda1a903604329833b4329866fc37e821de0606487a86058200a1ae90d480d5f035b0115111ee842623010a760573015102a942d7d0c4a86064302a18f80c6c851445fb817d42df429d83f4410010d028d074328832bc0ca0067202042215c095225de0ddc8826435506a986afa45708bbc418c848445e00ffc0ffe07f703fbd22e2121a1bfe86aa035e84868200a1ae91aee86a406a781ad81a9c113308f9116d22bf0d5f4358a1a901a9e0dd60361114b86bba44f51a9e06ec21f10401424321ae91aee86a406a78357c0d6c0d4e022a21098104c841a0597047c8597023dd20c41ada2130404e11f486504653a19440ca8068e0333016090b40241e0802855c0260213050c0c8bee42509132887c013012088130608028b5f42602130512cc04b202df21290413422dc23cc215808d811e20d748d7743520353c1abe06c006a701301209013060ca81a520834209a109c209a12cc16fa0ffc112c42700138878bc1ff81ffe073142708e478200a1bd11a9e0d6f023d222bc0882418e0c0c860542f802fbc0aca856e156d040045af21549154c85dc02170215c84ec43e422a4194466f42b3d0aa48d0f4653068282cb02abd20c41b620c4a855c087c81151090c86ba46bb21a900d4c06ac036801b940b5086480325022390c0884ce14cf10621abf0b5f42f1017982df42d7d21d818960c6c85f40b7d063643248a6788700b5f863b02e3c5f7443980b7c85d605fb8188518ec18da16be862545c7817d00c4286460c6d05e420e9040145afa18150ab08bae0427820990a9a90a10d4b0d5f036a0433022a4213c2acc1005084c0471441321ad50d4c1a9608028b5f42ae020dc150c85c802e3060682ad215650b900bae0b7d040145afa3ff80a7007d0485c01f2114ec10a71f2f05960557a16b521481b6a20c4040146af81ad808a8847c447ba1068084c04864413235dd1a9e353a164e05ad48310dce86a786e883288675842b840883530dae8302218150b8a2fba081085b54657232bc34b426184c741a906fdc18950ab8062e168f04ac081108fa43e003f78483c2d7d0c4a8bde05ef860486e30b47847d21ff81f0c07f1120f0de6435206ba8200a217c0868209a0b5c86064302a18f40c9018da0c94299e0934263e11f487b603e70907834421944340c151056bc18f431b417802df4189508a8888f02210121915ae86bd434421aa80ca20dff0687018d90acc864802f8060486f321a900d74121a0dd88d4f06bb8486853b8151411f48b5e482a8241d0fdc0fe60b6b0b5e47bf81f102dac23e90f8a0fe7120f08fa43dd01f80483c2d7d0bca05e10b7d0ae6154f0401422a22138106c209a08028b5f46a383758206c0826441b0129008a885be46b322ebc0d5406f60c0b084e08030570032405a88200a2d7d096409660413216f90d5286aa0ddd04014368236990d4806a806a381ac808a8844d022308268200223e90ffc0f8607d381fc4081089074653a1950333423e91ffc07be03f609078312a1ff81ffc100807f703fbd0ff20f7e03f6832580c9818da0c4a87fe064b81934193e0ffb07c381fc81fec18da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13646 17741 == neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13646 17741 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [1, 2] (by decide)), ⟨(m.upC 0 0 [1, 4] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 16] (by decide)), (m.upC 0 1 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.sepC 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 1 1 [0, 3, 17] (by decide)), (m.upC 1 1 [0, 3, 33] (by decide))⟩, ⟨(m.upC 1 1 [0, 5, 9] (by decide)), ⟨(m.upC 1 1 [0, 5, 17] (by decide)), (m.upC 1 1 [0, 5, 33] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 1 [0, 9, 17] (by decide)), (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))⟩, ⟨(m.sepC 2 (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 10, 34] (by decide)), ⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.sepC 3 (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 19] (by decide)), ⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [1, 7, 35] (by decide)), ⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [1, 11, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 35] (by decide)), ⟨(m.upC 3 1 [7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 4 0 [0, 12, 36] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 1, 21] (by decide)), ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), (m.upC 6 1 [7, 2, 22] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 38] (by decide)), ⟨(m.upC 6 1 [7, 22, 38] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 7 1 [6, 5, 3] (by decide)), (m.upC 7 1 [6, 5, 39] (by decide))⟩, ⟨(m.upC 7 1 [6, 3, 39] (by decide)), ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 9 0 [1, 25, 41] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 1, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 1, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [2, 26, 42] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 1 [11, 2, 26] (by decide)), (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))⟩, ⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 15] (by decide)), (m.upC 11 0 [10, 9, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)), ⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩⟩, ⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [14, 28] (by decide)), (m.upC 12 0 [14, 44] (by decide))⟩, ⟨(m.upC 12 0 [4, 28] (by decide)), ⟨(m.upC 12 0 [4, 44] (by decide)), (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩, ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), ⟨(m.upC 16 0 [18, 0, 48] (by decide)), (m.upC 16 0 [20, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 1 [17, 0, 48] (by decide)), (m.upC 16 1 [18, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [20, 0, 48] (by decide)), ⟨(m.upC 16 1 [24, 0, 48] (by decide)), (m.sepC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 21, 25] (by decide)), (m.upC 17 0 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 1] (by decide)), (m.upC 17 0 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [21, 25, 1] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [17, 5, 53] (by decide))⟩, ⟨(m.upC 21 1 [29, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), ⟨(m.sepC 22 (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.upC 22 1 [20, 6, 54] (by decide)), (m.upC 22 1 [18, 30, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [22, 31, 55] (by decide)), ⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [31, 7, 55] (by decide)), ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), ⟨(m.upC 25 1 [29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), ⟨(m.sepC 26 (by decide)), (m.upC 26 0 [24, 18, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 58] (by decide)), ⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 31, 19] (by decide)), ⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩⟩, ⟨(m.upC 27 0 [25, 31, 11] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 11] (by decide)), ⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩, ⟨(m.sepC 28 (by decide)), ⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [24, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), ⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 29 0 [31, 21, 61] (by decide)), (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 21] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 22] (by decide)), ⟨(m.upC 30 0 [31, 26, 14] (by decide)), (m.upC 30 0 [31, 26, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩, ⟨(m.upC 30 0 [31, 14, 62] (by decide)), ⟨(m.upC 30 1 [31, 26, 22] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.pinC 31 0 (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 15] (by decide))⟩, ⟨(m.upC 31 0 [30, 63] (by decide)), ⟨(m.upC 31 0 [29, 27] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩, ⟨(m.upC 31 0 [27, 23] (by decide)), ⟨(m.upC 31 0 [27, 15] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 63] (by decide)), (m.upC 31 0 [15, 63] (by decide))⟩, ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 1 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.upC 33 0 [37, 41, 1] (by decide))⟩, ⟨(m.upC 33 0 [37, 49, 1] (by decide)), ⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.upC 33 1 [35, 41, 1] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), ⟨(m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 42, 2] (by decide)), ⟨(m.upC 34 0 [42, 50, 2] (by decide)), (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))⟩, ⟨(m.sepC 35 (by decide)), ⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 35 0 [33, 51, 3] (by decide)), (m.upC 35 0 [39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 5] (by decide)), ⟨(m.upC 37 0 [36, 45, 5] (by decide)), (m.upC 37 0 [39, 33, 45] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 37 0 [39, 33, 53] (by decide)), (m.upC 37 0 [39, 33, 5] (by decide))⟩, ⟨(m.upC 37 0 [39, 45, 5] (by decide)), ⟨(m.upC 37 0 [33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.upC 38 1 [34, 46, 6] (by decide)), (m.upC 38 1 [34, 54, 6] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 38 1 [46, 54, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.sepC 39 (by decide)), ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [40, 45, 57] (by decide)), ⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩⟩, ⟨(m.upC 41 0 [40, 33, 9] (by decide)), ⟨(m.upC 41 0 [40, 57, 9] (by decide)), (m.upC 41 0 [45, 57, 9] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [45, 33, 57] (by decide)), (m.upC 41 1 [45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 0 [40, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))⟩, ⟨(m.sepC 43 (by decide)), ⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 43 0 [42, 35, 11] (by decide)), (m.upC 43 0 [41, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 59] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 59, 11] (by decide)), (m.upC 43 1 [47, 35, 59] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [40, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 45 0 [41, 37, 13] (by decide)), (m.upC 45 0 [37, 61, 13] (by decide))⟩, ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), ⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 14] (by decide)), ⟨(m.upC 46 0 [42, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 43] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 17] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 33] (by decide)), ⟨(m.upC 49 1 [48, 57, 17] (by decide)), (m.upC 49 1 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), (m.sepC 50 (by decide))⟩, ⟨(m.upC 50 0 [51, 48, 54] (by decide)), ⟨(m.upC 50 0 [51, 48, 58] (by decide)), (m.upC 50 0 [51, 48, 34] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩, ⟨(m.upC 50 0 [48, 54, 18] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))⟩, ⟨(m.lowC 51 0 [50, 49, 55, 59, 19] (by decide)), ⟨(m.lowC 51 0 [50, 55, 59, 35, 19] (by decide)), (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [50, 59, 35] (by decide)), (m.upC 51 1 [50, 59, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 35] (by decide)), (m.upC 51 1 [49, 59, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [55, 59, 35] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 61, 37] (by decide))⟩, ⟨(m.upC 53 0 [49, 37, 21] (by decide)), ⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 0 [50, 62, 22] (by decide)), (m.upC 54 0 [50, 38, 22] (by decide))⟩, ⟨(m.upC 54 0 [62, 38, 22] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩, ⟨(m.upC 55 1 [51, 39, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [61, 49, 41] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 41, 25] (by decide)), ⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)), (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 41] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 49, 41] (by decide)), (m.upC 57 1 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [62, 50, 42] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 0 [50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 62, 50] (by decide)), (m.upC 58 1 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [59, 50, 26] (by decide)), (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 52] (by decide)), ⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 52] (by decide)), ⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [52, 44] (by decide)), (m.upC 60 1 [52, 28] (by decide))⟩, ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.upC 61 0 [60, 57, 29] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 54] (by decide)), ⟨(m.upC 62 1 [60, 58, 46] (by decide)), (m.upC 62 1 [60, 58, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [59, 55, 31] (by decide)), ⟨(m.upC 63 1 [59, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩, ⟨(m.bitC 0 0 1 (by decide)), ⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩, ⟨(m.conC 3 (by decide)), ⟨(m.bitC 0 0 4 (by decide)), (m.conC 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩, ⟨(m.bitC 2 0 0 (by decide)), ⟨(m.bitC 2 0 1 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 10 0 1 (by decide)), (m.bitC 11 0 0 (by decide))⟩, ⟨(m.bitC 11 0 1 (by decide)), ⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩, ⟨(m.bitC 12 0 2 (by decide)), ⟨(m.bitC 12 0 3 (by decide)), (m.bitC 12 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩, ⟨(m.bitC 14 0 0 (by decide)), ⟨(m.bitC 14 0 1 (by decide)), (m.bitC 17 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 17 0 1 (by decide)), (m.bitC 18 0 0 (by decide))⟩, ⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩, ⟨(m.bitC 19 0 4 (by decide)), ⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩, ⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 29 0 1 (by decide))⟩⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 0 (by decide)), (m.bitC 33 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 34 0 0 (by decide)), (m.bitC 35 0 0 (by decide))⟩, ⟨(m.bitC 35 0 1 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩, ⟨(m.bitC 36 0 3 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 42 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 50 0 0 (by decide)), (m.bitC 51 0 0 (by decide))⟩, ⟨(m.bitC 51 0 3 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 60 0 0 (by decide)), ⟨(m.bitC 60 0 1 (by decide)), (m.bitC 60 0 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 1 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩, ⟨(m.bitC 6 1 0 (by decide)), ⟨(m.bitC 6 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 11 1 4 (by decide))⟩, ⟨(m.bitC 12 1 0 (by decide)), ⟨(m.bitC 12 1 1 (by decide)), (m.bitC 12 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 1 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 20 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩, ⟨(m.bitC 21 1 0 (by decide)), ⟨(m.bitC 21 1 1 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 25 1 0 (by decide)), ⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 29 1 1 (by decide)), ⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), ⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 2 (by decide))⟩, ⟨(m.bitC 43 1 3 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), (m.bitC 46 1 1 (by decide))⟩, ⟨(m.bitC 46 1 2 (by decide)), ⟨(m.bitC 47 1 0 (by decide)), (m.bitC 47 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩, ⟨(m.bitC 47 1 4 (by decide)), ⟨(m.bitC 48 1 0 (by decide)), (m.bitC 48 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 3 (by decide))⟩, ⟨(m.bitC 48 1 4 (by decide)), ⟨(m.bitC 49 1 1 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 59 1 0 (by decide)), ⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 61 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 11 0 (by decide)), (m.pairC 4 0 16 0 (by decide))⟩, ⟨(m.pairC 4 0 16 1 (by decide)), ⟨(m.pairC 4 1 16 0 (by decide)), (m.pairC 4 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩, ⟨(m.pairC 4 0 21 0 (by decide)), ⟨(m.pairC 4 1 21 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 0 38 0 (by decide)), ⟨(m.pairC 4 1 38 0 (by decide)), (m.pairC 4 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 1 44 1 (by decide))⟩, ⟨(m.pairC 4 0 47 0 (by decide)), ⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 52 1 (by decide)), (m.pairC 4 1 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 1 (by decide)), ⟨(m.pairC 4 0 55 0 (by decide)), (m.pairC 4 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 56 0 (by decide)), (m.pairC 4 0 56 1 (by decide))⟩, ⟨(m.pairC 4 1 56 0 (by decide)), ⟨(m.pairC 4 1 56 1 (by decide)), (m.pairC 7 0 8 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 8 1 (by decide)), (m.pairC 7 0 11 0 (by decide))⟩, ⟨(m.pairC 7 0 16 0 (by decide)), ⟨(m.pairC 7 0 16 1 (by decide)), (m.pairC 7 0 19 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 21 0 (by decide)), (m.pairC 7 0 22 0 (by decide))⟩, ⟨(m.pairC 7 0 25 0 (by decide)), ⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩, ⟨(m.pairC 7 0 32 1 (by decide)), ⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), (m.pairC 8 0 26 0 (by decide))⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 1 (by decide)), (m.pairC 8 1 28 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩, ⟨(m.pairC 8 0 32 1 (by decide)), ⟨(m.pairC 8 1 32 0 (by decide)), (m.pairC 8 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩, ⟨(m.pairC 8 0 38 0 (by decide)), ⟨(m.pairC 8 1 38 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩, ⟨(m.pairC 8 1 44 1 (by decide)), ⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 1 26 0 (by decide)), ⟨(m.pairC 16 0 28 0 (by decide)), (m.pairC 16 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 41 0 (by decide)), (m.pairC 16 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 1 (by decide))⟩, ⟨(m.pairC 16 1 52 0 (by decide)), ⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩, ⟨(m.pairC 21 0 35 0 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 44 1 (by decide)), (m.pairC 21 0 47 0 (by decide))⟩, ⟨(m.pairC 21 0 52 0 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩, ⟨(m.pairC 22 0 32 1 (by decide)), ⟨(m.pairC 22 0 35 0 (by decide)), (m.pairC 22 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 56 1 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 0 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 28 1 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩, ⟨(m.pairC 26 0 35 0 (by decide)), ⟨(m.pairC 26 0 38 0 (by decide)), (m.pairC 26 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩, ⟨(m.pairC 26 0 52 0 (by decide)), ⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩, ⟨(m.pairC 28 0 32 1 (by decide)), ⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩, ⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 47 0 (by decide)), ⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩, ⟨(m.pairC 28 1 52 1 (by decide)), ⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩, ⟨(m.pairC 28 1 56 0 (by decide)), ⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩, ⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 44 0 (by decide)), (m.pairC 32 0 44 1 (by decide))⟩, ⟨(m.pairC 32 1 44 0 (by decide)), ⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 47 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩, ⟨(m.pairC 32 1 52 0 (by decide)), ⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩, ⟨(m.pairC 32 1 56 0 (by decide)), ⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩, ⟨(m.pairC 35 0 56 0 (by decide)), ⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩, ⟨(m.pairC 38 0 47 0 (by decide)), ⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩, ⟨(m.pairC 38 0 56 1 (by decide)), ⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩, ⟨(m.pairC 41 0 55 0 (by decide)), ⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124)) (b38 : f 38 = true) (b43 : f 43 = true) (b60 : f 60 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b78 : f 78 = false) (b79 : f 79 = false) (b96 : f 96 = true) (b107 : f 107 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [77, 87, 120, 143, 155, 156, 158, 193, 214, 249] := by
    by_contra hno
    have : (neg 38 ||| neg 43 ||| pos 60 ||| neg 71 ||| neg 77 ||| pos 78 ||| pos 79 ||| neg 96 ||| pos 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 158/2=79 by decide, show 158%2=0 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 249/2=124 by decide, show 249%2=1 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = false := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b78 : assign p 78 = false := by
    rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b79 : assign p 79 = false := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (14, false, false) (by decide)).mp ⟨i, (coord (q i) 14 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b124 : assign p 124 = true := by
    rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b38 b43 b60 b71 b77 b78 b79 b96 b107 b124
