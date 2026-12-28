import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))))) (.fork (.fork (.fork (leaf 7147429601283) (leaf 11545476112387)) (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 108311090339971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 21441080778755)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355)))) (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 22541666230281)))))) (.fork (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926082057)) (.fork (leaf 79791760605864921497911300) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 110512261111943) (leaf 92918464454789)) (.fork (leaf 110510650499205) (.fork (leaf 110512261111941) (leaf 110512261177481))))) (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 42333143965709)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 112711552966797)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))) (.fork (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (leaf 43432789811215) (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)))))) (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044590043146)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113811198828687) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 88520417992841)))) (.fork (.fork (leaf 114908697043081) (.fork (leaf 114910844559497) (leaf 120900256599719085723467916))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47832447049751)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 18143619768341) (.fork (leaf 13745439023113) (leaf 31337759301653))))) (.fork (.fork (.fork (leaf 18143619768329) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10671579283) (leaf 10403078283))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 33537051025429))) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))))) (.fork (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 87421577519247) (.fork (leaf 122606218076303) (leaf 122608365592731))) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342749201) (leaf 35736342732825)) (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 106113677910161)))) (.fork (.fork (leaf 123708011454623) (leaf 106113677893777)) (.fork (leaf 123708011454621) (.fork (leaf 123708011454609) (leaf 1335331))))) (.fork (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563)))) (.fork (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (leaf 1351717) (.fork (leaf 55528088969221) (leaf 55528894275589)))))) (.fork (.fork (.fork (.fork (leaf 88253503491431971867082756) (leaf 88255274414894044227608610)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125906229436549) (.fork (leaf 30239724216359) (leaf 30239724199943))))) (.fork (.fork (.fork (leaf 56628540203047) (leaf 56628003266567)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 127005338443943))) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127550160291368085226799238)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 101716168335497)))) (.fork (.fork (leaf 128104447402121) (leaf 128104447385737)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647))) (.fork (leaf 61027123585063) (.fork (leaf 61027123585039) (leaf 91276186993368266130636814)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027)))) (.fork (.fork (leaf 131404458746023) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646))))) (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 106114751783081) (leaf 106114751783057))) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191)))) (.fork (.fork (leaf 65425170161687) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 135802505322647)))) (.fork (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529))) (.fork (leaf 106115288703145) (.fork (leaf 136902151184553) (leaf 1531963)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))))) (.fork (.fork (.fork (leaf 12953575601) (leaf 12953575585)) (.fork (leaf 17248559295) (.fork (leaf 17248559293) (leaf 17248559289)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 46734412128261) (leaf 55531042021381)))) (.fork (.fork (leaf 125908377247941) (.fork (leaf 136616439954784637960077444) (leaf 136617030286623793684693124))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 127008023109831) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 44535120453701) (leaf 57729259987013))))) (.fork (.fork (.fork (leaf 57729259986953) (leaf 44535120437257)) (.fork (leaf 57729259970569) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 51132727140421)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 121509793849485)) (.fork (leaf 121509793800333) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 113813078204559) (leaf 131406606491851))) (.fork (leaf 122609439694991) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569)))) (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))))) (.fork (.fork (.fork (leaf 123709085573325) (leaf 114912858316945)) (.fork (leaf 123709085573321) (.fork (leaf 114912858284177) (leaf 123709085573265)))) (.fork (.fork (leaf 123709085556937) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 64327672045651) (leaf 51132995624981)) (.fork (leaf 46734814781461) (.fork (leaf 64327135158293) (leaf 51132995510293)))) (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))) (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 119311307415701) (.fork (leaf 1761367) (leaf 65427317907539)))) (.fork (.fork (leaf 47834326425623) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038389123694614) (leaf 135804653084887)) (.fork (leaf 135804250415303) (.fork (leaf 119311441649815) (leaf 135804250415255)))) (.fork (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602720521998090390) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))) (.fork (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))) (.fork (leaf 66526426767385) (.fork (leaf 123709622509769) (leaf 136904298930391)))))) (.fork (.fork (.fork (.fork (leaf 136904298930389) (leaf 136904298930377)) (.fork (leaf 142661511833270045606740120) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)))) (.fork (.fork (leaf 138003676356763) (leaf 138003407790235)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))))) (.fork (.fork (.fork (leaf 68725718556701) (leaf 68725718491165)) (.fork (leaf 105181121531399715726917660) (.fork (leaf 123709890928845) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 105785658228184424664186958) (.fork (leaf 105784551419033653416149022) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699514015) (.fork (leaf 123710025212121) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718396003))))) (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581))))) (.fork (.fork (.fork (leaf 57731139264549) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509)))))) (.fork (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 1892455) (leaf 65427989127267)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 127008828350631))))))) (.fork (.fork (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 136904835670185)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 68727060930637) (leaf 110016824868412175078228012))) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 140203773452463)) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)))) (.fork (.fork (leaf 1974385) (leaf 62129856946281)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084202577))))) (.fork (.fork (.fork (leaf 62129722695761) (leaf 70926084153425)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))))) (.fork (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 66528306045013))))) (.fork (.fork (.fork (leaf 66528306044981) (leaf 66528305913909)) (.fork (leaf 68727329300565) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 151125025727869210456785108) (leaf 2023543))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (leaf 136905641238745)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 122)) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))))) (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221)))))) (.fork (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (leaf 69827243663455)) (.fork (leaf 69827243663423) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))))) (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))) (.fork (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141304224751809) (leaf 141304224555201)) (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4227337))) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))))) (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))) (.fork (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4276551)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4292941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4292945)) (.fork (leaf 4342097) (.fork (leaf 4211027) (leaf 4276563)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4276599) (leaf 4227449))) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424077)))))) (.fork (.fork (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4407719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))))) (.fork (.fork (.fork (leaf 4440493) (leaf 4489645)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4522419))) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))))) (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4407743) (leaf 4456895)))) (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4473289) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4424141)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4506061)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679)))) (.fork (.fork (leaf 4506063) (leaf 4538831)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424153)) (.fork (leaf 4456921) (.fork (leaf 4473305) (leaf 4424157)))) (.fork (.fork (leaf 4489693) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489))) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4522493) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 16643981323)) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))))) (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))) (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 100065759117336))))) (.fork (.fork (.fork (leaf 10201030680) (leaf 12550602776)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776)))) (.fork (.fork (leaf 112160387203096) (.fork (leaf 117657945423896) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))))) (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 1794083))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))) (.fork (.fork (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 12214296630)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 112162400469046) (leaf 117659958689846)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 16643981379)) (.fork (leaf 16644595832) (.fork (leaf 112163608428616) (leaf 117661166649416)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))))) (.fork (.fork (.fork (.fork (leaf 136352864600136) (leaf 117661435084876)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 13691084876)))) (.fork (.fork (leaf 15772254284) (leaf 13691150412)) (.fork (leaf 16309125196) (.fork (leaf 136353133035596) (leaf 14698594390))))) (.fork (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (leaf 1925339) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 1990763)) (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))))) (.fork (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 38656098346) (.fork (leaf 38924746820) (leaf 39193231434)))) (.fork (.fork (leaf 39327498320) (.fork (leaf 39461732434) (leaf 39730249820))) (.fork (leaf 39864483934) (.fork (leaf 39998783592) (leaf 40401535092)))))) (.fork (.fork (.fork (.fork (leaf 5538369) (leaf 5620389)) (.fork (leaf 46847615557) (.fork (leaf 5800635) (leaf 48324190793)))) (.fork (.fork (leaf 49129595467) (.fork (leaf 6079197) (leaf 49935000141))) (.fork (leaf 6161127) (.fork (leaf 6177513) (leaf 6243057))))) (.fork (.fork (.fork (leaf 51277341265) (leaf 6259443)) (.fork (leaf 6324987) (.fork (leaf 51948511827) (leaf 6341373)))) (.fork (.fork (leaf 52619682389) (.fork (leaf 6349397) (leaf 6505233))) (.fork (leaf 6587163) (.fork (leaf 6595163) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf30f1985ccc18360b4b06758304c164a0b530f414c4a63be20ac50fe28f0a43b1217890af88770411e60d330f594f0a619c632c90f4182e0c3c6a2dc90f1982b2c3bd60995063189f262bea16530f0a8304c11960d33050d4b7263be20ce30f7987d2c1ad60d090ffe82ec42ca61e1506318265451a21fea9964c23ac45930d330b2583212599308010ef885eb42dda09ab0ed585eac3c661733055987dcc2be60cb312b88ecc47a9309f10af88d5263e6234f106844e5263c6629498ef58be4262931f650ace826543c2a09f5047a82ac410d12a4985628291417fa38489e24cc80414461ee89a24c5eb454620ce29c24c5eb414b20a8b0b45878cc1a661f6b0ef5856ac3d063389853188e26193a16ec9ec4c5eb419c60c9d05a18304c53130ac5052282ff43d060a590fb589a263c660a8a9d44c308c61e12a898699822aa651317fd0f1a8760a791308010ef885eb44ae23b3104f8857c479e21e330fa5826ac183616ed108482fac2fd61feb069985ccc11660b1b05a58272c63e12109840085eb419c60c630531832742d3a0b43060982ff418461e83067585ccc3d961d9504ca878d41a421e149bf8c5eb419c61ef30af982fcc3c661733055987dac3bd61dab048d898c263e32bb1068482ec42b6215810ae08ebc63b2a09950f1a8785245e31f430b764f3c6100231b11a78c56c449e30cb10ac04e3c63e9228e09478c3484132930f18ba18304a41e338710afe8bdc619c61f73067985bcc3c66173305598306c19d6081b1138495c63be20ac5061487f241a112171867187bcc17e61e33055987dac3bd6091b1138c7a0c78e30c6305318208c48e3171306094e1c62f5a1f73142885eb42de6243105598327410360a6295d8c77c4158a0ce30ec482e24164a0a45060982d0c43c131b1840085eb43ee60acb0ef58318c14c630b10b998332c3b5616ed0b4e87654132a1e3510e84c2c63be20ac50af983424185227318f98857c2766308010ad085e842b0123318bd68338c2c660b330659878cc2e660ab30fb5877ac2c3617ab1318c298c2dda2a31864e82d0c44631e831e18c2ff418252c318f448a8841a2524318bd68338c3ee60cf30b79878cc2e660ab304d58306c19d6081b0b7687a0c14c60bfd12e8c2d0c182539d18fd68dc841006239090e8c34847da315f50f0a4bb463f5a0c5d1fa849b4610021ea10ed08560265a30ac50b1485cd410c209f10eca8e34615e628d184598272a61a316ed1068c7d0c14c53f518b2e8314a5ea30c010b01830d43da60aa104868345246a31f3106844f5462e6a08611ec88da443b29395185a585ccc2fd531518b9a8994242a30ae304e687e4c2da9365184d585bb24ca3234111608a70414e60d730f1982acc13560c1b0b758f88250a316ed0f19826aa40a31e831fc8c88442fd52f918ba18298a6f2308010599833cc2b021fb10f7848e462fba1ed29ec8c2b142c5208610b9a8334273230b8d06308318c1432170b045987faa6d231ecb0b99879ca75231e330ef54aa463c661f8a9948c2b8c12062f209e48c7df418a52c9185d68273458212491857185d6c19b60c9b0bcd855ec2b0e0c270ed282eb43b5a09cd11b048c4617e21dc91eb087694139a1f7b05d685e6c3f0d21118aca8f84619d617330f654d8463e422611845682f22742316ed04be82e0a64230a190f74488462e660cea9e08cec043d112c118f968344a68231def044882e3a70230bf105718236c16f60b870fe38b9843d121dad0ee4832b43b4a085306894b7863c9e089104af497862e221f110fc74a78613360b7b0ed2487863cfa1e929f70cc3843b492ee185f882b8c10b6165b064d8766c2eb60bc70bc387a241a260cad0ed64a3862e320a589870c7d141a2520e1860087eb414ca1e650ef785734175a34a1046a48d862da60d129eb0c2fc415c60cad0ee48344c3b4a0bc7064d855ea7cc30cad06894b986170e1fc71e0082eb274c31fad05238571c123a17630f6e8238a68c3099b0fdd4918617e20a5b046d888043ba120618b5c82eec3f760c9b04cd824ec57430cbb19d0c2264153123a18400877c4158a158106848788410520cd098d0c77c42f121f890f494ba8610020b210690856e275430ac50bc2833e4177122a18b30835842e812ca185b2879526943242104034928618220d089c50c34cc2d1608589850c76ac2e66161a9f90c326c2b0d2f218ac9833f26e431f2d0401830d276430b1306894ac862f5a0ce30b1988b043c6615bd0ede8c40272431fad0ece8217411c521218522821627c43248114104b8862f5a16ed0f0a8c2042b552a21846282f22644308011600877c27843080104d08bc02684317950b2a490862d361d869c10c226c2e8128218bd68338c4f821dbd1ae08f204182527c1856285eb419c609830ec1856f45b831dd306094d7062f5a0ce30ede8f102538308010ef882b144e82158104c88268419a2358105148342245830ac50bd68338c2c660b330659878cc2e660ab30fb58586c2f56264093a0c77c4174229811ac08342246830ac50bd68338c3de615f305f9878cc2e660ab30fb5876ac1236264192408304c3ba63c810ec18f1062bfa16ec9620c77c43ffe0a6f06844e106115a1e889420c5634116d3041974082c6240830d2d0ed64fe063b5a0bad1bc0c22b42b9a1e889dc0c2fc412520b290f4448e065d0208e29ec0c77c475020ce29ac0c2b1410521d9106684a606158a0a290ff082b427d033c010ed64ba063f5a16bd065e8247275031fe306844aa063be20ce30f048304a79030ac50ee9879f41705248185628574c17fa1d829840c34cc119520818b66822d417592f0185d0856026e0317750b608284276030c9b0bad4ac062dda15811180c5eac15660cb29680c25f414a9350184be85bb24a03171106a287a2252030c9b044d4c4063ed609829080c2b143e0a08f905924d806158a0ad90fcc4e806158a0a451900c2ff42cb1220184a887a227803340105714b006500215809a00c7f4c18660d129c00c77c450030b330b99857cc1a11) (ReplayFast.packedGroup 6 0x15c51c2485ff45b6a3d890531877ac17d61feb0f19834cc11661f4b05958272c132a1e1504fa823d25b6b0c1b050d878cc1a660acb0ef58232c7d6b09951f688318a6d6b0d3110a282b1419c60a8b0fa58306c7b120c13053182c4c3cfa0beb0bf587fac1a66173304598582c1656086b058d82d2c19d6170b04e58567465121e8304ca82ea43c2a16f50fda82ac44baa15c50fe28d8043d260b4d0ed3821a42fb20891054285da410ce15f9103085f0c118e0cc70b4d8266c150e164d173049756158a0ce304f8827d4629227e5060c85a4c17320b249d6accb545fb23848996ac338c17fa35c1166acc284182534d58545826ac6b820a58946ac2b142f5a1fff120a878cc16e60a8b0f9585aac135616ed1ae08bf6418b20a590bf585b7415ba08e90522857142e6609f10675829c465120a750496877d258ab1e330fb54d1563bd6081b0f1982acc3de616f31a8a4fe56100217ad134a85704482a1e330b1982a2c135615811ae085bb419d22195128a8b562432b1df10671830142c0a0858934ac77c419c638950602858142c1209e317828ace4770938959664857f47a2930958400877c42d0217d10fe8878242bae1fd7186c4cc563c661ef312b84f45642e22f711a8ac95c42be1251585b88e0543bd617eb0f1985ccc3de6395906758ae643d052a158bd685a74153a3c1585318fe44170534158f19890563bd6381586ba8298a502b08010562857c43de215c51bf2c28842cb127e58fa18979277cb17ad064a85a746b821d829ef2c5ec46bc92de584518318a6bcb1fb104514979614c60beb069982cac16e921e5840082b14124615f504f887bc42b8a09c119088d80279cb21450b194b3962f5a31650ad08ecc42c6609330659878cc1a660ab30fb5877ac10e6168b0bd58ca2418c61f910b768d70415ba0c5898b2c2b142f5a33251882857142f0a31a511e2834cc2b5616ed1ae08ee94132a0cdd0b6e87f9418c61deb0f1987ecc151628389dd2c2b2c13961e33045982dcc15e61feb04f88318c2c460a7098d2c20042f5a30a504ca82b2c13961e33045982a2c13560af30b768d70413e20ce9051083162614b08010bd6858541a4216ed04f8826ac564b1e330fb94cc9610020ac510e2857142f0a3c251b12826ac3c661f7305658a3c413e136258bd685bb46b8216150f418f84413293c258bd688f141a6615ab0b768d70445321e830f19833ac16e61733067987b2c2fd625c491e2c5dcc11e616cb05f58971613e209950631857d414e121c5840085eb45e0a1e330fb98342c15961f6b0ef588a64132a3289063185bb42b5617ab069982acc10e6090b0b45832cc510a2e210fc885604124615f50fcc87bc43dd209c1050c485163c663e458ef5883425c8b15a1102282a2c3d161e330b9982b2c3bd60c4b0af58265418c60a1517508228a408b288504ca8272c11661feb10684ee163eca08010bd68bc143c661f730fb5877ac45320b83053185bb4192a15ab0bd5834cc1566168b0659823942b020d750f788288412421f989442c20043c420b210fcc4fc162c4208589782c5eb43f660a8b04d585bb46b820a59042c833a415ba1f9106318fe44651131058bd68dfe43c6616330545826ac766230050b768d704132a085904e582b7411661feb06314c0162f5a16ed1ae085b7410b137f9840085eb415961f6b0ef58ca2418c60a63064e8b3e419ba16ed0ad585eac1a660ab30439832cc76621d9505818e1243c421f90967cc26542d2a15a11d9882c0c12660d33043985a2c3f220a5893bcc2d2c2e6617eb17c84cde6158a0a4505fe87a0c3ed60aeb0f19822cc3de6174b12b882c925cf30ce30f858322c3c6608b30fb58786c44613c7986718224c68f30a630b8c877ac3c661f0a983cc352418b6169b0b6d4bee63c6637b98f8585c624f731fff059582aac159a177491dcc2b8c2eb60cdb064d85e6c144e0c271e008344c139a0c52975cc338c2e260c9305ba4eae62f0a1ee8955cc5a4c16e932b9867187bcc17e61e33055987dac3bd6091b0f418298c7e730bfd04498304a6e7308490bba49ce646720bf09d9ccf0043b492b398f19859ac3af923398bad8576c3d1208ad04a882f227273093906424a4e6158a15c50fe4895c413e60d33043985a2c3f223600991cc306c61e122398ef882b14188a16c5068482e243d2528398ef88316410b20ac90fc84bf662f5a0ce306318298c15ba0823062c82a2c2d161e33069988a641436247098ecc338c2c660b330f1985ccc3bd622990b0d8f1c265b317ad067187e0c3fae0a631d98877ac51b31e330b194c36641e21ef0906cc5eb45ab2175d0631877ac10361e33055987bcc2de6255896acc85c45ee2255992b8827c272b30ce30b1987bcc1836171b12b88ae645ee215f11e38877c4158a0ce30bf585ccc16961f3106848232419920b2505498304c104617529dccc232416492b998400877c42f5a1f5d0bae8318c3fd6081b045982acc139616f304ca857c42b823a998f988aa662b0215b1068448a662f5a1f6b0ef587a0c4933175d06314e26618261deb184cc78cc18352099867187dac19d61e330b998306c2fd60c1304118318a7a331df10bd68338c2b7a1dbd0bde85f9c2bae1dcf0f4187dac19d61e330b99858cc3de60a8b06798ecc44ae209f10af887cc41a1208c917f4c7d2414b137e98ac082ec477d30b3106844afa6100217ad067182d0c193a169d0f4e8230c51d23b311ab48f5a42b020d2104ca82b2c3d9609cb0f1985ccc11660c1b067587fac56d128e98671858cc16661e330b9987dac3bd6161b15b4c7a0c66d30c630b298304a7ad3080105008cea26ad30ce31a34878cc3de60c1b12b88304c13e20cf30b7985ccc15660ceb040d87a0c2ca60c629a34c338c3ee61f6b0ef5827c43d060c6312b88594c17e63ba9860982acc123533a986718c4a4415226a90f1982b2c3ed61deb0eca826543d060c630f1a89f224d531df1056287bcc3e96257106848232417620b2505a585ccc3d963af09054c2b1419c60c290598857c43ee6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2b13197e8cde4182617431ed14ac4e78f22e790b8c48c4e19c62e13054985c643e161e330525877ac190a093905314b84e65fa2fb91a094984e49c62fe3197e8d04c3c663fa30f3e8bb8a68270ac506718352c3bd60b2505318291448e12fe3840085eb419c60a931771878cc3bd60a63064e8cb5419623ee318ec8bf6443c70a210ac04fb8e75462e7c9771c77c42f5a0ce30f798306c7f460d090609821b43e922a489271c20043be217ad13318cae41a1215b10fa4876c41762298914b1878cc2c663fa30ac0821b42b82282c94b1c338c3bd6229906318298c11262f4c9331c2b1419c632fd19bc8304c7b460b431fd1878cc1a96229905928311443193fa38ef882b143de60a8b04d5834246b820c4517f44f68e158a0a630ef582fac2fd61e33069985ccc3de60b1b05a5888e416493aa3840085eb419c617010f8088c8c2b7a1dbd0ef187a0c3ed60ceb0f1985ccc3dd60cf30bf5827c47bca0c629191c20042f5a16ed1078826ac2b5609f10f19834cc12421fb10bd8828843bd6168b04f58e8045bc93c23840085eb4568617a513e18b9f419520aa90b078fc0c790625c293e1c20042f5a0c810bf385bb441e209ab1a0a857c24b870801056285eb45cfa0ca905548583c7e06328305228338c3e6234550af88298c3ee61e33191c4e30e19c60a630ef582fac3c660d33060d82c6c3d260c1295a1c2004158a17ad0fff8c3f419520aa90b538269c152e1f770ffb8303c2c1e1e0f0b878fc0c7906328305c2829144f061e330fb9877ac2be20a6306988350c17f22d8293c1c338c18360c130ba18298c3e62345496c1c59dc150a0bd90b3485ae463070bbb0bdd8326c2d36175b05e3875ec77023b389941c2b1445073f3d05924f20e3be20ac5067185b143b1208850af888ff43ee53f038ef882b1442060a630ef58206c3c660ab30f7982a2c2de60d0904f8831143e921f989081c77c4158a0ce31ffe857c43ee60cf30f1985ccc3de60a8b060d82d2c1a120c45042c8fce416493ffd85628338c2e8629fd0b62824e44bfa23fd8f1982a2c18363c31042c497f614960c849cfec314c1a2529fd85628338c65fa0c13052282ff4164a085913448352a65fb1df105628306c12361e3305598352c17e63b3c987ec20043be217ad06718f9f415020ae10b7085f9c2dda2a4904d5876ac3c6617330ef58586c42fb30f105314f9f648fa2e7d840085eb419c615810b1988cc43c6615bd0ede87dac3d05247d8400877c4158a17ad0671831942c3e3d5d139e85d0c53da1e330f0587c2c15160c1b06098291417fa3f3d0592876242e0a34550af885c6418c608f305798216414460d33045987ba42c16170b0534828627e7b0b4b0b99833cc4e61273d8ba18ccf2767b0d09062282c92667b1df10671898f418260c1b048d878cc15661f730ef582fcc13e22b1d0631498f6158a0a4505fe8877468aa15f1063187dcc11e60cf305798288c3c660d330b99822cc3c161f0b05458592c1696170b059285c6410b21ee9050c878e4190921dd85628eb743c660a4b06a58907275bb1df10f7987c2c15160d090ef882b145eba0b2505a585ccc19e638f104f84bd763be209390b8c829643e9209f11164823ca7abb1df105628338c14c61deb05f585fac103634550f19834cc2e660ab30f7987c2c15160c1b059582d2c2de609f10f9883424188a1f4905928ae7418260bfd14704ae7655720ce299cec338c553a0a630ef582fac2fd61e33069985ccc18360b2b067582e0c49022eb906094aa763be20ce30ba18e0747a3a1e330fb987dac3bd609f112408318c1826091b055982fcc563b0d090ed888c7617622f4c9e8ec77c4158a0ce30f798306c1a120c1306228920411d60ceb0575834cc2e6608b30b25833cc2e9615f1120ece4e41649381d8ef882b1419c629ed0f198306c18260a451240833ac15d617330459833cc2e9615f10ec482c9253db1f7313984c7b62f5a086d0636829b42cda1e6d068e8c25470e2233104f8857c4755a3a6d0400877c41a021fb10bd88d8b43b12316d0531877ac17d617eb0f19834cc2e660c1b058d82d2c5761316d8bd682d0c193a394d19bc8bd3418c53a6d8400877c42b022c4d067082b842dc21ee10ba88a9243e860ce30fff8298c3bd60beb0bf5878cc1a66173304d58306c2f960c2b06758a08418261e7d0f4185ff43e6a174d04aa4eab610021df10bd687ffc2d3a0a9d150a8298c3bd60beb0bf5878cc1a661733060d82c6c3ce60b4b0615833ac57621e830bfe8d8b42b020ce1057087d4415ca1f650f9a4d8b610020d010ad888632545b099b046d8ee02445b089b0f4d8326c133615870fe38fa02505b08010ef882b142f5a0ce31c38827c42be20b3104e088634188a1f490ed882ec46d9a0c9d0f3e8a6347d9b0a6315248e2626d9b334d05a18e53418c62f4d05fe87a0c3ed60ceb0f1985ccc3c160a8b05858286478912f4d86718304c11460a1b0699827aa669b080105318d934103609c105598efd2729b1deb0bf5878cc2e660c1b06758d1226c9b0a630ace82fac1a66086a9926c7ffc3d6a16b50acf4b1363be21fff058a8afd45d1a278d04848779c19ce1eb5107a49e364d1a0cb104008f3942b01238d85f88236c3c0e1e8904a887f52731b38410ad64a6362f5a0c9d1a3c486363be237f106844ba361a6a097d1d0649a3610021df105628c8342b02388d0b0487f2470e215f09c46c77c4158a0ce31068877ac3fd6081b0f19822cc15661fb30f0582a2c3e9609cb0b79876542be21ef10b9a87f141852200d0b0289aa2741b1d951f0882e0a641b16330499878cc1a661f730565877ac11963eb50f7848036158a081b12fa82acc2b8a3bf58b79857c257eb1e3519448f8443b293df58fcc821642ffa1f9092fac5fac3fd6081b0b99822cc15660ceb0b858272c2de6328904ca87bc43f221e151b008879410e21ee90bd48e64241eb08010ef882b143ffe23311bf88e1c4791208e1057085b843d4e0a6704f38779c3fce16170b0083404549217291b5a857c43de2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e9b11168326c13361ec70fe38b1ac5cc12a078eec85f642d1d2207840082b142f621db10ac08c8842c660c29167d4801e13161f8b17fdc20e42b7137fb8f4482cb475553bfb861c8326c2b7533fb8eec8773a47f71dd904674f7ee100215ab05d585eac1a6608b305598212c3b160cb3137d4dbee52f60800937dc5604107217b10adc4cbee185222fb84d5881ec59f71e3314f64d3ee3f5a0c4d05d6876b458d620fb845e82af412392f7b8ee1824726ef70803048e49dee18021fad057187aa413521da9045c855e4138633ea9cbdcca6c1a25297b8b198d0ac2b01217b84d1824727cf70801067187ffc3f620b710ac082394132a09f5163dc5dd411ea1f1305664e1ee13e215f105d88edaa40f71df104d5876ac3c6617330fb9857cc737533bb855985eac2dd93dbb9d9888c0460b535bb8658823946ed539bb8684895c4176209f090ddc2f642ced3ebb8400877c4158a17ad0bd287e9418ca0967052b85abc156e1eef05f7858a410c21e95056587b2c3c6617330f7987cac3ce60d09066882ec46a7716c905fa494ee2bb20ace9c9dc2f642f1d293b856285eb43ffe1fb1050a8564413e2092d0b1287fd43b06175d0f914b0ee10021df1056285eb42c5222db0f19829cc3ee60acb0fb58f64415a21d950aca878843d8215811910832cc3e920b910559827c42f561625162d87d943b061f5d171048b6e3be217ad0b1987bcc13560c1b0684893ac72b61e7306b98fa6c2e660ab30f6585bac3b2a15950ec18d56e153a1f5d0b764e56e10021df11ec882b443d221f490ac087b042d821d951c6882bc244b72651124d8c16a58b717ad0eca856543eca0c150b764c16e2f5a093d0b1e85bb25f371e9106844de6e3be209ab0ed585eac3c661733055987dcc2be60cb30684895c476620bb105784fa6e14e60d730f1982acc183616eb1bf54ca6e13860c52914dcc26415953c9b8565878cc3de5349b85c883342493709ab0ed585eac3c6617330559829cc2be60cb314e04ec6e1a5a0970958dcb1543de5331b8fd682b8c2d4609a30689824743f8e099b05234c46e18021ec704e38326c2d36089b0bdd85d042d623fea910dc2b8c11361e9b064d8266c144e1fc71cfe4c06e19360bbb045c4ffae16d216b897f5c56c413e137eb927582e0a4fd7099b0fe34efae189a1eb695f5c7cb42b5933eb8b518344a47d70a8b060d8e804182535eb860087eb415c60b690fce829742e820b63062987a6c2d46099b1975c7f1c1a2522eb860087eb43d521da90f9c493ae158a0ce30ae98b70261d715e906ac483ae2b6215809fb5c7cc417620d089bb5c765471a215f09db5c7ec41962322099b5c2b143f920bb10f648202c18161e33069987dcc12663b3104f84b9ae3c061fd49b35c20542b01266b8f988312274d71669054c4a9ae3e2208d49935c912c199d226b9648876b278d71e8516084b1ae15c608e30fb18764c11a60d129835c5ccc2fd60c629fd5c5c44171d2fab8bcd8591a6f570c0105f88226c2eb61741068887a227b570bf1046d82f6c4b5726110f444e6ae12921dcd18d5c769443570b4506894faae15c60d490ad68761458213aab8ee68344a55570bf10f28825143d122cab8b428769269570d510467492ae2e5617330fe54a2ae2b3a1fab0435878cc1a660c1b0475888c276571df10562828a410520d089e95c300417e20d610ba087cdc2b6e0a9b0f4d834b42d36099b0eed8236c48c21e890b688f92a785709cd06894b0ae6f9608009a15c20042f5a0ce30545826ac2dda35c10bde8df2e7e0a0a5893e5c5eb419c615bd0ede87a0a479717ad043683474739625cb8fb0876ba73972ecb0bd682a74542a17351dc24bb2e5c8a2c4c9b65c200413e215f11ef2893c26597081b055985bca79970bf10f4d888b4133608ad046d8b9843d9a1e889fa5c844417052f4b8690893c26e970c010fe085d0411361e9b064d8266c2b0e1fc71e0087f642b5a15cd05aa891827c970d450b3882f226c971fff067585bac2e660ab30f65828ac68952c4b8b6e8a0e2689709950f9a4912e10021df1056285eb419c627d30be4858a42b8a1fc50fe48b0cc53e60a81057085b842fce16010680883c469163a8b0436832743cfa3ecc9d45c338c69aa1e330ef58298c2e263ad49a45ca6244e1634d50f1987dac3bd61e83053185d0c65a9270b8bd68338c3ffe086d068e8e1242ffa3e450f1987d2c18360c131ec48298c71860beb0bf587fac1a66173304598582c1656086b0615833ac2e1609cb05c18f7cc4be617ad0fff83154133a1f35050c8c5227be71ef10f3a87ffc4be72c4d0ba687cd253e717ad12b887bcc13e615f30ef982fcc3c660d330b99822cc15661f73068582b2c3ed61deb043985dcc1216168b0ed58322c12360c6305318350c6ae60c6d1a244d5ce10020bf10bd68338c15c61fff1a99856f42e260c1305298208c17fa248105118308c2dda0a35051782fbc2f4a1fa505b38795c135e1fef060f8787c2e3e1f0104ca829c43dde1ef10bc6834c42e320a591efa87e443dd21635050c857bc175215f919998344c178e0c27064d85e6c17761587066d85ae42d4a16850ed68acce2e5a1e889999c27343d0a2e611a3085ae26a6717ad06718cde43d061dbd1878484ce3e5a1dac9f19c2fc415c60d4505a287a241a260cdb0bcd8309a78670c9b05e34b0ce100217ad065482aa42d4e1701149c895c42ffa38a104f949f4e100217ad1ae9878042e021e6d0bb68f08a6ba717ad06718ae4c5aa630d31cc9876f42f7a0c6d04b687a0c7dc61f6b0675878cc2e660cf304f8857c416623fa29869c20043be20ae10b7085f9c2c020d0118f68f08c2bfa205117ec4b54e10021df10bd68338c2b7a20f11cc9857c415c216e10b0083404141231ed1e11857f45fb21deb0ff5878cc11660a8b04e5831642dba1f610fb38a35413292b93840085eb42f4a09010f80859b416da30fc9cc9c200441e209f10af88a24c166231ed1f71857f463b2158104908288453da1e3305458dee418b1289386718984c4626) (ReplayFast.packedGroup 6 0x1685198f85f143f8a08930531877ac3c662def0ebb89bbc128a09770b508f08a663f1df1056287eb415c629ef1ef7875dc52921e330f798792c4ae20d0913bc82c94170a0c450ed2825dc2af615e9064d824ec1576084705e38344c47de166906b487c64123a0c0305ac48fbe2d42318e9ef7ce5245bdf1df10f7987e2c73df26c706844a7be158a0ae3056c8bdbc12ed2eef86898dbbe7cde1fc69377c769475df157b1577ca4046cdd32ef856282b8c7b5e0ad90f12825dc2cee0bf91eb782c4c150a2f6f9b378226c3d360c9b04cd855ec3f8e3ee09eb7c338c4cde1e33060d8b85c18260a5313d78f9be13362e6f8f4d8d9be45420c009337c7dcc3bd60c630fe188ebc14a60a230ebb857a4128a27af04cd829ec2ef209b11bd7c5a8413e127af857182dec3f8e30e70ed248ebe2d423e2e9ed7c2fe4635e09770b508912a735f0d13046287692635f0bf10ecc8dfdc2d42378f1f17884bc160a2b2f06318288c18461d7705fb825143b4a157b064d85d6c2bb61e890b3885cb46a4d2b2f8ef882fc43bd634550f19876243de62e1706848ce9c3b49212f98178b53a7c5f0ce306098306c1436091b0f19834cc15661f730ef58212c17e60c6312b88df5a605f0ce319e7878cc2cd61f6b0ef58318c2ca63ace99e7c2b1419c61ef312b88f33c17d617eb069985ccc3cd60b4b067582c9416a63acf8f4187d843dee0d350ebe4f33e158a0ce305318318c12a60c23059282fdc16963f3d0bc685ccc3dee0cf30af8827c41aea26a896a7c2b1419c62c4f12b88915c3c660c1b06098c95c164a0b4b0ba585ccc116617eb05758b05a589f0ce30f7982fcc3c660ab30fb5877ac123633690ec14de3e19c616e313878badc44ee1e330f798792c4ae216770542859a4631f2f910ef882b142fd6081b1a2a85ccc15660d3105a585bcc164a09f105c2823243b4a31830f22855ec3e721eb91dfd49c3e19c63e0f05498224c14c61deb0f198bc9c1ad61e830ffe878d4421f1f610f7b4f83e4c1e25711ca487bca4c1f1df1056285d0c14c61deb0bf58206c68aa1e330b9982acc3e621ef305a585bcc422d37f786718eadc2dc60b131f3b8e0445dc2099b0f4d87eec7eee32f717bb830041a6a1ef706a88774417821e610ba04cbde44ee0b830f19833ac3de6173312b885fac2d423b7705314fdde2afa2f778b3b857dc150a3a169dbbc338c1a86171305c1833ac2cee17330542859a419e616b90698857c27cef0a35175b85a8444ee1e330f79895c478ed227790738338a78ef1df105628338c3c9625b705318318c2e260b83067582bac2e6608b3067985d2c13e20b2504dc823243c8925b78bf585ccc19d60b830abe856d42bed2eb7867182a4c11263c149d5bc77c417e20ac506718c75c160a1fc511eb828d44c6e1e330f798306c5c2e0c130ed2855ec1936175b0f4482d241a121d890b50857c468aa0cf3063185ccc2ca60ceb0ec1498de19c61f730fb5877ac3b060c630b298304c1436091b069982acc10960bf30b508df5e3be229ed04f8834244d8e231c91ebca75c3c660a4b0b508d79c53da0c8494ebc5a84792d31d786718f29c5eae25710f7982fcc3c660ab30fb5877ac12360c6306098594c3b060a351d0b857dc3ec2276697abc77c417e20ac506718b65c146a16a1122b878cc3de60c1b170b8304c3b4a157b064d85d6c3d120b49068488a0c64af0ce304a982d4c18c63f910ec14915e3be20ac5067187dcc1a961f6b0ef5827c4164a1d83063182324137216531ff34b65e3be20ac5067185a84792e1e330fb98352c3bd609f105928318c119209b904a98ff9a792f1df105f88338c3de60c1b06098b85c3b4a157b0fbd8326c2f36175b0fc387a243b5a0b490b968342417ee1f3106118d15418c5211786848ee6413e12e1785c2825147f4e1d769d0bc2fc449221e890ba288c44744d2c1786318594c3b052417867182a2c18362aa6980bcb1543b0520179ca882c927fcf0ac506718304c18360a1b0f19834cc1a96094b0f2282c926bcf0cc305588d69a73cf0ce30f7982fcc3c660ab30ef58246c14c63a8906314ab9e3da60d129973c5d6c19b60c9b0bcd8561c184e28e69c73c34cc11e528e7913582b8a61cf158506894839e3ed61deb05c185c4c14c52767869a87bda76cf1f6b05c14ad9e3f8e3aab173048d9e10b61dd09eb3c2fc411361e9b064d8266c2af62e6110b3c25243b493e6786718342c1616170b0f1985ccc11660c1b067587fac3b06246785c18298c18c6165312384819e130a16769fd3c338c3f160c1b0edc8288c18252ba78f2887a22674f157b05a48f0427b4f1da516d3c7a141a2535a78531834e417d60d330bc54c69e19c609f305f9834cc1566168b048d8aa9e182632a7856282ff442413ca78542859da594f175d0b764d29e10021deb0bf587fac3c66173304598949a5e4f0ce30fb5833ac3c661733060d85fac42f93d278ed282a142f1d352785a882f224a4f16330f79879cc139615811e108ecac2b2a1e2106684e89e3b5a1da50fc385e6c3ef53c27849185fd2584f31d911984d09e14ba08fc9213c5a6c1475382785f882b8c3d36222d04cd82cb411b61fc717308eaac3d1133c784388248c13e232cb06314d71e5f36158092e3c2a2c3f161eeb042c876e42b720bfd043885c8a4d8f0ac50ed887e142b7132c7860082fc43f5a1e890bad8236c1936099b0f2d82eec3d3617410f54876a445d608b905e187ac2468f08010b19856043ed217b110034e51e2c3624ea94a3c30ec2c761e3b064d8266c3b360bc705c38b9843b8e39069123c5eb419c60b1d0f8e8560c17fa17fd060985e542d262d0097c3c5eb416ba16e893c3c29cc12e61e3304598306c2e9624eb05924d61e13121e8892c3c58cc16660cb30f1985ccc15661f6b0b0d85eac49d63a109543c5eb414e63e9b0f19825f46ca134878fd682e6c520e179b055e822f42c8e091c9783c20042b020a610b19878cc3b6533078b60857c2460f17ad06718210c14861db89283c2eb4720f2c6b0ed64a41e1136)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f11c7382caaa1c31db104f85838656ce0ae2a070df5843d117f6185f88236c3d761e890ba2879443eb1676185cd8beac12397b61ac3085d144f5d6b6193d792d862e8a1e88b9b0c7bcc8cc21e3304be8ed9afac30ae30bad8336c1936179b0f638309cc0421762bcb0c920458aa4e60b4b0c35cc550e0ab30f7e85bac3b05416192408b154f0015e618616876443d914e61840085eb419520aa9120b519862f5a1ef30af9878cc2e661f6b0ed594202c4c315a33fa05098610021df10562857142c8a0d09067082b8411a144618b14833c2f0c3094504bc5618617e20ae3046d82e1c3f8e1e891d55826b2ff430c9b0f6357e862f5a0ce306318298c193a367f0b2985a0af74353a1056256e86158a171731d097684a74316252b5058e86158a0af1051287bc2bb431f73067982bcc3c6617330459826ac19d609cb27605a686158a09f930d05c68617e244a1057158686542a50411d065fa8619c61fff0bfa82fd43ca6092cab50c2b141a4a24eb060d8ac9482016aa18ed685734566572a185f882b8c108e0a47064d8266c2b0e08db0fe38b9843b5a44a18ae6827347cc21e88b450c338c102617e70aeb89f2c56362570bf90c3004690e6f218f3082d842e8177218f1987dccce4327311c3d51c8641f61facbd90c5eb418c60a630b1188bc2e6431fad05718268c2d467d21848e85b0c1a256d218ef8876bc1aae1f67068459486158a16291368827c2b24309fd0ff282752924308010bd68338c2f4a1fa50b578587c3dde169523c082b2c3d9609cb0f1985ccc11660c1b067587fac48cd622186118b35284431745045687694135a4c21ba6082b8ae8431df106718304c1436091b069982acc18160bf33a40540867842349ab010c270c1a2540218b2e85e7411c55fc18f8c85d62df83095d1a8053f062f5a0ce30fc18210c3f4547c1845f826342f3d5bc18b9f826343b3d4bc192c385eb2e7830d33043954f063f5a09a30fb18277416f15dc186898270c19714dc1857185b4c15a60c34b2e0c564c2b3145c1867182ccc888217330efe9c502e3831fad05718240c13320a990bc98d09add8317110ed353b06f8820b82bb60d8e04c18156c18b4d875eacd830ae305bd87f1c735d5ac18b3482a1411714ac185428293ae5830a850b3487ce2c5830ce3057185bf42ca61ed31d908304ae98308530be6553062b8e7f41045e87d8af1830801056285e146fca15b8b860c564413221ffcb060d550419c540c1a3a082b12fe831fad05238571c123a1f6305ce85d8ace835d41067151d0610f21ec50bdc56d06158a08610b1482bc2e6830ac5067c856e2c6830ac50f628571482015d41864985c4c3ee94d418fff8305464fd5541a4a085b8c870217acbca0c2b1413f20cb6b4a0c55f418254941b8c09b602e283161b060954506766217b6b0a0c5eb419c61f5d0bae87bf42b2a0c1304e585c4c11661feb0bd1569061836161b0f1985ccc15961f6b0ed59f106a9021d82ae20c58cc16661e330b9987dac728e0b82a220c58cc9f020b32ac20c55f41aca16952b4091e02a08317ad0f3e82a74193a1d95254091e029f031e330b9987dac2c365380a3c0c2b2c3d961e330b998306c19d6538192758760ac70320992a8050e062dda4601180b826aadb0317ad06718304c44ee1e3304d58d9fc2dda0a631fc88f202e30317ad060d8586c3c6617330fb5877ac3b56338905c155a062f5a0ce30fae87bf42d2a229b060952a0619c60acb04e5878cc11660c1b0ff58304c2ca617a2ba40c7b241a1154818bd6876546ab61594bc40c5bb43dfa0c12b440c20047aa20a211968542062dda1efd0ec1502062f5a0ce30efe827f418263c810b7655c063f5a7b01057151c0618220ad0bd80c590c3c861762b580d8c0418254b018bfc829dae6031f950bea54c06785615acb180c55f4170543018bbe82472fa030b8d0546856dada030a850fc7534062f4a1fa50b4a554068c021d82b280c21c43f714501a88085eb2f2030a230ed88218c2de2163905dc544063c7a0a3d0b765040656fe1716bf00c20043be20ae10b7082962ec031f2d0b01820d2cc031d851d9f518062f5a0ce336008304c1836161b0f1985ccc3bd61dab16538318ad80317ad067187bf42ca616ed17ff8318af0030ac5067182a2c18360c1305fe8291414b1400194558338a7fff23eb06714bffe752209aa9bffc25141aa215e9046c85aec47ff169b054d8d9ba5bff1df1056285d24773139ff8fff87b242fea0a2c90ffc5eb42de62f71055985d7410360c62957fc2a144ddd32ff8bd68338c3ee60cf30b79878cc2e660ab304d5833ac10363c7f06314ddfe13d20c631d488782a56ff08010ef885f443fa216f096bfc7dcc2de61e3305598d9fc103630de90bfc76b4175a172d1bfd4d9fe2f5a0ce304d58306c7d7d327f8ff2858b244ff2bbf04004f1fe2ca6082311c487a0a48ff17ad067185c4c16862ca70f414fefe15c60bc706938ab9a4f7f38270b96888b2577f0b310624823042be13dbf8bd68338c2be60bf30b9982acc3b56091b1f5fc97442dd92ebf840085eb413021f29065482aa42d5216a7044b82bdc2c1e1e010b80879b42eda32ef04c482fe4753e2b3e9d9fc773418a52b3f8ef882b1419c60a390b428e0fc15b209771377825145c2e1d770f19877ac18c60a2306098286c12360d3305598212c17e639ee9c1fcbd7c41be097711d7877c4158a0ae305298b37c3b4a157b0ebd8326c2d36087b05e38589c1a261dcd11cf878cc3de62def12b8834243aee16450af48805c60bd2cdf9eaf825143c661d770ef58c37e14460c62906fcc69c4ae229fc97afc2b142d8a3e9f05298d57c4d3e3d5e91afc34b42b593d5f970b8905c12ed355f8571876942af61d7b064d85a6c10f60bc70b138344c3b9a239f0f198fe9c482e1d7704bb857a460be22c905f54c17e14c60c6306a187f0c18a617790b3e826c42d42356891cfc338c3ed61deb05318318c1a8616530629859f43d053e9f86718304c1836269f8f19897f2753f0ac5067185b8c1626) (ReplayFast.packedGroup 6 0x1d9b0bcd823ec2b0e08db059d82fec3f8e17070b23835942bca1f950bda8ba043b2a16bf0bdf82b2c2bfe1e330f7f8572c2d560cff0bbf87b5415c61fff0bca824b43d6a65110f5f826fca8920abf043f831fc14fe167f0f3f825fc2afe1d7f05bf856fc3efe08ff057f85bfc13fe0bbf0eff87cb42d5a0bff0689876fc2ffe09c3043a87efaa8930899284487c62889324270bdd5e126158a0ad90f1282494184a1f4f04c7822dc2d426d890bfc82bbc1aca1d95056585b2c13961e330699822cc2b9617b30be582bcc3fd676890af85b6261aca1d95056585b2c13961e330699822cc2b9617b30be582bcc3fd615f13b4482bbcdd130a332744d42246cdd76898531825d43e860cb135448284468416a89840085eb43ffe5d3105658272c3c6608b30b19820ac2d5609ab0579856042dda09f10fd8828843c5a5920a844c7ad41aa27bf0a044d85c46cdd7f098400877c4158a17ad0671928242fa21fd1060485c5cf74266090f1282714184a16f10fb9833cc15e61e330b99822cc2d5609ab060d85c6c19d609cb0b50876542b2a0b650b7687d7419ba4d410b4185d4cd28166098b5096e828c1324eb060d878cc15966cb0a504c5a84158a6671066c82b643c4a0925061285ca49fe20a333c049b6c42ddd7809b404967c2b0133c33042d5a026f3e257f10f9f832fc162e083f054f82a3cdfe336ef1e0053fc6d3e217f922f855fc63c6e79f10f8b51fc67996366ebdf8c2fc411360a9b0f4d8326c2d36099b042d8581c11b60bfb0ee887e542e22760135b0517c6fee259f0bcf8d36c4eb6159f1b6d8829dad3e348f13078903c4ede24ef13fb882a9c18ee1db72b7853bc6fee20cb6bb78dfdc43f6d56f19b3782fc411360a9b0f4d8326c2d36099b042d8581c11b60bfb0fca9fdc42e6e0b370f5a83544ec021dd113d785c4496c148f1bfb887c5ae1e32aef0f63543c6170e6510b078dfdc41a6d40f18b5b9fdc61aca45b10eca5bdc6179e5d710f275ddc617e20ae30f02824143b497b7185f882b8c3c9a094d0af38203c103e437184d69f5c655de1586aeb8c32ecfec209850b8882662aae3099b065d595c613e259710af85e5c62bd27860acb8c20043be2173104588aa62a2e3767104f8585c63d3627eb27585f9c610021df10fd88dfa29ce33be90ac05d9c610025eb10ef8599c6100217ad2298911c449d60c1b0b0d878cc2e660acb0ed5876542b2a0b653a38c5d942dda16150ac0511c6bc626cb0bc38c2004158a1ed922988f084ef625e312d58876542b2a17650f1085602ef630ac50692893ac1836091b0f1982acc14e60acb05f982b442b2a0c11040888e82db636cb126d8d88c42f5975b18eca900c416ca74b0a2d8c20043be20acb04e5878cc116616330f7982bcc13e25eb18af88d6ec75314eb1844d82e6c1936179b0f638591c82615ab1a6588ecac3de615f30f1985ccc15961f6b0ed593b02d9630d650eca532c6eaa20cd0ba58c5eb42c660b330659878cc2e660ab30fb5877ac2c3617ab06319a0c42dd95f31bb98917043cfa5c40bb98cecc4a6615731856587b2c8f021e330b99826ac18360ceb204054cc610021d950aca833946cd55d31840085eb43b2a159505b285d948fa14531ae20855f419c60b3325e0911042e661efd38a0504c6109a2e813308578c62f5a0ce3056587b2c8f021e330b99826ac18360ceb2518c2e0c12fa157d3c40588c615961ecb04e5878cc2e6608b304d58306c19d61feb063199f44d06317ad067185d74104669410b41500c610023b310eca8565416ca1765185285602cfa35fa10b7651f46102a7bd18ff28ac02b7a31f4d0b2a5af4610021df1056287ffc19020a81047082b842dc209090f9387a9c14ce0d6704f38779c3fce161733a88336415b217a70ed385ca43ec2366f0b308226c15361e9b064d85a6c1336085b0ac38776c3df61607046d82fec3f8e3c010f5a99342a9a32e813b0859346aea21f9505f883544ca221dd1376087a242e8a08ad05e4820d42faa160d050183452aea3089139c859d462e5216a130a892d42b6a3157d34b08304a96a3366f044d87a6c1936099b0ac38236c3f8e3c0132885d54614e61e7306b98fa6c3c6617330559826ac3d9616eb3e2058546158a1f0d06539094417a624eb068b8306c2c360c4d0fc6878cc2e661f670b7382b2c3b562c5aa128de644e8a20d17051987f64a8a17451b4d09f642a8a353912c288345cd3427990ac28c338c189a1f670fb28ba34741a366f0673969043cfa089b0ada8304c82c21da7064d85e9cd723089125c8c216ce7230d510ee854e46fb220d170bfc93a42fb230ac504fc9db04c18222770f198306cb32279918fb087d9ab32317ad3f4891e043b06159506758337460d57e918bd6985043eba3f4aa748c5eb4189a1f8d0fb385b9cce2250910b3e8760c3d6a366f05cd85e6c2c8e2e812c4885bb413561e330565876541aca7090ac48c5eb43eba58413848de04419cd50918bd687dac19d61e330b99826ac3d9616ed060a85652ce2317ad05c18fd2c3ed60c15142852c46175a7311b8d0876b2a6231dfb050387e5410697d118aca876542be209f10ae0834842b01651185f887ad43b5a1f2d0456983843d1171118696876b42b0e0b87064d8266c178e15c73b08c7d8cf42208e2b308c7d8ce42208e2bd08c7eb415c60aa30f519f482e4231fad05718570c3d86091d06518344ad82309851d355304610020d651b8085952c8231fb11278510464f7e366ebc08c2fc415c6366f0b308226c15361e9b14838326c2d36099b0fc68216c3ff615870f7d8581c11b61fc722f087a2448c208ad04a8856b4e3c209cd06aa8344c2faa0803068a517862b9a1f110ad682b5417aa1dd0b8f0c2fc42b5a15cd0f448918412a26ee186aa820d29dc329071b375db866cde1eb5148359b86d2821582a370c77c43de6080b0684876c43d9172e184d898e82a5c309a305bc58b86158a1e2512b88ac6c3b056ce18bd5881ec156654e186598ecc2c9c30ce30efe8354c10a21ec8b470c23d491c3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e95044d87a6c159616cb064d8266c3c660d330ac38236c3de61f2b0bd985f2c16567bf9260883424169a1eb53288856b43f1a1fcd23fc82fbaeff30ac504fc834f4924147f985d882fd2f7f31f310fa685dd2d7f36f21060052fe62be23f6b04f854fe618021df1056287b54f8f21f0d3e7c831342f1a0c9f05f782adc2d42607905e9827e48cf21d8f36bc825842ec208cf3dbc85d0411361e9b064d8266c2af608db367c9c3e43c660d0905e59f762f9f31eef283c9dee2d9f30ce30f958306c18260a53061189ebc2fea09450438828bae1f30bf105a482ec43d1209f104c287dcc3b4a1e3304a287cac784e0a2ebdbcc77c43de609f30f19834cc14e61f73043983344d3d209f0b6bcdd5643de609f30ef9878cc1a6608b3053987dcc1a960bcb0fb58242c2d160c8b0668827c4f2721719043887ba4654d46798fd082cf4673a33c71cf38f99cf9b20c1906118ddfaf8f374792e3cc2ad4e8b24c79bf5c83002e8f31eef040c961e4e0f267d93fec561e6a0f263b8b43cc328c12394879866687a4ae0f31eef283cc2184156d60798ba685d0cdf7224ab05ba5bee62afa174d052a5dee63dde6b990f4a834f43d960c9f0b9987e343ce647011f5d58ee63daa69b912758306c12361e33055982b2c17e659b931ec87bbab3730ab5346c5a6e618024eb90f7787af4156a29073f5cc25842ec21740b75cc78cc18d54eb9858a99f643be20ac506719f8e4fe720a730b39825cc1ae61e330699822cc15661ef306b58306c2f96174b0b758304c2afa15830f2a829543ffa0c110b498ecf2fe731df105628338c19a20ad106089a8e43c661ef306b58306cbf320d090ffe8304c1592157d0ac1823ac15d60d33045985f2c2e965858bc9cc338c13e60bf3069982acc16d6091b252c8304afc730ce3052985b8c97b20cd10568830443b1e4a390f199a8e6159663d8a51cc77c43de61e0b0fc59d56484c20d090b7487d248072099b05238571c5d021f632eec87f0c7d761fb90ad1828ba80737ed913d75ff66158a0c9f05e9834f4924257d985c682adacfb36bd9064f834f4131a6b98b5ecdb76497b31e730b9987b2cc7b35dd90f4a50f6617b21d8ebeecc3044b7a15dd98ac682adadbb30ac5056885f843b1e0bd9055b833e4145e16690542977a49fd2099b059d8ae82fdb31df10f7987cacbf320d09046787d242d927b6104a2834b4145e0bef069182032c5b316690542977a2f9b30ce306099d56418360a1b0f19834cc3ed60b6b0ffe8760ad1b31df1060d8286c3c660d330539821cc11560cd12fcc829443e9216c90ec78233c13b2635904cd82e1c42667858b1acc291ca9824721388887f0c101a0beebaacc77c4158a0ce32fcc829cc2ce609730f19834cc11661f0b060d85f2c2e960c13052282c942e3278010ec883424182208490b2a52966158a0ce30b71855f414aa15830b4987ff42f320b24ba2cc7a6c445a099b0f969e166c1c23810ac2cc29542d260b24a42cc20043be20cd1056882044182235c6afccc77c46b0224a105685de6611b650f0abccc76d4fe416799840085eb411522ebf06475ae6610020ac50bd687ffcf8320ba50bd287e9410ca0c6505b38295c3cae16f70b57826bc3fde0c1f0f0f85c7c12021f010eca82b2c2d961ecb04e5878cc1a661733045982dcc3e560c1b0bd985f2c19d60af30ff5893acfa320cd9056c87b643c4a0c2504678763c2e520bf93744877c419c60c9f06318298c156e09f10af894c6418260c230511829c42fe20a1104ba85952a6330ce30abe87c4c14a97d1986718fd2c8f02157d0b7e8763c1826248106a98594c119e1df504ec82fbc1a5a0ac50b948d2ac3d6a5311064d8216c2b0e1dd10bf085954169a15ad05198327c156e09f924905f066100217ad0fff9a5a43e5208a9065485aa4134e0897054b85ddc3eee0af70ffb8303c3c1e170f10dd9c7a29fd30c010fd687a6c2c760a47174082c6417d217e90ba082474178217c10ee188182bbd315e904a2876942af60b7b064d8266c108e163b18205a7a63e920a50a4f4caa443ee571e9856285ca4edd21f790f5285fe4191e0bd321745dba68c120ac53e748323c6cde1e9b049b8266c13f21fc71e008bafa85d32ebf049b5f3a614660ce31b378226c17360937064d85e6c18760bbb0b23835945d021d9505658272c3c6608b30f798306c15e6257129b48e8342afa167706099e584a1120976a9b4c2b14184a16770af8834c43e622def0b349cb04150a1d77058c831e44ddd6969856287ffc83521ed705379e1c4a8d2097d05b287654159616cb04e5878cc1a6608b30ae58306c2f6617cb0579893ac95921e2506129f6a4bf522ca0aa34d41a43ffe0bb7365882b14bc621e2506129fdc2a0d30ac50ae98774c124a6da8afd4c77c43ffe0bb70af88d6ec2b120a10a3d4c21348fe17ba9946c87daab753089b0f4d8326c13361587046d994428753174d2ed45f6a63daa1794aed4c2b0c3d256da9840085eb419c60c1322988306c2c361e330b9982b2c3b561d953a388565283531df105628338cfe121ff90402830142c0a16670bcb8215c11ee1eaf0637825bc3ede08090b0482f8cdb921ed9325482f64131d64a9b99482d94116e08010562821842c524ac90eca8589415961ecb04e59a2043c6617330459858cc3ce60af30ac08cc1c15a173298562822dc10c21629269487de42c4a6e28a694c2004d9620acb0f658272c3c6617330459858cc3ce60af31ec882b4413e2081110f15b8a6158a5da104c79af2413f20cf90577830bc14660a850b349b2c4100217ad056587b2c3c6617330b1987cac2d5609ab0f75879cc19d616ed1ec882b441706095d0bf0820442cfa15810acc8a4ec1976086f04cd87e34c4c16bc9856282c941a960b4b0f1985ccc2c661ecb20185b726158a17290fec9e1242d4272c9057782f4c959208b70562827e4d96217ad056587b2c13961e330b99822cc13560ceb0ff585bb449321d82a564c2d945d1972c9851985fe46cde0d61044d87a6c2b360b9b30b88326c1336) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc930622899ac1a1160b58400877c4158a17ad067182804196208e50af88afd43ee608f3067982bcc3c660d330b99822cc3f661ef30f8582a2c13561eb30bd98592c16560b4b04e5826542e3242350b76968d41a121e11062287704164a1e9d0fd483214f46b1693067a568d63be217f10fc89e004119a0ac3067a508d62f5a1f5d1625570d617e20ae306a88774410b60a5b0b2d8326c13361d9b0bad85bec140e0bc7069385a1c2f0e28e70b26834b42b5a15cd04e687a241a2617451ce88bd444e7153d58f1a820542b2943d5856285eb419c615bd0ede8243c1a7e0c6d04b69475415b21dcf2d228593ae3ab47051b3754756158a1fad05719e55413a60bd30ee2834942e7e17f91b378226c15361e9b05cd9d1641936169b04cd85e6c3f1a085b0ac38581c11b61fc70b238337c5d025d553c089ed54196215f10fb9878cc3de6164f220a87df42efa71e11bbd8344af6ab08010ac087ec413e21f730f198dbec3b9e57510b27575562c667555059953556a84a0982baaac78cc2e661f730af999e12f2ab08010ef887a0cd1421f6b0675878cc2e6616330f79833cc7a914e5585629a9541a6a7f7120d4834943c4a68a0b52ac797c3bee0b5f3c2a9b154b8aa6ba50baf5715617466294b62ad12942ebe0a3333ca991567cde08daa22ac7e34408178558400877c4158a0d2512758306c2c36091b0f1985ccc15661f73059982fcc7a916795b5d285d7c7cde6394adcac7f543e5a1e02a5cac2fc415c61f8d10bf58e5616760cbb05fd8781c3f2a6594a6cac2854fd420a7504ca596563f1e17f91b3782a6c1736169b0bcd87bec2c8e2e81277087e3417e21fad0b3095124a52a1e8904a8822b42faa0835394ac77741a29529592f09b042c52b0ac5056c87894138a17c5244a85b3c2ebe1df705af87e3c146617f9274452256812a0a8f041796914169d4095860087eb4146679151b379dc563d5209a90ad4855dc3cee0891398a9e9142eb5731585f895d4410b60c5b064d85a6c157608bb054c85c94130a2ba706ac5e45611361e9b064d8266c10b61587046d9b854fc2b1fcf2ba88353adc2b47050fc695d148c2a77210f79518563be20bf133c2823cc1a661ff3220a856b4169a15cd0f4482d241a121f31062485f8448c144158ef882fc43f9a5e8505f882d2466d61e890b48897843ba15fe585f882b8c3c9a094d0407820fc6cde0a33044d8fc842b594be585f882b8c174678450fda9db943c9a0d4d0ffb8203c3fde1ddf0bef8d9bce48a089b052f8326c189e08fb0ffd8224415aa08d50bbe87792edcb0ac50fd682b8cb1ca0c1d04de87ef410fa0a7d0ff38775c3c1e1e1f059f87edc6cde09f9225287a6c15b2099b37b856396838a50e5293282c3cdc8950e58400877c417e217ad067182b8c2f4a1fa504b38295c2dee161f058f85c7c156e09951b3782b2c1396089b0f4d878cc11660c9b04cd87bcc18360af30ff58561c11b61fc712b8857c413e20a631e0087cc42e860d09060982d2417620a530f4482fbc1a261dcd11af5499610024065050b87f5c9f8208770ef58206c68aa1e330559832c43e6216330f7985bcc7b0253250ac0501962f5a0ce338129f294d74a1dbd0bf38575c3cbe0d3531709fdc2d74b0bf1056282b8ce48a17570efb82d7c19ce44a51b3782b6411361e9b0acd85b3c3f1e0c9b04cd8766cda021f3b05dd855ec11b61fc70edd82fe42cd23c010ed285d14128a1f450f44830e41a2625e132e0822e2f94b58a51b3787a6c13361fc723a28f004ac4944a58400902943be158a5860087eb43d5215a90f538325cf24940a5b1928298cbe4b1deb040d8d1543c660ab3065887cc42c661ef30b79856041a12532592b88bfaac64b08010ef885d0c3e86460116648c7647a2a21711aa488362f24b1e7704489631417f20a8506a182a6414c60cbb1a2a8266c1a621fbb11755589617e20ae3044d82a6c3d364705064d85a6c13360c870ac38776c2c0e08db0fe3937142c9954258fb5833ac3c6617330b1987bcc19e65170b812c2fc415c60c77069b85edc6cde7245044d82a6c3d3609b7064d85a6c1336668506438561c3bb61607046d87f1c2c9a3c0126e2c8d7c2d5a15cd04e687a241a2608c534e2c918412a20d5505e4858342fa941c58562827e415f20ab7063b834dc126e17b7043b8d9bce48a089b0f4d826dc1936099b33428321c2b0e1fc70b268f0042dea235f0ae68f4aaf18b7e7104f85631618021fad0f54856a43b521e7705fc96b04150a08910fdd955c4153157458f6795d44109d47458fd682b8c2c3a164304a18353c6cde0bf9274250d16b28a1deb040d8d1543c660ab30b1987bcc2de67e7112ac5651614c60c6306118588c7b7e2cc912b88afa43b323992b722c7ca43fee1e0f0b87824dcdfe26798bd22c326c97215a459b378226c19366b90b922c21541a6a6bd120d4509162b5a0bf1045687a243e221dd11f5582f5415ea2a6abc22c7c34171a7d010fdb831dc3b6e0d372208501163ec20baebfc2c7d8413ed5f858f8c83562df0b0cdb197385e6c184e3c00b3c2c95c4ce41478585f882b8c11b60b871dc087934129a1eacb1c2c5eb419c61deb0bf5878cc2e6609ab060d833ac94621d82bcc2c27e43f6d5985853185d0c3e8676c0b8c2c78cc2c6626d0b0c2c2e1c3f8e3c01147357a161a1208ad1ac353a1611360c9b05dd96b02cd0b1fc73d4251a16cec21740bd42cf004ea095a85846d8fe02d50b37810ed652a16140e1607064d85a6c2b0e17c71473572165ef608e2b642c266c2bf674858f5e82e52a90b0abb0b5d8326c2d3615870fad85f1c962170858fff82edaa10b0bf1046d82e1cd5420bacaf82c2b8c106617d306895dc1678663c00ab82c878c19e16705a63c91c163d36222d04cd8236c3f8e71a1173054c16f20a15eeb182c266c3d364c78be82c77c43f1215890bba5341613462f7aba82c236c170e1fc739888b982f20b43d929fc82adc3ec21eef3b02893ac18361e330565856342d421e94bb02c77c42b1a77f9064f85a846cde) (ReplayFast.packedGroup 6 0x515d84cf856b42b0e0c9b044d9afe2dcbb0cb11a2a9717494b9565d86589e15468aa5c5d252e9a9763ec2085ea52ec5eb414c61f430ba185bb48c023d14ae2ec26ac3b561e330b9987dcc2be63514a22ec2f4c4895785d858a9e15490b9685d86a89b6b290bb1fd9378e82a9414661fd3061994a74ef3a44a50b775de7618020bf105719f674bb3a09e10af085a24182e09170ee8960241a257d9da25282a7abb3b711d3ace91294107d759da6b691294cb3b0c0105f882b8c151e0cbf068982f1c2f8e1fc706138326c2d36099b0bcd8216c3bb61e9b066d85d042ca21f210ee887c444b55529d86009e1b4f8da1f5705af877bc14be175f320e8257c780243450be38209c18be169b0ecd834b42c0e17fb3236961b2de3b1fad057194474103a0c1d043e831f4182e17d7298e9e1b412bd531d842a832c411ca7c2d2e1682f3c2be20d510579822cc1396099505f287f5447fe1606b88ed12943e7d511d860082fc4dfda094104f08578417c20a890b448245c3ba2085b062d8596c1936169b0ecd8281c178e0cfb040385e1cc83a441d225282c5ac83b786d05735107610aa0ae3147382134f85a1fa73b008344c139a0ad5245682352dfdb4ded36f682154b85957ed844d87a6c1936099b042d82b6c3ff61587046d87f1c848943ed8b66906b2fbdb72a1174093b82dbdb786d2e16537b618020bf13ab683504168208890644828dca3da786d0fab547b62f5a1fad0571821549ada0cb10472982d42be215970fb982bcc1aa21e330459826ac1396099505f29b5b43ba2085b062d8596c1936169b0ecd82aec140e08470f2382f1c2c4e1787222a8a39c19ae0c150b7683474123a1e970501877a46e422e81061a823641a26083d0b5685c943cc63c90b6b6c22443d2d4d6da252878daeadb0c0105f882b8cacda1e4d04a683534101e081f0ad68561c1936089b050385d042ca20ca10bea559b6b8da0cf70ad79ccb4180216610ba08226c1936157b0bfc9ddc2f8db786d0fd7571b690da786d0efb82d7c3bde6c54b236c594419427300bc36c34d4d731586db92292f942ebd486d860087eb410aa58ad0532859943cca089f305a9deb6199e0d511a088774410b60c5b064d85a6c2eb60a0705e38201c2faa71a1046a5b6b6bd5a6685254297cb4133617d505ad822b4763569ad86a8835643ba217250f888e85a835b084d3eb882eb2bd5b0bf105d68cb9cd50976ad85f882b8c11361e9b064d8266c10b608db059d87f1c3ba257510f8887c643d127f6104568580ca60164ad8ee8912b61ab208910f8c562b63f6a782d3996522b616fa1de4b856c30042b0e5f2d064d87c8470415f2d85f88561c2f0e0c9b0ecd85d6c2cb61dd10f889acb63d121745139c5ccb63f6a35bb069a91294153e16ef0baf934b6f05a0a8f065f9bfc48a5b6c2d04ef859846cde089b054d87a6c8e0a0bf9064d85a6c13360d2d1ba58216c3ff615870eed8581c969a15ad23da82734d38a172533605f0b6c16a5c2da07a82b12d85b16f51b378226c8e0a0c9b064385932f05b0801060082fc42f5a1fad051985fe41ac216612c7a91234fc9a5d55117d856043f620a1504f887dcc11e60cf30579976843c660d330b99822cc3c6a09b30fd987cac2d561e6b06758272c132a09650fb285bb4cb6a554d05a492d346cde1ea904d4856a4111e157706a89c3343d12175b0fad9be141936169b061d85aec1632175906ac8358c2dfa16030b9287a0c2cfa23b8b866c7c442b9a1dd1042d8316c2cb60c9b0b4d8766c157608070bc385d6454d61dd50ad652d3617e2089b0f4d8326c1336085b0ffd8561c11b647b50f44555362f5a0ce30fff831442e4208dd056e87a0c3fea092d0b71875f2fc9b4e4d3ffa579363e2217551cc65393618021fad0f54826a42b521da9044785fdc3f1a66852a428266c2c761fbb053d82c1c110e0b190bda97e342aee445506a885e1c1ab21d9b0b928596c742e1f110ee857e3617e24b8d069896a342e5a0b2d055c88bac2cc61685207052e36100215f10fb9823cc19e60af30f19834cc2e6608b30b19858ac13560b2b0f35833ac1396158105da9ba346b821e8333a0875f2dd1b08010fb282654d1c21e21059082b0c7ffd5a8d8562834c415620ab911758598c2e4a1579058682ddc1362178511a38ac9413e1448d860082fc4158a1fad057187f2418522571191087bcc13e615f30f19834cc2e661f73056585a2c109608ab0f558562c3b5653d532fa834c415620b7126ca820e4ffea1ea904d4876a4111e1fed0bfb87e341a5a445533428cb9c950a158704cd8326c2c761fbb053d827ec160e088705e38349c163222eb055c85ed42e4a1e850b428598c161a0d131fdf87a242af209c917a885bf416ee15770fb49e302ffeb0c010ba08226c3d360c9b04cd8216c3e761587046d82cec3f8e63f4b9fac7b7c3f1a5700b1fad1d14972a57450427876641122166905428ce82cbeb080106008de44c7422207069082484132a1f653c7a9cbd42e82089b0f4d8326c1336085b0ac38236c3f8e474525ca95d12e5eb0c010fd6826a42b52088f0abb85fdc16ee0d510fc682514a90a0d58bc7acd704502958f5840082b1414020cb1047292dd481eb0c2912b887bcc2be61e330b9987dcc15960d2b065582ccc3c5663b4a5bac5eb419c615f11add982d43ee608f3067982bcc3c6a1e33069985ccc11661f4b0b15826ac16561e6b06758272c132a6a7505da8785411ea1775043687d743e261d7d0f415a9d6180217ad0fd6830542dda0d1d39da85d0411361e9b05cd8326c1336179b042d823ec3ff61587059d8591c3bca47b533da8353c2d1e1f19048e8280cfec167b58448891828f6b1f110ae68a9ac3ba20bd50ad65ced6180277150fd658ed619c61fff0658823943de23e7b05da8b1eaab6b1f6504ca596d610021df1056285eb419c622fb2eaa856043f620a1504f887dcc11e60cf30579878cc1a661733045987bcc3e160a8b0bd987fcc19d609cb0b8c85844132a1f650b768d70419d21e8316158905c1526))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15e904a2855e29fc70c0105f882b8ccdc672e30f26825341a9a16d704078207c133e1f5f0ad69e154baaa43c32de18561c3b0e2c5b064d85a6c1a6a089b04038297c3fb273630410828542e82099505888259411a966e3862b833dc2b5e1fd90bfc8ebbceee172e38fd682b8ceac6081d063e877b4173e0adf2eaa9c80c87865bc33c2a8b16c1a6a095f0fec85eb4e6c608210fd882854132a09650fb285bb496c6169106a885c8419d20bcea5b1cb78486c573638400856043e826f1ca1b1d7e8c3ba20d15042d8326c2df57563b6de87f64f0aa662328b18335c2fee1edf0bf79100aa2c708010bd687eb4baaa720321e18560410421fb1050a9c9142ff25bc304ca825943eca16ed363182874146e782d05af5b18e18021fad3d11859943cca1e1d04ab827b43bde6ba306678d04419d25fa30b4885c82bf471dd1042d8316c1936169b05038201c2faa16ad046a5ae8e1aa279a30ba29768c1936085b1a0887742bb470bf10bad8281c3d121fd50f2c82564e19979a3b3919da8c3b4a157b0bbd8326c3b36095b0b2d835c43ba23fab139c5da8e17e2090330518326c10b61ffb04a387744d2463fab0448833f43eaa16ad0bea8581c3c0e09070b4d8266c3b361f5b05ad85f6c3d1250a386b882f22c1470ae304ad8281c178e0d713b0089ce43b0a0d12b391c57a482461da505428240ca2460c9b0ffd8251cd2460cfd0faa85ab42faa1607068385a6c2f360d3b04dd97e12d2470ae304e687e4c3ea95123849d82aecbf0941238abd85dec19361d9b049d82aec2cb664acb311c7e7c13de7a2384008300417e217ad360183504146216310f1882e041082170905ab8335cbaaa15810fd882854e48a17f90fab9c80c81865dc30b48835442e421597067490f0c2dda1f6504ca96f0e159609cb0f19822cc3de60af333c250f0e158a32fb36705770e3f5a0ae3356199b0c168a6d6d0ee88216c18b60c9b0b4d821ec108e0bc704038589c1a2609cd3b019db0e123a17e9297059b0e3b4a177b0ecd8596c9d056ac3857185c94dada1dd1042d8326c10f60bc70ebc87a1467d574c38af4825e410f60c7b053d8326c2d36099b042d834ec3d7664aca061c2e5cf406478333219b5b4ce85774386b48770c157167438fd682b8c3ba2085b062d8296c2cb60c9b0b4d8266c3b3616fb05038211c158e0bc70693833ec100e15c70bbd8ba043b4a7f830f7683454ec860d130ed182e4c16c576438f968580c186966438fd69b5b43ba2085b062d8296c2cb60c9b0b4d8266c3b361fdb05038211c178e0d27067d8201c2c76177b174087694ff061eed0ff4835a416317f838fd682b8c123a1de510a88344c3e5a39d0a3c1c5eb4170a172530c18565c3ed26d6d0ee88216c1936167b0b7d8281c198a4dc1068a82574147223471efd878cc2dda0acb2ada5860e3e8a768304238326c10b64e83b6b687742ed071fad05718ba04a6060891344187bb4f1060c9b056382f1c3b460d1304e685b0c16fa0c5305b18589c2d3609c6bc41c2eec1ad21f38b441c7eb415c6091d0ef48280c96060c9b05dd832e413860d130be38209c2d361d9b0b5d85cecbf814b03849d82aecbf8153038fd682b8c3ba2085b062d8326c2d36093b055d82f1c19f608070b138344c139a7603048e877943bd20a030b6a85d643efa1f18bb01cbb4416fa16d4b301c78d4ae6253d4bd01c5a441aa217210fb48565ae40709b30ad99880e3c660d330fb9827cccf096c03a201827dc9caa7855042a934b288070801373e939543d3e5d550ac0820842ff27afd3eb8979f417e2366f044d82a6c3d360b9b064d85a6c1336179b0f9d82eec2af61e8704a387b1c144e1e7b046d82cec3f8e16472a248ba04ddfa5efd0f44822b41a8a15ad261087692bdfb17110bc75bbf617e20ae3123082c24ae7a39ab0ad65ebf617e27d711b378358411360a9b0f4d82e6c1936169b04cd85e6c3f360c3b0f9d82eec2af609470f638289c1ab6083b0f3d8581c11b60b3b05fd87f1c2c8e0d712a2487e545d025e7d29be8918416125f3ca9bec2fc42da26d7d0ed2859247b556d7d85f887eb4b8fa0b1930be82a443d121e69045682474106a1ddd0bea585f617e20b090f249f1f2bcfb0d5127ee5b9f62ff24e7dbeb887eb46cde0d61044d87a6c17360c9b04cd85e6c10b608fb0ffd9e1f2f8fb2beb0662571f63f5a1fe905ee87f746e420c35045683312f0fb08db0b238ba04f0227fbd123091ed418ba1de4bfded793417e15fbd86a89bef66cde0d6138569dab2af7b0ac50692893ac1836161b048d878cc2e660ab30fb982ccc6f220bf33c625b6f63e82785d0fcf827dc16ae09ef32ee87a7c2d3e0cb13c2a85b94fbba5c5d0fec85fe418020bf13a9e825442ca20d510ba08226c15361e9b05cd8326c2d36099b0bcd87cec1776157b0ac38251c3d8e0a270f3d8236c16761fc70b2387a2411322e810b6897cf6ae7a15ad04a49c7042f1d573d85718240c3e5a16ad0689876143b4a3a6b194d8270c198a0afd05b1829e46bd608b8ba9edbf743f2a4fdd056785eb41206366f0b308226c15361e9b05cd8326c2d36099b0bcd830ec3d8e1efb0b0387d1c3f8e16471740970f43faa17d50b7e87cb4c7b95c3d8bd687eb415c60d1504ae87f743bba17dd0b7682c64106a0b6304be82ea43e5a0d431d9090002dfbb3e6f05fd53f766cde7bf10bc755f762ff24ee117408591c2f360b9b1b3752f76134a3c012c0487742c7bb1e8337e08780afbbb1f6b0675878cc2e661ef3067999e12cbbb0bf105719597414665edd0f26825342bce16d704078207ca2b95edd860082fc4b1ba1e4104a0827842bc20a89060b8245c11ce62dd0fec87742c5bb085b052d8596c1936099b0ecd8211c178e15c70bc385fe469f558dd8fb082ebc173e1f9f04fb82d5c13de1fd91b378226c3d360c9b04cd8216c3e761587046d82cecb2ba15ad36ae9ce442da276acbeaec779418ba0ad4b6aec2fc41132178f0448877442b926c110f44565762b9a67b50bc7525763e2220e0b8aec912c159d) (ReplayFast.packedGroup 6 0x5a2b3d15df5c42b595a2b84e9828cc107e4f0b21158ecc43b6d422ba252876daf8570c010ef882fc419c651cb0ffc83014140a16050bcb823dc3d5e096f0fb78582417c616a1045b9c72c13a60aa504d2828cc78020aef05e385f1c3f8e0c2727f98326c2d36099b0bcd8354410b61ddb0f4d8336c3ba20b110f8885d046c221e88b8e5dd42c829551cbba658274c154a09a5051987f4c186616a105719cb2c192e1f970b2b8775c106e2eeeb965d8b2ce31616eeb165df32cfb3a16b6be65db32cf3161f3eb665de62c1ac2659cba65c5a84df167f4b064b87e5c2cae1dd7041b9c754ea161716b065c7764d35940cbab80832fafe970bf105719ad2c3c0a0905067b856bc2dde7b4b8fec96d2e2ff226eeb5a5d892cda96750b0fdb831dc1a6e0a7704269422ada97554b20a59e1541a6d554b8fec9c52aca970c010fd687f0480421de4b4a5ce48465223a60b8a5c7eb4ec960c1d20a5c2fc46cde1e9b3eb88266cb509764bbd25834dc3f6a4d2ca325c261415317a4bb8ea831dc197e43ed26965c92e1002444b0bd65892e18021fad0b32879941a3e089f0b5b9d42cc897495d38255112e3c6a5731330197cc4f7a21594b825c2fc4df0a4a850f449fe2e12a208ad0bea5be2e18020ac50fd682e8c17a6498b26c59962c2cca1e650b2b8347c113e0a410b5b8c9ac3bb2685ca6c5dd42c3f6e1fd920c55962e3fb2798aa2c5da62cbd59798b86b08598497c9698b86a89d1ca93171f9738c5d1294196d518bb5e8834d419cd418b869b9ba2afd171fad3eae82352dd170c772745c5adca9a6668aab45db9f42c99668bb73e85984edca0a76ad45c2fc415c616ad04e6971cc2c0e09070b4d8766c3eb617c70bed8b0c2a9170c9b04cd8216c11f61ffb0ac3891843bca47b4a845c7f64dcf9608b86718298c18c67b210ba1988829e17470b0bd6832cc63b233baa385c5eb42c660cb30f1982acc3ed61deb0bd58318c14c6247f064e8a3a29a17601304db5d42e3be20ac5067192fcc3ff20c0505028581418ce1797042b85ddc11ee16af0f57831bc3cde096f0bb787dbc2c120be30ed799fcc15de0bd320058ecc42c660cb30fec9c9143c660ab30bd787dac3bd617ab2fde8298c3e9e1f431df28b392801743530bd793fcc3bb25fbca7f9c7d3c47963f95167259fce109a7bf2a3f9c21c42b717bf38fec9c914d7e76e7d0bd752fce10024ef304c087ca42d4e0a970fbb82bdc3fee160f0f0782c3c2e1e1ef70fec9fbcc109a6e7d0afb834d42d427c18bf79c2b14191e0bd333cc53bce2f5a0ce33cb987db411da09bd0ade876f42fce15d705eb835bc123e1ddf04b68778c3b3e64f33bb985cfac9e70ac505e99a2844f961f6b0675878cc2e6616330f75833cc2fd63b311b658318aeee71f8d066f9f5cc67f663730f2f939541a6a3b313dd48260ac6e708550b5090f52fae75573069a8797c2d421fd921ea555ce13062b211d989f772f2e708010ef89becc11020ae10b7087c9c3d4e0a6706b38279c3fce0a170b0b9af443ece0d35067387f64b0e616a12fde85e9c98e67c7384269b9f2b8e716ad06aa85f5298e7244b068b5d1ce2f0e70ad0ecd82c442cb61dd0ac39c2b143b8a24eb0f818286c1a66168b052c97ef42f4d6fb38bd68338ced660ced0fc18210c18861fd70bcf986cc117e1f8d0b6f85a84fb6708012eaa966cc2b021fb1050a85fd43e5662030455566ce196208e5047a9a384662a0d2ab0d9c20043be20ac505e993f0465b25f24bb59c2b14c3266dd306ab82ebc133e0b9f0fcf827dc16ae09ef042f82f4c3fb26bd30b509c5741aa27e330b308300417e20ae3299982c2496660c9b044d877ec140e0bc71bd585d043f2a76010689877442f821d85183c52cce10b65efd0ee854cce18025533064d87e6c10b61dd105e09df4c1521553385f885d6c2df61dfb050387a243f2a08ad0ba285f54cda647d2bf19c300417e20ae30b56950cc1936175b0b7d877ec140e0bc7298887e54ec020a030bea8344c19420d150ee685834d6595433860082fc43f36085b0ee882f043c920a913be987c846cde1e9b3df88266c3e4a3daabbe9c30042e820bf93df851f4e3f5a5311394a85f52d7a754d30b509c5741aa25c3505889c2b4ed5a366eb6e9d474cd3a679d338e985bdc135e56d2bce9c325c3f2e56d2b4e9c2a3c2dde56d2b8e9d7b4c158951d385628775c3c3e1f3f2f69c2f4c894a3b31161397d4aada716a1236959b4e2c1a2738a369d0d4cd6a6639305629934c174a1e570ff785c7c193e0bd323a988fecfaa654d38b669fd4ac9a77855225282a7c3c6e0cbf041f9ee4c2d9a40d2b069c7d04f0b940d38fec9fd4eafda366eafa9c58cc63b21e331664877acf6a60a62a3a9c766448957b538bd6821b457d16b538562857bc2ebe175705e99129286a708553c365f54e10021df105f882b142f5a0ce33dc985e943f4a0c9f04ca82f4ceff20acb0f658272c3c6a0d351b25878cc2e6608b30af787bcc3e160a8b060d82d2c15e61feb12b88318c14c615f104f88350c2e861f3106098342414a616450b2982d245bfe1f490f4182c142cfa171911dc829643d121fd9046787c44b8697b93bc2a9ce4cf0da44a50baf5ce4e894a1fd9229658e4e10021df10bd687a042fa21fd10b1b9ee84c7421f730b79887fc3c660ab304d58206c61a161938400877c419c60ba3042687e34de261e810be887f4418621ff106048355c11ae16a131d096e843ee608f30f1a834d43c660d330f9585aac16567ea10b8a85dd44f721f13047a5824e196248e10658823942ee96f13840082b142f5a6e130bd287e9418ca1eef05f79644c3f9225710f79827cc3c660d330565822ac3d5609950b4a823c43c6a7ea0ac89c5a843be2099505658272c3c6608b30f7982bcc97f16e138b5093f8a9c270d5104a299c8aac27159706a882514e9857a138400877c418360a1b0b0d8246c3c660d330b9982acc3ee6084b0ac582fcc2de20cb10f9882ac45e0e0d09041c830844d8d6013869a906a280270d3104b482ae2bfc7)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x84706238326c2d360bbb063d9b61c3af21da50f428cc6adb0f0ae30b9282d14bb815587857185fa413460cbd05bc821ec19360c3b0f6382c6416c609c30b9c8c6aadd0f1fad0fdd829ec148e77433b6151a1e3f5a618504cd829ec148e15c729e08ba04b9094287a4438799c19ee15af3ca085bbc1466366f044d8326c2af61fd93bb85221e3f5a0ae3288382074183a1fbd043e831f43c260c170ef682b14b60e79850f9f56c1e14661fd91b378598411360a9b0f4d8326c2d36099b042d87fec2b0e1efb348382b7c3f1a5084b483c5bd41a2a45e111c65441e158a1fad0571957ec143a161d0b218790c12860a13048b82fb4dbf60a33063b833e4195e366f0b308226c15361e9b064d85a6c13360bbb0f638356c18f61efb0b0387d1c11b673f505b197f8c2dea0d19048c989eaeff70801060094fec2e82082105f48560416f20cb1397054fee10021f412009856043f6263a0b6fdc2b14197e09f9063b557ee158a42fb051987f4c186651fb054f827e42d6d51fb860082fc415c672fb068987f1c13361e9b3d7d827842bc24bdcbd7dcd9bcb5f70ac5357dc34dc13f20a8eb97dc2b14107e09f90edb50bee17e20ae3227d87934129a15e704078207cf45544fba07d822dc1a6e16b7055385a843fb24e8b20a5503ee158a09f9067c87f6497764fbb334291c14a90a099b05ad858ec3f760a7b04fd8571cdf0a4a852f568561c2f0e0c9b0ecd85d1c178e165b203d9c5ec151e414ab8bdc30043f5a0ae31b3787aa4135215a90ed4831043fda0b77058c9832cc4f615a30bb1855e4138621aab13dc2fc412060d152c3d87a241a8a09510456855e4186a16a30f01561ee17e20b090b42825c41172166305bc501ee18021fad0b3287994c8954fbb860082fc43c82094104f085784162e61eb0ee852eee18021fad341d829942cca1e650bb38595c3d5e0a4104f685fb4153e162f0fc685fbc2d42423b2b5d9c4ec68225fa3231d825441936095b04b855aee3be20bf1057185c94128a0b4506a28333c1a260b1304e6934ecbf4608d50b4887fec100e0c07064d85a6c3b36175b0ec38276c124e1e890ad68faac653609890fe6834c42cfa633b05d887ec464420d09047287bcc3c66795ab19ddd084c7420bfd0679888443d054d3b85f88240c3e2216d10f4487d6c2d3616070fa38b9aae2776e3b139c94d6c1936463b0b6896a2adc7715cd0b428a9ac3b4a56c10403518ee1206157b0ffd8251c3b4a0cd50f4282a1419f9423b85f882f1c2f8e0c27064d85a6c2f361ffb0b038336cff164caab41dc30043f5a78db2f2d87aa413521da90bc0831042bda0a8f05bb821343f1a55db216d9076c178e17c7064d85a6c18760d5b058c825c412c60d450abc5576e10f664db064d87c443cb60c3b05dd87ac416320d63055c5076e15c642db236d855e42d460d130f428c60c4ef546db857185c94168a0d450689825c41386301b04ad50b6e16f209790f318258c2e4a0b192224822e2c9b7087b2a45829eaf1b70c0105f882b8c13c215e105f0876043f020b170ee8821343f1a085b062d8326c2d3616fb050382f1c19f60807313554d6e15c62739064d855ec2b0e1da51e35856b2eab70ae30b9282d14c04216b8bcadc7ffc3ee60acb0695832ac15e209950566827d42ee95e5baa699b9f4155e0bf11b378226c15361e9b3eb88326c2d36099b06438776c2c0e08db2b4588d7c1a5a09cd0ae68f8ccd38a1e88bc2dc2b1411c21f270f538299c1ace09e70ff38585c194e09f9068b828ccaf371fd923d49b9f28f371df1056293a6c11c209090f9387a9c14ce0d6704f387f9c2c2e499b066c82b642f4e1da73ccdc354411224bdd37de5266e2d420ca738ea92fcc13a609a505199e62c1a2d4e9b860082fc481d67fab06a082d0417a20a310b18878c41262088906448215c2fae0a3705c082104e1361ea51e0082f1c19360bbb396087a5ae1370ac5388d878dc17a6631b056287f64ce361f17358d91292ce371f1705628ecc49e166b1b856c8565c3d2e08912d7558c6e3fb20ac5248d82b642b2e1e9706a8822443ba20c5b0b4d85eec17f272c0a48ddd42c3e2d711b85d19b5b4abd64feb0fec82b142ff261eb0ee887c5c2d425aeb05ea986142baa15970ed68266c15b2158704438291c2b8e60d3064d834345d020bc7066b8238c3ec65d55390195ef4e642736305cb828543f627a02a7f5c2b14109a1f8d0f8b9d42c19b20ad90acb85fe41aa21dd1042d8326c108e75eb0b9287d14a60575ebba6199d0aabd71fd925759861413361fbb057d8571c2ff272c136b5587ae10b60a5b0b2d8326c13361d9b042382f1c2b8e178717408941ab5d70d5139b58774295d70ac50571821343f1a1f17378982b642b2e1e9706a88774410b60c5b064d85a6c140e0bc704039d804e0d60d12a075c300417e21e4104a0827842bc21de105f082a242d120c17048b87f649cd5736b842d8596c19361d9b05e385e1c51cd6d6ba8b585a6c3b0e28e7104082f1cca960c9b0ffd8251cd2960cd4a8b5c201c1a8e694b056a833542d9a654aa735c774410b60c5b064d85a6c140e084705e3822ec100e746b05d3589aefd1609cd0b568344c2faa686b068a5d1ae3f5a0ae338358344cc0d6091d3435c7cb410060834b835c27343efa0ad4b035c5df43cd21e98bfd5c3004158a1fad30958336415b21e250492827142f8a6dab0532859943cca15af040f8347c113e77acb6d5dc6ac192e08f7067b8203c1a1e16a1069b9e62c812a0a8eb8d5c7eb415c6472b235587ef410fa0a7d04899daae179e1e4f1f37975c28d570bf1057185a84a9561e0506828563c6cde0891044d8326c3e763a6aa655c7a242b9a2a6aaa55cd9bc11361e9b064d8266c10b61fc73f0a8f004ae564f2b2ba887d3cf316082ea795c263cf3160b4eab95c5fe4c2e24e7ca395c2fc415c61e4d04a68353417be1fdf04e78313c11221fad06a88774410b60c5b064d85a6c140e08470403820d415aa0a032180584ae17e20ae33e1587934129a0ad70407831bc103e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4858af7bca51c16316ef78ba8919dcff0a46f7337bc7d841aad46f7bb3b9abdcb5ef1f6104f75abde17f252f6a57bc21c4f42572f79f379de62a5ef0ac530bb94ddc19b20ad90fb082b3c2f1e0ae31b378226c3d36159b2cbb8326c13361d9b04e882a142cd21f3b05dd855ec3f8e1dbb0ed2856643e8a09450689830e42b265ac0a9bbd39dc158a1f610ed78217c17a61fd90f5a87adc2d42366f38ae965de3d36099b3c2c8e0443e8a3d66b0bbd39dc3ec20ac5042f827e43d6d4e778f5a95f72ecef1f1f0bcf96ea4d7f146778bd68338c3ffe0b153b1b85e0c3f060843062187f8c142e1e170feb830dc3e1e08ef0f8f85f7c167e163f0b9487f64158a48b70fbc830942c4a16a1056293adc10ee09f92ddb828cc117d5bb78562827e4117e084d2edb828d41a6a6e7d06af576de3d6a6e7d06af8d9bc1aca089b0f4d8e834129e0c9b04cd859f4150a1669284487cec167608990b4c53ade158a44b7043b827e419f208bf04579aade6cde089b0f4d82e6c1936099b0bcd87b1c3f8e16471740952de11c673210fb1512de158a0a33045f827e410ed48b7b7f89dcdc117e61b3043b502de13e249e905dc57cde3f1a08773ed985b7aee6f17f9043b85a846cde089b0f4d82e6c1936099b0bcd9f6cc3d8e1fc70b2385b7c5d021f8d3b08554de10021deb0f198782c3f160bf905428dbbc780226ef04a2822bc460e0bb9049085ba2ec6f0ac50bd68338c3ffe4a5704de856f43b7a17bd040985f9c102e15d705eb8243c1ade091f0eef834fc18da096d0ef1830fc2e524dd7066c82b643c4a092506128773c2c9e47d70bdb85a84d7ad47d7851a834d4f3361e5eb5ebc20042d061f6b0675878cc2e661633067987b2cfa214dd7a3ab8cfec3b9e46d72f6b85edc766264f30b1985cfc3c660a330fb593d5c13055ed78562858944f961f6b0f19858cca28146d785629b35c3ef217b704fc833e42e7e172f05198251455fe164eb66bd535c2e7e64f30bdb5535e10020a330bdb93d5c13061f6b0675878cc2e6616330f79833cc3d9625713e8853d5e146a0d3527799162c3cbd4757856287664c2ae09d305e9877142c4a0d250b9f85a842ff217b738ab9155c3fb27ded272a5155e146a09830fb5878cc6b7636fab8abd2fcc146a4d54b0abc9f2c3ed61e330f0582a2c2f6e3d192b2bc2b143d8a1ef9067c8216458561ee8a52bc7ffcb04e0a3f0f1f8779c17ce1ed704eb8283c14de166f050f8577cfc4e1fd92dcb5a15e8c022170a42bd8e14b3097057860087eb41ad2096923425fe5ec8aa6426afcbc352c16961e330b99858cc3de60cf332b85ee5e3ffe4ac0adcbc2fc43f5a0ae30fff85a8486a6165f2cd38573c196a48e7330b859846cde0bb7044d82a6c3d360b9b3f738326c2d36099b0bcd85fe41876157b0ffd8321c3d8e083b0f7d8581c3e8e0b27046d87f1c2c8e64272f828ba043b4a6117304b82d8c17260d130ee18247410061ed3055685a143d11609785f882b8c12066b170f5182a8c181a0a0d0f018344c186a1d8511005ac5e15c60a4d16d382fc43f5a0ae30b518328c3ea608d3048e834543fd209e5061a82c642da20a5d1230825242da961178fd682b8c3ec608e305c99cc841a2676e7343c5985e2e4a1f25065282a9417e21fad0fff859846cde0bb7044d82a6c3d36159b05cd8326c2d36099b0ecd85e6c3ff60c870f638289c1ab61e7b0b0387c1c3e8e08db0fe385c1c2c8e7ee717409479c2da21f110f44823143b9266c132f38247413860b630aee85f74186965e78fd68240c3dda16c305be8780cddc2221aa8f3c2fc448c20b0927735fb9e158a1fff222e824fa9dcf2e813d735db9e3f5a1eed0f2e87fa416317ae78fd682b8c89ce0b450b698334c3ce21f6305b18770c1786091d0bda82934122a170ca273c7eb415c60d1338b38331291cf0ac50fd682b8c3ffe1f793f3385c94154a0bb704fc833e4127e0b2f0b30835846cde0d4505a28cb1c11361e9b05cd87c441936099b0bcd87fec3d8e0a270fe38591c1a262e8138b3c270c179a0b633b01885eafccf5c670f6885b44158a1fff1b3782edc11361e9b04fc8326c1336093f0abd87f1c48c25f0516555719e17e20ac50fd682b8c3ffe366f05db8226c15361e9b05cd827e419f20c9b0b4d8266c2f36093f05978216c2af61ec705938236c3f8e1647321397c145d021dd10ed287c443d0a1e89068985a8c155a1ed305b18200c5ef559a78fff8d9bc176e089b054d87a6c2b360c9b0b4d8266c3b36085b05dd855ec3d8e1ddb0b5d85b1c11b60b3b0fe3876ecc84e54a70f9287864d84e16d122565529e17e20ae3209387c648a4e6c270b6887c44968e1e893fb0830e42e8a0d59048c877a42c321603068992c9c2d4a0993045c52c9e15c61fff0ed282e4cf0aa44a5049f82d8c11c61da30f068303417914527856287ffc13f20cf9049f82cbcbe0a6127955592d1a824f089136135f89e158a1fff066c82b642b9e0a4f0b508d9bc86a6089b0f4d8597c1936099b04488216c11b664273613c3544196a1dd0ba13c586419320d58b213c2fc41a521e290f445609e2e521eb526a39751ca31660130ef782d7c2eae1df70fd78257c14be17af057382fe43fb25347051982b14120616a10b30835846cde4d0b044d82a6c3d360b9b272a8326c2d36099b0bcd833e43f36085b061d87cec1776157b0ac38251c3d8e0a270b5d879ec3df616070fa38236c16760bfb0fe38591c125e4b950fca8ba049dc2544939a385b44968e40c7058c85fa41a2a5b950bea5031e17e21fad05718240c2cd20d69057e82a44123a16490f249a1ac72f54b4784a28c3aae68f7391377e54d1e158a175f05e985a84f3155d478f939804c3ead4d47860082fc4158a085523cd87de4184a0a250b1287b14f0b6428706a082d04146216310f1882224191217d7051b87f64158a0ae30f8b827e419f21e3705cb828cc8d0e6e8704cd82dec3f8e558733c385af43b860d693ba182eec2f760c9b0b4d821ec138e42db05b185a8c2cf23da6b3c3c7eb4123a) (ReplayFast.packedGroup 6 0x24eb06388348c185a17530ffa828545f0e64e1051287ee2e5bf08010ef89b57c3fa208310aeb87f5c16021d973c6f9d8dc3e1a76e0bc6fcc16c2b560d3304858212c5f0e7340b06fc7c343f1a4677182d826ac3b5617ab3ee79b3843c6617330559834bc3ee615f30659832c44ae23b311103827c2dabf715f0ed38d9bc1136159b064d8766c17761dbb061c9097ae2bf16a11b378226c2b360c9b0ecd82eec3d8e1dbb061c9097c2c9e094f0ac6919dc60b6207b042787e34e79d425f84e196b02f8bf08010bd687ffc3e520ca9055485aa42d4e09a7044b82a5c3eee0af70ffb8303c2c1e1e0f058785c3c3c02176d0647828cccede0c3d0bfc9467c19b21677173785ca413360b7b1b378226c2b360c9b0ecd9dabc17761dbb061c82a14b58209c314f75467e158a21bb0ba885ca4ebde469f049b833e43aee7eaf0b3b51a7e9bde2e6f04cd8236c16761ebb05bd87f1c2e4e0937056282b8cf23e15c512b8827cc1a66084b1b378226c19361ec7338f87694128a1f450ebb8344c3b7209c30fe182d8ace3f172537f787e3417ee731f23f9875dae63f15e905f88d9bc11360c9b061d82c642d0a1e890f2892d1ce84e1f18bc8fd247c3aee76af0b3b5247e17e20ac5067195fbc160a172537f787c343f1a0bf7043885a143d1208ad2b77878cc3f160c1b16f7856e4818224eb0f98821143f8616f1060998b0411e60cf30466834cc2e6617b30ff9833ac189215830abe85842dfdf6d6f103390224c71d57ef8ed285d1417e208db0f44826245bde1e330fb99de643e1a1f8d05fb821c46f5d4defbcf7825daebdf0a35069a93b84f8e615f6bcf7c2b14edc21f0d0fc6824dc17ee5f6f3377875dc2f0a25c70438878ccaddf1f731bd759bbe3be20bf105718b9bc133608db0f6d87f1c9ede172505a2835141a261e890589826243b9a241718d3834243c660bb10fb985bc41a620d490b88859dabedf0ac50ae28b0ca9edf16773bb7c2a1453c242ceb3b7c5ca42ff2536f0f869cdbc96df15b52bcd5cdbebade15f6a9b7c24dcdade15f70ac6975be2d424352b6b7c56d4fbd94d6f856287ffc17460bd3069e999bc134e0a970bbb87ddc15ee0c0f058785ca4158a093704fc82e343fb26e44b337c5eb419c6786f0fc18210c2fc61fe3050b87f5c14da0d6d0f718578ca8de47c1233b551be158a1ed90b9a98ebaf0df486f0ba896f048ced486fa03787ffc176e1db73bd7501be2ea25ecebfd7d543c2be26faf84f8832c4440d77af8f5b85ca4196e0c77055387edc3e2e744f39d7c7c34a75f17512c1358ebe8f8217a30ef585fac694e1e330b9982e84f09d65af846d82cec3d760b7b155597e12935f1fad04818767415f961af928082a62835f178f3f57cebbced5d5eaf8b949babe75de0b4f3b57c2fc4150a16692a57876941a8a366f044d87a6c1936099b0f9d8236c16761e89044c85c448c9554af84a289bbac95f1669064882a62f15f5e610684562be1a960b4b0f1985ccc2c660cf32057c9b44cb9d7f2f86a59c614bf2d6f2f8562858a49a5d772f8ba8919dc3ffe432ea397c5ca43ffe159f046f834d4a89e46770b4682eda865f158d05db5f4be166a752f2c2787ada9a5f086132675d4be158a0b350b149e53a8a5f25710f4687bcc3c661deb05318318c184616231edf5f8be9a0a1f62af17c5ca4831e1d8d069b5d8be10021df1372e857c4f45f3a9904f8568be2f5a1ef30af9878cc2e661f6b0ef5876ac18c60a630fa1891fcd0ae16ecb217c2b8c11361e9b064d8266c2af61fc71e008f69ac05f0801268085eb2ff9f158705c38326c1336084705e38571ca9a147cf8bd685bb43e7a6eb904d552f3e3ca20bc8b9e7c238c15c61fd93bb898082fb9f17ab055995384b8b94dcfb38285694c60a4784b2e7c2004158a16293290990442be149cf8b19832cc3c660ab30ef585eacf6415ecf869e91e3add9f08010b108be1aed9f0c0105f887694130a74270f4482c64115a08a1285154b3e10026ccf0ef850b3e150a166927f45733e2cd20b18b667c342412221f490b609863ac99f158d36075133ed29e45013ca75633ec69e0b5eb467c2b14187a305b05b1826ac2f5622fb0f638271c3c660ab3067c8326c2d361f730659832bc1136087b0bdd9dfeac69f0bf1051985d8c3d8e15c7064d8266c2eb60b8723c28fe02f29f453113689c43ad29f09ab0ed585eac3c6617330559829cc2be60cb321275393e158a1dc504128589449d64c4f0b0d8246c2e660ab3059982fcc849f26d1242c5f13e2f5a089d0b8e82ce2989f278705625d13e131a418eaa27c7ffc187e163f2c275e13e2c664b8eac27d6e3c60b609ab0ed585eac3c6617330559829cc2be60cb31e109dfdaaf1f17e7050b9af428f1f0b8d3b1b5ee3e3b1a57f6adc7daa3c8a623c20a5c7c57cc7656770ea9c7c22342b6d638f85f88236c16f6098705c3908843d11758f8bfc877e4155d658f8ef882b1419c616c50622829141a12487906095863e88c20ac4a0c7dbbdc78021fc704cd87a6cad1d768f8af482c62ad1f17513d47919dcb5ed7a8f9b37919dcff096a8f8562914c4a91e0d2512758306c12361e330559829cc17e64858aa47c338ce21e3b2b0f7982fcce6c21e33055987dac12366b00a047c2f4c10bd7f0f856285914185a1ec8a787dd21413dd770f8400831cc3ce615f304b585dac19d60cd114e0921643afa0983386087ff42b0250213dfb5d43e1a460c12aa87c5bcc1566081b063191fdc14c5690f8400824843dd1710f8671914c48c1e1e33053987dac90b20b8305f99cd842afa3ba8a307c7bcc183679f6ad07c2dec170e2e610ed682fc415c678591c0885b4c42cd6c0f8400877c42e6a5ab118a89d544bb422c3b056885fc453021589392596d041442158105289cf04126577f79d9592162afef0ac505e99215a8fef1e2316bf5efde3be20d090ff08a6043ea20935052858fde3ee616f310ff878cc1566081b05318cbfc6cfd65f785238571c470179f7867192164b6a23e9aa4fbc7dcc19e61e330b9987bcc3ce6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9540fae0d71743e62207aeae0c57643b9d95c185199ed2bcb831f6104cf6970733821f0d0ec6be706197e0a9f0f9fab503338308010ef882b14d4ba450104d5876ac175617ab0f1985ccc11660ab30fb985fcc1a960d2b0ef5857cc2c36092b0659895c5858217b10438876c42b020bb5068482cc4b8ba0ac165608dce41649cac185628338c2d8a084504dc889fc18261f13043170b0610021df10562827c42de20cc10ac083085e9821f8511a87d3067bf61df105628338c8a0209ab0ad5876ac3c660d330b9987dcc1a961deb0425857cc2c360b25108085c141826790106847030615627c4ec060c5eb416ba0b230fdc77d06f46a0c12cfa0c217dde83fd413b1b8c16c3fb209ab0ed585eac3c661733055987dcc2be60cb34da06ed064ae23b3161a066d062d42366f053b87a6c4ae2099b61a087f1c155e758f1e0097abb86830ac5067c947fbfa831735112d820bc169e09d923ff6b5062e524b50e6a0c2b1419b20ad90b6c9dbfc105d954185628274c2c4a24eb0b0d85ccc1666a9410f9f832fd1701a941d8a087d84173e81410fdb6c5077c820c770fb0a05043f3da1418b948a81d130181419d9885634f0a9be418bfcac103bc8308010ef89393c4da20ad1066894b3c2b1229812b826590618021fad0fff87aa413521da90ad385a5c19ee080f05078343c111e0c416820830f5e8824dff05d1828cc2ff2b0415e20c7c34189a1f8d04fb834dd5b0217f6c620c5a84cf09f441856287de4d5f60ac505d1828cd60821f8d069b833e416ee1fd9058c830ec1936087b05e39076b6083172976c0741077f02a0412f1782a3b40830a330bfc85ca43fb2e280dfc0c7c357702db81056282a3c17a671ff278598fdc13ee178d069b85fdc8a5e39e70b509f7fb77035afb6dc0c3134a75e09f6f5c0f2e0414664dfee5c0fce051703172933ff7ce062e521fd9568074e06720e2e60c9c0e40042e6de3818b94a8e063fb24fbb44c060e06ab0e09c733c385a6c2f767742f6c0c7f651301ad81a9bf8c16b9b030bd104538355c2e52d5818bfca20032b037fa1044d79606166a9c00d2c0c7ffcee5e159ec2c0c95c4fbfdf9818fff8567ce3fe093eccc0c78cc1315e981abcc85e7d90020876c4c0e4605c5020ba50b7b9cbdb23031f290bbb82bdcb8f279fec0c0efa04ff0a4e76df40c2c555d021577640085cdb5d0390016b40834db1d031ea734ff85e9b6d03090f500075a063d6a5a0f04cd87a6c2c760c010fd68d9bc3d5209a95a8082c635503168d600072a061002158d06b29f73c13e22f4b0f4a78a0618021fad4000a0c0414ca166506b38595c123ee481051a9683c133615fb2787834d52e01e481cc409063c2d6e158d04f782ad4d90a5a0ecc40c30f43d6a5a0f04cd857ec2b8e0b950fb18238c13de0d43182d826ac3b5617ab0f1985ccc15661f730565834ac2be60cb37380a5c0680f61deef380c3595560217ef0ad1858bc2d6edb018ac68ecc44ae2437ed580c2004111a16b71d9887a54142a158106588de6c3e9a0cf4c180c30043f5a4e770f54826a43d6aad01869ba540413ee5ef75a80c30f42b1a418eca80c7af4bdede5018ac287df42d31c501856285eb419c6162927279a53cea5e96014a0089b442c6609330599878cc1a66173306a582f2c3ed60d1b0b45857cc11161dcb0b0dab0042e3235c1760091f3b2c0317ad0539859cc12e60d730f19834cc11660ab30f7987c2c2b960c1b0be582c6c2e9616eb0b8cab0046b8247cf0ac182d742afa2416ce00c32357001ec0185aeb800358030ac50bd682c742e3a224732c782c9328030ad106688d60410220c1104c88c88370035d5524fb902bb30030ac50b129e15350030a453f00720062b1a77fec400d5ffc831e737f0f5a9104320031d9927bf78006654e66e0d000d1ffc3b9dc001bc6297173000308f70f5795e643b5e28413bffd063cafff0c3d3b7059ffedbfe7bfea3ffc2064edfd7bff8fb0957fce5ed6bff840082a04e3fe1f66a9ffc20043d0271ff06ab5f7fe3d1a78c50af85b7fe2dee4dff85479c7fcff0955ff85d2827bce3fe0a9ebcffdf17c3ded59ffb8ff9f17ad3ff081936bf527feadfe71ff858a935baa3ff08010ef89f73c13e21db10bd8939c29dff1f0d309f5dbfe17f256ff8fff93dfc2c6e0d17045f85cfc127e17510b94829dc2b1a4677182d826ac3b5617ab0f1985ccc15661f730af9832cc4ae23b313fbf9babc86fe0aaebfbfc2a943fa6642f1b3753dfeff2e6d7ebbbfc2b142f5a0ce30fc18210c188608af067c97cdae6ff158d29c754dfefb9e1f31367050dfe158a0cf937d797172daff0bf1056287ffc2ea22e6f04cd8236c3db60bdb059d87aec16f61fc72f82901fc187e163f0ef387b5c176e158d3dcb87694128a1745059787a2419f209892e3f509fe158a16f932b8571fe8cee305b04d5876ac2f561e330b9982acc3ee615f306598b1044ae23b312870501fe17e27a3f0b929f6fcef321f8d26df82cdc130a366f0b3087a24153643bf0b4d8356c1ae143bf845692f3afb7f5e3f32df9aadc9b7f1f0d233b830f4e63d65bf8400877c48d7e1fd104188575c3fae0b010ecb99afc3e1a4677182d9e37c13562b2531a059afe3d6a5a0ea35fdde6410020ac50f8687e348cee0c3d379f85f9c142e0d01043385b9c60b6087104d582eac3c6608b30fb98762c2d4209f131d085714156208393c6f5bcfe2f5a0ce3389f9f4fc3f060843062185b7cbe6e0871044a8ecc42fea2a8904995f4fec27e0bf11b378226c15360c9b0b4d830ec1ab6164f04c28ae9ced9d713f8b97822bcc27f305b306f87cc4fb9d5e3f8562833e42b1a4677061e9cc7c150a1e8ebd1fc2fc415c61da505c2825143e8a1745068987a2416261dcd04c49e0fc187a46770f869de62f07f0ac53bcc87c343f1a467735ef9cb7c19f208670b97822bc3b2e0d2f182d8de6c1a620d490b8887a3ad7bf1df105628338c2e2e0ca70adb87cdc2f6e0877182d856ac3b560d330b99821cc1816090b0425822ac3e3615f30b0d834241826) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd49144c0626478142169ef8c8c7ffc181ee81170c8646474d22c690f0c8c76d43deda191f7488225c3eee1e0f7408a4a458a220936f748fda443baef0910fb0a3c43ed23a6916348b20459642e6918ac687edb4d230ba35b8871a473e22f0914d4887ca43d4ee410cd48c2fc415c61fff494887814120a15af6450859bb25231fff578885ca539220ba5057b8227dfe220a9ece48f92442e1e171f065fb204414661f0d6a48c5fe52923cfe11b37792462f5aa89105768327c1466be410f86831349de60ab6d448c7d84f3fefee151e07c24610021fff0b4087a043f2e1ed7041b858ddfe23c8110519b7c463e1abe40cf88c7ad43ffeaf1186078307d70418f1185d194ffd6e231fff668882e943cae09af0ff78307c3c3e171f0b94ab444162a1eb52bec924841a6a15ef055b8763c112216a15e8891d4c69564bdcde88c5a848ea608cf11fd97ef35a231f610f7773446e3fecb210fb082d5d4a21d51184ab8347d8a2216b6d288c7add8a230ac50fff827e53c2209e70ffb8207c2bbe1ddf0fef8267d27821f0d0bc687d7d7c224f0b31fb968bd9541be11a28085a85eb819e11d708bb8463ec21d9ed708c843c3ffe80217b08de6456c23a0216b08d6bddbb821f0d7e08826ac3b5617ab0f1985ccc15661f730af9832cc4ae21f615908c5a8410025c5d04f887cc4196220eb36907f0468a0285e0de08c320d2f81dc1185628338c2f0a087111a3902dc164a0cb10691b7d032823e3210b77790462dee9640d208c5eb42dda15ab06998242c2d161ee90b2c7a046162a59fed408d6bddc641c8118fffabf84162a9fe1700894ebc13ade0118fffa0044a75e1ed6c008e9605d3c258273797831db3fc31fff29d78779b5fc3799147f073f872b0240cac7f0c7ffd67c20bd1064b87e5c2cae0ad70f6b8775c106e0d570b1b85fe4189aedc16be085d5c146a9720d9f0e5905a7c31f617af064f8618364af73b9068f863ffe15df7190820fbfbc37971043d831ec1936169b0f638311c2f8e54b6faf0c7ffc2b3e09ef05cf8267c16ae1f9f48f061786e3feb8210fb087e7dd3c199e1860bba683d3c353af05cf82ebc133e172920c787ad5fdc191e1eee0bfb84146a15b57d9085a7bfdc31f0d7770879bca75e1daef770c2b15f1c20cd9056c87b643c4a09250612b6b8575c2467705d78767d35c1bae1a33b827bbb5c3467706ab66b87f9c20a330b94919dcff0a0acf0bc785fe45cde099b1b378296caea25088fe70d19dc13ee1f67042f9debc2e524677056785e3c10be6ff105fc82a14a95e16a13fd7878bbf1c30ac57ad08355c13de0baf04fb8767c3ececda10ba885ca43f6a8f610f4f87e353e820bd304fc98fdcb45e4f0b12b885a84ec5d8f61856285bd546c20acf0eeca2d8417460a33370987de419f21e2f1737825142bd262d9441062d86158a9f410b26827e4190e77053b5968d86158a1d9976b0a7d0417a609f92297a4983dac30ac505718240c17460a33370987de419f21e2f0fec8b9bc133608db059d832ec16f6098705c382d1c3f8e1e27044cb4985f4c216850ed282d141a2609c3330095e6c935e0afd1b37859841ad2311b054d82d8c2d361e790b3c829e418f642dafd30c2fc415c61e8906a2876943d0a0d130656856b4dcfa17cce930f608417e192618562a7d0413f216a11cc960986158a83a16dd0af6843c5e0cf92c5782c957f42a7a10ec8b11843c661f730b508e1eb88c30ce30b1987c2c13161f8b060d88d1d3b4246e1136885c6410723aa106588304c69aa1ef5044987b94d1c1bfa185628338c3e6208850b7887dcc3c66098b0fc58306c1072750f1d5069e863be20d091c0087bcc564a40aeedd0c2b1419c616f905589fcbc164a16f10f8285c143ee61e33060da7684182583a18438878bd7b4342cf1516ad6833b431df10f798202cf15dcda19df59debd3e81f5a18ba8919db6b4342cf04cd82cec1976089905429ddbc2cd264af72808f8cb334316ef4fa07a68618020bf10fff87904128208e104f085784151208a70b3382f9c102e1e17048ba2a843e1a8ea1058a94ebb1d430ac50473831342f1a0b170f7382a9c17a609f930458e79c939e081b055985bcd954316a142c062a87f9420cd90b9487ad525434bdd61509c7fde641c2a1858b85fe49f75fca1d650828d5e64271ff67e082c5b594394a10573bcc84e3fe0b170adab3f03294308557d9082c548352158d05537e2863d6acfc0dc50c2fc415c6a3c10f0282415914316ef0519b8f03e143176704ab856bc103e089f61e0957fb81435af70562bec8417a21f97056b8775c106e0d574b90831342c6ef0210b8b65c86158a17174390bc0842c6d8721855ab3f03f643e2214e10bc88417460a334590b2c863ec20b9ec590ecc85e6431f6104736cc8746421fdf04cfb8c86189a93c0d190f80843e1a0c4d0fc68efac109a1f9f05d791cbcfa5e17f90fec85a841ac216611b378226c15361e9b05cd8326c2d36099b0bcd87e6c3e760bbb0abd8561c128e1ec7051385aec3cf61607046d82cec17f61fc70b2387e545d02b6210f5a93f8b6c430ac5067c878bced5e1f1930938c93417e26efd0b6882a44818e168505249d56c3b49f2218fb08267c10bea8213bd778886158a09d305e9858941a4a6a5d7610a70863ec20b56f610c7d8411cee4210f868efac9c9e17290f5a93bcbc843dfc17fe0b370388431fff0acf85634ec6db8218fb0a9603b043776f0542859a4c35da821f81082b1390432e6f4410c266ccb5df02184fc9ee3b604371ff041f828ccf6e1e021c9e0a80863ec21f9ee010c7ffd00431f610acf7ff0617be1fdf49e077f063ffe166f05b7833bd2781cfc18bfcb5f031f830b177ce07df063caee381064f75f061746bdc0cbe0c2b143b8a08250b12893ac989e0c1b0b0d8246c3c661733055982ecc3ee60b3305f9b79032783e5c16ee078f062e527b4ad1e0fe70587830a335f2060f06166a44cf62806f7061466e380eee0d01155a819dc1cae085bbbdb8309b526e76b7061466e280e6e0c2b1417a6) (ReplayFast.packedGroup 6 0x15bd0ede82ef42f7a15d706b78247c18da096d0bdbba027dc220b1538ff85cfc146617296004828d41a6a579b0f2f700277c82c5f10fec87c343f1a0cdf4ef88ecc54fe215830fb59f7743c661e0b05459595b4fe30ac50ee2858941a4a67210fb9823cc3c660d331b7d8d3542f9608e50b4887ad4af36366f0f2f8226c3caa0c9b0bf088d9b3be31633049982ccc3c660d330b9987dcc1216168b0af99595d1881c5f1eae0ada030be30bf10571b07c43c0a09050fcb826bc2b5e0cb768f89c7fd9141d1f1856282ebd282209f96b08707c7b1620b155358a7dc4156ee4d138ff8c16c2e7a163d04d5856ac3b564b010f19834cc2e660acb05e58242c2d16088b0ee58586c2d6edc710519a4bc5be22c2f0c978c28d41a6a17296fb870bc62d4217295f2087f643f1a90010adb85cdc3d6a0ce37fb882f94142a17e50f8a85e54af3609b737dc82cdc2e320c1317378ca9c14a6099b0f74825ec17f61e0713d787ae43f2a7f8b06627fdc63d2a0d656fb8d5e6c136d9f71840085eb586e20ba50bd287e9410ca0c650f8082db56da20d3d064f828cc2ff2eb710b50b2dc3d6e31f0d0f5abdf0396e317290f5a95e6c2bded4d1069a895c479361e94e1b8c3004158a1fad72689c7fc60b6173d049e858f4135615ab0ed585eac3c660d330b9982acc2d661f73050582b2c1a560d1b0ad9821cc1816090b0b45822ac3d5609eb0af98222c2c360cb312b8893ac7662bc710532859943cca09ed054f828cc2ff217510b94af9043fb21f0d0fc6b0d0484fe17ef0b17b00043d8a0bc56238828d42e060d350f1a877bd9f624e1306676f1c7d8e2dc71c7e087c35de81ec718519ad1c42b1a08011ea4877c368e30ac50fbc87b14178a0cf95bd8711c610021df1703898e854f620cb10f9882ba42b020d09050a87a542e420a751a9d781c610021f710fd88de6c2b020c690472877043d2a09f53e8273ec74f621fb105d8b9ec36f6317510ac687ed59761e7b18fc8a90434f6308010ef898e8419621f310ac0834242f220a155f5872ec62e52be410fec87e35200283b106979fabc109dc3b1f4e882b8b07631eb55cd887dc43f620bb134878de6c1312b5b10b8c8f7d36b63174f1d778b9bc133608db04c382e1c3f8efa60dcd8c20043be263a1065887cc42b020d09050aafac42f2216c905fa9b9f414ea16cf069a87a537d630ce33f8787b2418261f2304168e7fc14ea0c750b3a87a5411061e92d358c20043be21e810be887f441862165729ffb93442c6e305b0519826ac2b561dab0f19834cc2e661f730695822ac2c36171766c08338c3e1a1f8d31d08235c112a0a950bba85fd417ea08f50f2987c4c5501d8b1b37bba2c331630c4d43907a2c6158a90b105d2827bd50220a9f05e9b544321630ac57b68830f43ec21eef6ee087c343d6e8f310fbc85fe4811eced0c798c20642e520ac579988274c17a616250692893ad782299a10fc687f643d3e9801257b906bc3c5df331856285eb419c6eed14cd0828cc3f1a084d0f4fa374517a21e2f04388e4ed97a20b856f1887f144ae21ef304f9857cc17e61e33069985ccc15660b8b068d8212c2b16091b406091f3c163ac0c1041c82ee41a460c1321d492dbc2d3dde31840085eb419c60a39601882b3c3e8a8431561899c85a062e5810fb9823cc19e60b230691878cc1a66173323e78782c183620070bd982c6c3ce6171d058e8304c5f0e6ecf0fa88c68414020910d618c9b443d4209330f99834cc1166090b04258762c5f0e2ffac218c338c15c693e117378266c3f8e0d1305898304c1a4616a16818d9c84816e1f734cc0820e3806317ad0ecca6f4527c216a1339087dcc11e60cf30f19834cc2e66098b0fc582cac16960839406091f3c2e3a1f1d6e0866f470782169f413085e3b97a33aef1e9362f47fba2e3d10ecc8e4eceede178ef1e8c2b3c4a7615e9316cb2083fba308a505a282b8c5cde89d104cd8270c65d58dd1856282b8c19f21e2f0fec8ebbc5cde099b046d8261c170e1fc75f68ba746168a0d1304e1a27462cc2366f044d8326c18761ec705b1859e413467057058c6fb463b4a16850f5abe983dda30ac504fcad8439da3c51152e09d63beda3ad1172686db46158a1eef43688327c17a6b251055b61b46158a0ba30519af9043e1a1f8d055ba73442e6a16290430980bc7d7616cb0f65834cc2e660b2b0f399f41415a19cd1856285ca496de1eb50bfc92fcc144ad4d18af7834d4a609e4d1d468ba34349a3e81110877134747c20bd374287e3462ddef9c0dc68c345c194e98d185e9b1443d1a3175168686a34618020bf10b2085a24134e99e0e868c2b1512a209d305e98589449d6161b0b9982ccd1ea20a974e10bc9448ced8f51f4a882c54f8be46770f86b65442e52db5145a885bbc107ef9c0eda8c2b8c3c2609130ff38775d2a818b51f1a88299c1ace09e70b0bb5603c6a30ae36ea8ab54414261613041ba5503baa316570ad78207d5281ad51faa887e5c15aecd80faa8c2fc415c6c55154a087934129a4370e2a8c2fc415c61e050482a5703b2a31fff621082edbd2a3210f3cc899bdda7c18951840082b143ffeba510b4082f443f2e1657056b87b5c3bae08374b288355c3b6aa1910b8b827e42c6e0c4d67e065946162a71ff233b858dc3e1a0a3366c06e9463ffe9251054b8275d38420b1529d7bc9462b1a1f16d928c2b1413f2a690c928c7ffdb8a21e0f051fb2c84162ae69129d77714617e20ae30fffa21443c9a094d0ffb8207c2bbe1fdf0b94ba144162a71ff29d7820fc3e1a0a3321b87a146133e1db76288a8f8310a30ac50fffa764543221f7967c887ddc181e170f740887bdc2e52093704fcaee44191dcf918562ae0842e52ab9105338585d37221f670653827e41a2ebb9185198313547019b91858a9e16ca315ab918fb0bd784e3fe80110f86bc28417e20ae37ec887814120a9dc0fec8fe7041466d4916ac067646146a578f48c887de5e322b8210b94876d42b6a899138ffa00443e1af0a14cc8833bd71419991fce0828cc2ba2))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc9b0bcd878cc11660c3b0b2387e2c14d6b3690f9e83474123a1de92e676cda62f5a1fad04ae8357416ba091d3280879a4ed1e1e2eeeb4d140413561dab0bd5878cc2e660ab30fb9857cc1966b210f2b4dc7fc197ecd415cc4615a63f5a0ae30fff826f43f7a087d053e8244c3fce1e1f059f828fc2ea20ac50fdbaf9a419b20ad93b556f9a6158ae4d165909c7fdef52093d0b1e8c16c3e7ef0c904d5856ac3b5617ab0fc687f643c660d330b9982acc15be16b30fb98282c15960d2b068d856cc10e60c0b0485822ac3d5609eb0af98586c1966537f5da0893ac76621ec505e285be43e5ec4710b81878d59f6237ff05e7661a7d352f0690f0f82cfd25521fb6f834f81a43fde17df4954876dbc0d3ffa90b7b87c3d25520d36ffd4fbea43cae0c37495487c5bdf531fff6bd4858fc183eb7a8fbd4f8aa41589b7a9c9549c213af53172963d48785ded520aa6e3d4c20643fb28ba905d2856bc3e3e089f2d7b9c7fd47818ba98fb0a0ea4135e0b1f0b8f9bfc4cffe0ba35f2060ea617e20ae346d487814120a0baf4ae09c7fdf1a18da985fca56a42f06f6a9063b656a6158ab989056cae6a578526ff140c06e6a6e3fecd410519a0603d3530801056287ffc150208e10f9387a9c14ce0d6704f38779c3fcefea98b0bae62419b20ad90bd387d843ece6bff23ff7daa6158a1fff495482e9416ce1e570b7b826bc3fde0c1f0f0f85c7d98120ad90b9482fe4dfe267ff05d1a850325530bf9615478aa62db2173d726870aa618020ac50fd687ffdc8520cd9056c85b643db21e250612bc2a43d5209a90ad385a5c19ee080f05078343c111eeb810eda827dce3feba2905477c2a63f5a0ae34f94820743f7a087d053e8784c12260c170beb9daab3e531fff6b9485b5c2bbe17290fb0ac084133dd7298fffbb0a556521e3f05f38275c2cde0a1f0ae7b0084162a49fed594c300417e2d92905a0858c43c620889051b8565d38420b1538ff878dc1466ad290ac69295b5a530c3d182dbf78413561dab0bd582e5c3c661733055987dcc2be60cb36d80764a618020bf16b14827842bc20a89048bba684150617294950876d42b6a08e705738c16c135617ab0f1982acc2d421f730565832cd9501d629ed14856bc113e5af7058a9c7fcabfeba298519ac103b4530bf10571b88a4e3fef8d10519a48a43c0a090571e0648a7a922a140f114c7d843f3e0baf5e1485ca55b81bc298fcf85ca4dfe267fef614c205c17ae0d6f048f834fc3b9e1f6124ff8767bc85317ad067187ffd6b9290295814826f42b7a1dbd05de85ef4102e0bd767646c0a7c9a20c3d7014640a617bef248f014c300417e21fff5be482d04146216310f1887c24111209d70beb828dd0291b7c98fffbef24147e87c90f9f9c7fd964187c98519bd723f7930ae30fffa4f25eb920a33041985f4c3c7e0be70b378287c5ddd93c9856287ffdbb920be7049f9c7fc13f2ae10eee4fb724162ef8d0f6e4c2b14e3fe09f97990bd843eb930ba36ae46d726121e9640eae4c300417e21fff7264828d523920b410518858c43c621f0904448322413ae0bd70beb828dd429191c98bd68338c3ffefcc97924b9b242b7a1dbd05de85ef4102ecec986b78247c1a7e0c6d04b6ba024187de6c985f887ffdc9a29ac9054482f9c122ecfc0cd64c7ffde5921e3f0b378287d1c91f2c98fd682b8d731216430f218584d40420d352c677f3263f5a0ae30fff820743c260913060b828fd96420d3504af85ca48295e4c98fd687ffd2a92081d04de8305c2fae0a3f6da8b9344187aa0c97864c95c42be617330ed58c16d9641a0c98fb082e7c60b6093d0b1e85cf4135615ab0ed585eac3c660d330b9982acc2d661f73050582b2c1a560d1b0ad98302c121608ab0f55827ac2be6161b06598ecc4e1e21f636ea4aaa0415be15a36d8087cbbba930ac50f6282f142df20cf90f978568c2b1ac471056f655263f5af2495ca482874122e0a374a486e52618020bf10fffbf92416820a310b18878c43e12088904eb82f5d4293e4d1061ea052744929c20ff24c7ffd54920c3f05f3859bc143ee4d14724f008460b609ab0ed585eac3c661733055987dcc2be60cb30fff9aaddb6020b2ed524c2fc573120a897c507c9263ffe15e70b6b8577c3fbeb988d124c2b14e3fe093d0b1e85cf460b61e3704d5856ac3b560bab0bd5828cc2ff21e33069985ccc11660ab30b5987dcc14160acb06958346c2b66087306058242c11561eab04f5857cc2c36092b0659893ac3e2e3b3112b8ace243e1a1f8d5da0909fc19ae0b97600087b14178ac471051a85cd41a6a1e350b81b3ec43eae17290fec9584b671317290fec87ad4158acd89067c82e5d59126e8704cd82dec3f8e838169c07362610021df1554082ed419ae7fcf05d682d342b1a60933d179717373130bf10571b42243c9a094d04f382b5c3fee1fef040f8777c2fbee4d178449c7fc127a163d0b9e8c16c107e09ab0ad5876ac2f560a330f19834cc2e660ab30b5987dcc14160acb06958346c2b660c0b0485822ac3d5609eb0af98586c196624eb6444876dc7662257152449f5c42e5209acd644c7eb42b0e0b87064d8266c108e15c73f17997db49130ac50f8687e357682427f0fafb00043d8a0bc5623872226146a17292ff27c226158ac4d104cf742261002a08904c0a9343411317ad0671be42419da1f8304218310c142e1fd7047787c7c3ec2179f38ff822fc146608770bfc87ad42ea217290fecba6043e1a1f8d0426919dc2dbe0c3d56849ddfc75dea30997378266c11b6098705c387f1df4c2c3b116556b42676620895054a858cc12661e330699834ac115608f50bb885fd3f21308010ef8b302411020a81067082b842dc21ee105338359c2fce0d017268b78243ece98b15c6882b13bc130ac5058a9c7fc2c7a305b0b9e8345c135615ab0ed5828cc3c660d330b9985fe41796090b0b458586c2e521fd94740b88242e067e011d5c83163c4130ac5067187ad4af360ce706b287954df720d0354008304b981317ad0671a17c411da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xce30fffbde643ff20c0505028319c2cce0857047b85abc3d5e0c6f0537879bc12de176f0fb7a3e643b5e71ff0577828cd9f320c3d182d85fe4135615ab0bd5878cc1a660ab30fb982b2c10960cb30b94af9043fb21f0d0fc68213410de08b71d98b7e6588b20a35069a9afcb88b31eb504008ebbd46120c2f0438856e4c7420cb10ac087da4142a1f4f0f4a8b9bc1aca099b0bd78296caea2098eefccc2b1419f20c2f3f578263b9f3373af5f2063e66162a25cafbccc2b143ffe98690f86b8e643d4e15a70b4b85bdc141e090f0f878223d6b920c250fb0827ddd3c271ff5e2082a3bc7330c0105f882b143ffeec990b208250411c20a890b4482d9c17ce0817060b8785c122ee9a1514c8239def5271ff049e858f460b60b1704d5856ac3b5617ab0fc6878cc1a661733055982a9c3dce16b30fb98282c15960d2b068d856cc1816090b045587aac13d615f30b0d832cca6fe25715da0893ac76621ec505e285be588e20a35069a82b9c3fb217293c6d68a66158a0c4d0bc682c5c154e1ee704fcaf843d9330c0105f887ffdbe320b410518858c43c620889064487c9c3cae09d705eb85f5c186e0a370fb082d5ce3fe1e370fc687c5c19ae53af0562830f54492305b061294dfbbe330ac50fffb0c6413ce1fef040f8577c3bbe0bdf0bef87f7de4920cd9056c87b64184a09cf062785ca417f21f6104cf9d8dce3fe083f051998b649dfe1db6e18cc2b143ffe991905d28359c143e091f068f87c7c113eb9890f6c830943ec209ef3b1b957fc60b61f8d0b5b94dfc2fdd9919856285eb419c61fff42b4be86419da17830fc18210c148608ef06b6858fd73120cd9056c85b64124a09c5061285f3c129efde90b9485e7caa6e0c4d0431822fbf4331fff400c830fc3c7e1de70b378307c3ffe0819401082b143ffe0b157cc085fe43fb290010ae782b65c9a2305b04d5876ac2f561e330b9982acc3ee615f306599fe5c3ffe366f05db8226c3d36bb41064d8266c165e1f3b046d82cec3f8e08992f82b4984149d80198562a8fa412ce09af0b0f85c7d73120cd9056c82494119e1d8f0b94ab444162acbe9064f828cc2ff2366f0f5a83544bf7a7bf0e5f4c34f42d42166106b092f9486a615b50af768fa6158adde90533bfaa3fbd30b1538ff9dbfbbbd30bf10571a17a43c0a09050677ae62419b2172920229c7fc2dde0a332da5617a6158ab4e9058a9c7fdcad20a330fc6b07a418ee17b75cc4bdea419b20ad92580a4e0383d30ac50bd68338c103217f95374856f43b7a0bbd0bde834fc18da096d62f882b65d011a6e98562a8ba515d2c37174f08336415b2305b480094dfc3d9d8ae9856287b7ca6fe305b726887b64b04da2e9856287eb415c60c250512ae625c9a216430f218250c3dbe3dbb34676d3a6158af8e95cc487e7c18ee0c4d4c68832fbf1d30ac5066c82b642db21e2504e2830943ec21fad0f5b8767c3f3e0acf0bc7ba784187add69042f85fe43f1a1e9f0b508d9bcce42089b05cd87dcc15e6) (ReplayFast.packedGroup 1 0x400ab5641302177752686b56610021df1056287ffd22b21e8105e887824114e0c970fcb8595c15ae1ed70eeb820dd73120cd9056c85b64132efde9337b645663be2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 9 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩, ⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 15 (by decide))⟩⟩, ⟨(sz.holeEC 16 (by decide)), ⟨(sz.holeEC 17 (by decide)), (sz.holeEC 20 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scStep1C 7 (by decide)), (sz.scPropC 8 0 (by decide))⟩, ⟨(sz.scIncC 9 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scIncC 13 4 (by decide))⟩⟩, ⟨(sz.scPropC 14 3 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scIncC 15 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩, ⟨(sz.scPropC 16 3 (by decide)), ⟨(sz.scIncC 16 4 (by decide)), (sz.scPropC 16 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scIncC 17 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), (sz.scPropC 18 4 (by decide))⟩⟩, ⟨(sz.scPropC 19 4 (by decide)), ⟨(sz.scCapC 20 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103)) (b22 : f 22 = false) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b68 : f 68 = true) (b72 : f 72 = true) (b76 : f 76 = false) (b84 : f 84 = true) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 85, 90, 113, 137, 145, 152, 169, 181, 193, 207] := by
    by_contra hno
    have : (pos 22 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 68 ||| neg 72 ||| pos 76 ||| neg 84 ||| neg 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 137 ||| 2 ^ 145 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h137 : (2 ^ 137 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h85, h90, h113, h137, h145, h152, h169, h181, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b42 b45 b56 b68 b72 b76 b84 b90 b96 b103
