import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9866109059) (leaf 13087334531))) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))))) (.fork (.fork (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 11545744547843)))) (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 1105927))))) (.fork (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (leaf 40134926082057)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207))))) (.fork (.fork (.fork (leaf 92919001325703) (leaf 110511187370119)) (.fork (leaf 110512261111943) (.fork (leaf 92919001391241) (leaf 110511187435657)))) (.fork (.fork (leaf 110512261177481) (.fork (leaf 118482109704489460334379140) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 118482109776551452888604804) (leaf 1138699)))))) (.fork (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 85221614641283) (leaf 1155085)))) (.fork (.fork (leaf 42333143932933) (leaf 42334217674757)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)) (.fork (leaf 119691183188135269071143044) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044590043146) (.fork (leaf 114908697043081) (leaf 114909770817673)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 29139004465157) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 117110136316053))) (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))))) (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 47830836387863)) (.fork (leaf 47830433718279) (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 1253401) (leaf 48929945346069)))) (.fork (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48930482233353))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 119309428007049)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 10403078283)))) (.fork (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 121506572230797))) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 105014032031895) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))))) (.fork (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893777) (leaf 123708011454621)))) (.fork (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))) (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))) (.fork (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))) (.fork (leaf 99517413531813) (.fork (leaf 125905692598437) (leaf 125906229469349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 25841275035655)))) (.fork (.fork (leaf 56628003282983) (leaf 56627600613383)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 100617059360903)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 1384489)))) (.fork (.fork (leaf 26940786663461) (.fork (leaf 57727649128485) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826474012186542088) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128105521160329)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 33538124849165)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059277) (.fork (leaf 130303739125901) (leaf 130304812884133)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130304812884109) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 34637770743847) (.fork (leaf 61027123585067) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307114532419996565646))) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622125)))))) (.fork (.fork (.fork (.fork (leaf 35737416622121) (leaf 35737416605737)) (.fork (leaf 91882494582086001678942224) (.fork (leaf 106114751783057) (leaf 132504104607919)))) (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661720085)))) (.fork (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 105015642841239) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))) (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))) (.fork (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 66524816023593))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))))) (.fork (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 136902151184565)))) (.fork (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))) (.fork (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592305)))))) (.fork (.fork (.fork (.fork (leaf 4362592289) (leaf 8657575999)) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905)))) (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 4362477601) (leaf 8657575985))))) (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225))) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 12953526449))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348))) (.fork (leaf 125908377215173) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))) (.fork (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127008023109831) (.fork (leaf 118211393151111) (leaf 127008023044231)))) (.fork (.fork (leaf 137221566956385805480247430) (.fork (leaf 1646665) (leaf 44535120453701))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 119310502125705) (leaf 137826103698209809360273604)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 44535388921925) (leaf 59928551710789))))) (.fork (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)))))) (.fork (.fork (.fork (.fork (leaf 1695823) (leaf 61028331806795)) (.fork (leaf 44535523139599) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 43435743043599) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))) (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 1712209) (leaf 44535523156041))) (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132505178595473) (leaf 132506252353737)) (.fork (leaf 123709085524113) (.fork (leaf 132505178546321) (leaf 132506252353681)))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730)) (.fork (leaf 121510330785989) (.fork (leaf 121510330785941) (leaf 117112149942421))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)))))) (.fork (.fork (.fork (.fork (leaf 122610110881943) (leaf 135804250415303)) (.fork (leaf 119311441649815) (.fork (leaf 122609976631495) (leaf 135804653068499)))) (.fork (.fork (leaf 122609976631447) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769))) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 119311441666201))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622493385) (leaf 123709622493337)) (.fork (leaf 123709622395033) (.fork (leaf 1794139) (leaf 67626206978075)))) (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))))) (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 139103053717661))) (.fork (leaf 143870437670901272314216604) (.fork (leaf 143871470702081848601313436) (leaf 143871470688569400049107100)))))) (.fork (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418639)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 105785658228184424664121374) (leaf 123710025162959)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))))) (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 140202699579599) (.fork (leaf 122609976598687) (leaf 140202699579551)))) (.fork (.fork (leaf 123710025212113) (.fork (leaf 141302345490649) (leaf 123710025113761))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500755017)))))) (.fork (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (leaf 136905372803303)) (.fork (leaf 132506789404873) (.fork (leaf 132506789404841) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 132506789159081) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 59930162339885) (leaf 68726792233005)))) (.fork (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174039094307952623788))))) (.fork (.fork (.fork (leaf 1957999) (leaf 69826438291535)) (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702)))) (.fork (.fork (leaf 110621361578709332567834670) (.fork (leaf 140203907735783) (leaf 132507192058063))) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727)))))) (.fork (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710744885116767158446)) (.fork (leaf 132507192107241) (.fork (leaf 132507192107217) (leaf 141303419363537)))) (.fork (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))) (.fork (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))) (.fork (leaf 68727597867061) (.fork (leaf 66528306044981) (leaf 68727329300533))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69827109511271))))) (.fork (.fork (.fork (leaf 69827109511255) (leaf 66528440279127)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 136905775308983) (leaf 140204310323415)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528306077785)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))))) (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723)))) (.fork (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459))) (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 8255135803) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816699) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 114852675792886373586534460)))))) (.fork (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 70927023825015) (.fork (leaf 70927023825007) (leaf 69827243729007))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358904001) (.fork (leaf 141304358772929) (leaf 141304224686273)))) (.fork (.fork (leaf 141304224555201) (leaf 141303419248833)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4227333))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227341)))))) (.fork (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4227349) (leaf 4243733)))) (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))))) (.fork (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))))) (.fork (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373)))) (.fork (.fork (leaf 4243757) (.fork (leaf 4309293) (leaf 4358445))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4227377)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4227393) (leaf 4292929))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015))))) (.fork (.fork (.fork (leaf 4260167) (leaf 4342087)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342093) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4227409) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4211031) (leaf 4260183))))) (.fork (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4325725) (.fork (leaf 4211039) (leaf 4260191)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))) (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055)))) (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449))))) (.fork (.fork (.fork (leaf 4260217) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4505993) (.fork (leaf 4424077) (leaf 4440461)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469)))))) (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4489631)))) (.fork (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424105) (leaf 4473257)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4440499) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424121) (.fork (leaf 4473273) (leaf 4424125)))))) (.fork (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751))))) (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533)))) (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424157) (leaf 4424161))))) (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))))) (.fork (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4424177) (leaf 4456945)))) (.fork (.fork (leaf 4489713) (.fork (leaf 4506097) (leaf 4555249))) (.fork (leaf 4424181) (.fork (leaf 4407799) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))) (.fork (.fork (.fork (leaf 11275427880) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 12214951990) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))) (.fork (leaf 14698020880) (.fork (leaf 123154966773776) (leaf 9664552976)))))) (.fork (.fork (.fork (.fork (leaf 15771762704) (leaf 131951059927056)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 16107044883)))))) (.fork (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 100065759117336) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 131951596797976) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 11274616867) (leaf 11275624488)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))) (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))))) (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 745507) (leaf 1794083))) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 876579)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 94569274638376) (leaf 95668786282536)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 116559507521576) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736)))) (.fork (.fork (leaf 15771959336) (.fork (leaf 131952670539816) (leaf 11275231272))) (.fork (leaf 16308830248) (.fork (leaf 95669054717996) (leaf 98967589650476)))))) (.fork (.fork (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 131952938975276) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 116559910174766))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 131953073193006) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 100067638165556) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 15772057652) (leaf 131953475846196))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 116560447045686) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355))) (.fork (leaf 14228611156) (.fork (leaf 1794107) (leaf 1531995)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (.fork (leaf 14227767363) (leaf 14228676692))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 113263120072776) (leaf 116561655005256)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 15772270670) (.fork (leaf 131955220676686) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 16309141582) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680)))))) (.fork (.fork (.fork (.fork (leaf 876635) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xab20852205230439969fed51644ab924ec7c728fff2ac821488148c10e65a7fb545912ae493b29e09a22a98034c10a77a0fff2ab6955bcaafa0720072301ca00e540e5b072f21cc50e640dff2a9a1553d15fd5212aada556e2ab7955d4a510d53429e095556aa7d54b8aada556f04ab955b1148f54b6a9861d32aaa41de2a9bc3fdaaac2d3c1056301fe81c5e0e97077781f000fa20fde2a828fbb87ff81ff80e380e9f03be01f140fac0fe703fca6539aa9e8afeaa750fff25b504a425bc43ffc1df4d3c11c8f0fff2a9715459148c0645298021ff80e380e9f03be03be80f8a07c603eb03f9c0fe807fc0398a6539aa7488b6a9b10fff03b13387d09dc0af704abcf8eaa970291c0a44091b298021cc2a96d53ac3e943ffcaa46d4de048d8246835820720072301ca00e55536e0ff40ff6071783a5c1dde07c003e883f781cbcd288675b2123012af5412aa0207f803fd03fd81c5e0718074b83bbc0f8007d103e903f781cbcb4ff294433ad912ae0856075fa13b815ef3e3a1ffe53bf2a6195378a9d654e8451f94c01a60854f569e081fd2a79553480e44b6369c3f0fff29e083be80f8c54ec2a6c0762a60c4b6a87ff83eb9a782395aa9c60e47039481cb80e6153221ffe53c1077d01f180ff9531e1ffe0ffe69e08e668398a1cc81bff52121ffe0fda47ff83dad09e01c7ba9810fff072381ca41cac072e039801cc51ccc06450d661530072d43ffca78207f42a600fda87ff81d41a7821c861ffe549569e081ff80e380e9f03be01f140fac0fe72a5681d8996d484ee04ab813589f1cd300457b994eaa55a4a38358c419d0d4086a246a3a1a841a8c06a4036b037181b9e0d76035b037d8877885622a4d15160477c1865165c0455059fb3a74243418651ffe0720072301ca00e540e5b0398a1cc81bfe54846a3e3509d21828ddb46a783538e3e41c899ccc84ee04ab826b89f1cd300457bcf5aaa14226b8a60085612a3a21ac50d4206a038f91c7c435021a891a8e86a546a721a841a8c06a403530353c1aac06c00362036581b3e06d2036b037181b9e0de606ff01ad81b0c0df603650376ca898858c044d02cfd08c88596030ca151818acd31a42ba02979180c15aa0c3285460477a10e0a88a8a1b0242d336830ca1491a86a543f062b22cb8d0ec18650c4c18a94283218141136093f02322271d08a8136a168e86194282031590b32542b063f217d10bcc097f6b630b4745ed0686e98e418650e48d405297034f6d146e051e026a81898a7a6858c2a051504d0d408d47435081a901b9e06b602d0a1664477d50442548395e14f4396842cb0373d0d4206b429e188ef8358a35990d4206a4082499eb82b08395da7788a37028f01354a7e2858c044d14fcd0d4206a029fa21ac91a8c0d57035cd3c2a550840086ab01ae256654fbd165d4cbea7c653eb0477a1156989c1ad10d6a86b64350835180d4806b106cd532583502351d0d4206a4035881ad811de8a37a78906196970228dc0a3c04d529e9a2c5c982a315a0b448dcf437421ba50d420d46035201a800d680d57035c83598254853c20477a2cb808ab4c5211352b32135e0ac7a60134b61452d3009452871897118276c1cb4d37d42c602268a74e0400430cb2a65a74686a1041d81be408c88d6643520369c0dd20524670b0b3f828d14e8408c884560200245b254cc18650a8c06b14359235991ace86a106a301a900d4c0d8f036601be41aae06b906d70371c1bf60da7037481aa811fccacc459fa216da120063e062b327940c6884d9060302978968e8ae70e4b0e4fa99821468a680083f299a818650a8c046444470226c1c9cd35c42ce018f8090a08ef435a235bd0d420d4f06ab035e80d880dfa037e010e018acd3601d299d8885e7018d109888c060943040069a92286c11de86b4435aa1a841a8c06a806e7d343a9a6a373d0d4206b40d3288ef820021865167e8b17062b21be50df486a106a301aa00dca085b441f5318830ca1ac51acc86a1035201ad00df206e90477a2cba74f4474c59fc121008c208ef435a21a8654cd4c5811de86b4435aa1ad90d420d46035201ac41b340d4703648393d080088ae02322226c104c84d9020f09ce85f302f7e227416700ae815a6167e8ace15d7045505975313a9880464a9880119137ba1ac608009b69435081aa01b9e085b459fa20f8159c04864575a631c6bbc3ffc0ff887f84563873085a3a3ffca5c08b6605b3816d0176e071a071b83a6c1d3c077a07c303e9c0fe207fc43fc21cc10c8a091b0838a37990d4206a0297201e31927610670ec308561b4101d85a4363efaa57a8a47245294b401fec074c03bc01f040fa40fdf072f34a216f8a98e242448245a79643ffc1236091a253d21c801c8c07280395039581cb607314399039981bfe4e665b410395d15ee04ee9ce551e6293c94a21a4f85281694281914a55052b143b701ee898041e12a55a52ab474314a9472b439bca54a391e98044be4439cd2a5877701f4098041e2a0800d28e694fa1048a27c0857a4fd040045a3b4a450a500529052b02d780b625294057f12d3e8e242bf8a034d15a96d1513e09a7a160a93f54a1c96f0c93b03c3144f857e549fa9b274a020ecac93b0eab0400440f0207c98041c221fff49fe0ef145f21df545c20ee24c021e1d0b4745b502dae601c255ca4d48525070f81c440e820e86076f01ee01f3e07d903ed0395910ac51e71d6f040047ff9491d103c085f0475811d80e00870203830386c0e200e2e038c238d81c748e3f1adb219140d588d5b435721a840d4c0d4f06eb81be40dd40deb08609169515f60e26690d82158703c3ffca3f85208691281c800e420e46072381ca00e52072a072d81cb81cbe07314733037fc6d040e576913271f10d408d4746a721a840d480d4f06e7837981bec0ddb086082bfa2d2d486c39143ffca42a871e03a901df81f1e07d807f583fe8a4343ffa116d3f4610ac0ec7690b229ea7e8c10b03f0d30856d04513e03ee01c480ee00f76074381f800f940744042b1479c3ae41fe81fec0e2f074b81d301dde07c003e883f781cbc885628f38ebf8809336741bec86a406a3947d00e9807789dd70fff032281ff80e380e9f03a801df00f8a07d607f381cc510ac076242774f59820023ffc0af2517f68c93476908240e0e077d23bfc1c8e8645a3270fff28ea01cc510ac0762457bceea820022d1d0c8a51bf4294014a40e220e8603dd01f400fb40e5668e313d207cb4215815ee3ade11de86b443508373c71383e6ea35c88eb023b01c011c7e35b643562356d0d5c86a103530353c1bae06f90375037ac21831696a33607200390839180e500729039501cb81cbe07320733037fc6d040e57457b81c8909e8060e25f73dff830cb464d0c52062a0753821581d8e8af78831513ea2870ff6071781c601d2e074c077781de00f8007d103e903f781cbc8856075fb46012024c84b27cd0fbb857bceb6a8ab145ec9b264a601e2d51704322945cd0e220e8603dd01f40a2da395a980407244384515987ff83ff81f5d2dba08008b4768aca14a00a520a5603ed02d780b620786649d83add969e4b6846e7a1a840d6808ef680d227ae5b3d30080f1c513ea291040047ff810481c1c0778477d23bfc1c8e87654322944f892760771442b8755a60101e280f080f0e439cabf29b4113aec9d7a074403b8ced9853d144d513dc0e7e076d83df8a26c4c021e0f3989982d512d43a103b7c0f720f9e2897330887cd530083c2d447d08140441039b01cf80e925120442b0399d15ee04ee189c820fd4f3d300839c41001168ecfe342470124409240926049381c141cde076e03bb03bb81dec0efe05af816c8a0448579284483b99a16c0ece686794068a20608ef5b6b06b4a880a1a86812c1b400de206f911b5a18650a8c06e84374a1ba91bac8d46035201a981a9e0d9706d70371c0de00dde037c0356c1bd406d5052f12d310c4c0505058d01491a1c40af70eab083f042b01d95a0a0d0d64e3f8180417d485f643b5217c5173d4342185e84e2230e82e780ed4850e4276444d82a30275ca09684f404f5919b894fe4c2603ba2c6a872d086e84374a35180d480d5706d70377814bc0bb602fb271fca03a0ad7444d1e60a854a275c146c0a3b2825a13d08cd804c1443781dd172d08dcf4350d06c830cb4068a11808ef435a21ad51ade86a106a30353c0d5806c403690373c1bcc0d8e037901bf00b42c5a5631d81101a1200bea463d05f1830ca2f380980105318ad086f0503919b0260d2a80a0d4d077280d141e811de886f0503813050d8886c54350835180df206e8723506b443508373c8174275c146c0a3b2825a13d0205ec66c06e7a13050d42086f035a1304c477c18650a8c504a44eb87a518cdc4c2602ca94095a05005a1435081ba10dd286f906a301a9018ac8dae06e38377816340a5e2825a13d013d60bb602fb271fc0ee8889a15af4e190eab501a0f4a218650a8c5025435081ad00da00db7036f01be40a8a391a437421ba91bac8d4603530353c0de00dea036a940a018ac8505029222bdc0eaa877442ca8226834a804644457050e830ca189817bc739a0d580dcf09a885a2a7f281d9592760755441fd019830ca15180c642f3e11bf302a0c1c09db02ea13fec1dcc9ded455d8fe143a708afe033d219f1191c0c9703ba21a301a6c06991cb42b100184e8c26437430f241dae8d4603b5213c01b2e089b663f061967f4840bd1b9e86e9435081a900df20dde05db017d917d68bde02f8031590ed08bce02684fe686f521a980dd440be3f583b3a10ac4fd10eab4fd84380838680e2c4fd9442b13f6d13be385e627218af9daf4c021c1f4fd0260103c5c0ec807890e7492de109dd360e12ae4fca473703b681dd64c221dcf4fc267e324b3c15ee1cd215ee085603ad03afa7cb53ef49f788f7f042b13e683ad43a5a62bc11950c30cf9d42c2016140e9407f007f50b0fd10ac04ee189c83f19157618af276c020fc54bccfa74417817a1b3ac946c54bc853202aaa1a050d048c8e0324019e81a35386a9f2608560c57cf9982774dbba7caa275c9c324c221d77281418874ed783a713e4010ac1cd2116c04ee9b4d0b4747ff93e0916ce0e3703fe21fe10e60864505638da089c3c3efa08008fff27bb13d650822074c43a821c850c8a0ac71b4113ac43a2410011ffe081e040f8219811d60476038021c611c74c8a5145281914088086ac46ada1ab90d4206a606a78375c0df206ea06f5843048b4a8afb270c8e2682b08e57820022d1d1ffe4f474294014a40f7407d003e923eb91cac8ac7048d819149e924e721f2d0afb02ed47ad87ff93cf50ef08efa4723a2b1c123606451b41136ec3b8c3ffc9de48a7a275883fbc0ff287c107ef839791facb43e2795136316f8a8489048b0430511de985d1bb50aba02b001f910f6889df278081eb110fe083f09e8a21f89b7a86a054eba1748173e06a10346234691a36ac1c4369032380c90064a0653019580cc00cd7033d01a08196e066a034e0af1408c0888e26e7928490a488a1730094eff16904dbd8a252211c084206464324a1931191c064a064d034bc0d380d1e270baadda773a40491bec86a406a393ba90c8a13d11cbd0fff0398a10b07dfc3ffc9d6ccebb277001cc51236194e98434ebd276e0395d0ac2da0a1236194e1b41130887dbce5309e8ca0554e4c4da817e60a0500bc40beb49e8a21380d4086a246a3a3539729806a106a301a901a9e06d2036881bc81bec0ddb1c6b851203330b3860e5cceb71f750fff03e321ca51eee994e6d050fff03fca39791f768ac66dcb0fff273903ff80ea00efa03e303eb80fe80ff70398b2da9123604d604ab936ed15741acb455f9306274e42cfd1436474e1ffe0fda42be0d0f8107e0fff26dea946c53ae85d205cf81a311a348d1b560e232380c90064a0653019580cc00cd7033d01a08196e066a034e0af141ed6846044470df341eb6cdcf09e8a21f80d40ca124c0221a840b18059689150645270c81c841c8e0729072b01cb81cbe0e66072d339996c6d399692761c9212ae09ae2711a24380a380a3e1f1e21ad10d6a86b646b7a1a841a8c06a406a781b001b2c0ddf06f3036680dca06f206a381b241bb406fc0860820fc0af84e450d658460c3964154015764dbd528d8a75d0d18ac1c46470227c0cac046044470df341c9e8e4e6716817d917d6b6c10a24071fc333036a6425804ea820022cec104c840045a3a20f8083c0aef425923068877d36ed15741acb455f4e15a49d9ac487ff81ff10ff0ce190e6129d732cd091b0563cdbb87f7a9d7828292aea600020fc08ca861847ff8946c9b7aa9d742e902e7c0d188d1a468dab071191c06480325032980cac0660066b8337c0ce80cea033d033f81a5e06550663833780d040d2e065b819a80d382bc51620011811c9eba1207273373c9baa040c552f21298114e8a5a0e758209c096c04800240829f912cc303d028ca1349132c8aa705eb02a6d15348c5e0c4b0400441781004112e847825090826830c213f00a022ad34ec4210040a64041816208225d14fc84360c3d22f1c151e06254557218e82ab4bf090802d2121ffe4da645db838d80e9c0ef607c381f500fe40ff747fd03fbd1cbe89af03229369d9b5289df984930021faf18950d59493b1e2f0fff26c6240491bec86a406a3936690fa486451f5d0fff07ff219147fb536490c8a071803a601de01cbc93d1249d8f1687ff838e80ea00efa0398a4f465b543ffc9b060ffe07d701ff00ff2873165b52135a610d35489276078a03c201ce40e10078c03c3043981e2c878e03b283c6c15ee060e03c4335c4107ec1e69ac2944a4323219250c988c8e03250326858d08d2f034e03478588029d7061330f24613cd7a80af8396866130373d0d422c6866aa22e7853aeb5ff1b8d0b49d52f520d45f84d61e135c060e057b9348913be07b005a3218611ebe4d3545f702fbc0bf005f9071f03a981dfc07f607fd81fe90e64b13907e7a2aec9a6c8421148622e7961c4af21ac9c1c309a5a8e96077703f7d1fcc0fee2612072e876b83db81c9ecd2603fc01d30315ede621cf44c2443f6215f1fdc5346911dc076e03dd01f050f8807c9041fb42ca68781c841c8e0e560397039790e600732073301c0097dcf8ea08008b4742a3133310a500a56038883a180fa007d243ea81f640fb4081b05af016c41f36ccd145cf0a75d0d188d1b468f232380c940c9a032b032dc0c982bc50a2501181111c37cd1a4fa7bb80f5085501cb42c6a894fe466e26130ebd81b9e86e846eb215a50bec8bcf4350835181a9e058c028081ad00de206f906ab81b5411decb770a494c281a4fa20fc5f84840169f9040045a3a151898c68b9e02ec931ac98fa84920493839bc1ddc0778477b83bf81dfe4c2803ba215f072d08dcf437421a841a8c06b40366036dc0dbc0dfb02a2820fc906a2fc20773216549912040c452d1327c0a808a5f25aa0d8f911de8b1a993d4c951daf055a5b1f217c80a0a47af031a21da917f436468663067a433e23238192e065a069b019600d322bc50fb0222fd181d31fa0c8c864948e7a32380c940c0e032b032dc578a0ed7445fa227c274d31ed1fdc65da98ec874c474f03a9c8b164306168e86196636a17e817ec0bf707fb21fb97fb330ae315ea81420e30400440f011d80e308e37071f843058aee1c560800cc5b42070207808ec0718471b838fe5ddd31591d2c0eee07efabf30ca8c1001986c4c4642080221c088c074c474f03a9808e4083f1c230d7a863b80746641aafc2a61da1de11dee2846436021b050ee886a1035201be40dd2c1ae168e86195be2aa055177d2eee168e861945b5817e817ec0bf70753816b81fec87ee5393015f07f8e3fd23bdf35ea5865944a86f3329f46f543d9c1ecc857c982d0fff071d01d401df407c603fa01cc596dc98db982d0fff04ef8f6ba1de13d1837ca46b5cb4530350ecac93b03aaa1188165c498a165c05a14dee8dcf85a3a186597fc8b6a05b582fd817eeff1e0f1cc93b25a34a8f827712fbdaf543ffc0c1c4be20390039181c8e07280395039581cbe07314399037fc97c8cbee31b92c3435430dcf435081a80107e1c7c1b2001c891cae84ee057bb0798392324ee5b5c2cb80b428dcf437421ba50dd486a106a301a900d4c06a00366036dc0dbc06e4037c8355c0d8a06c106ef0356c1bd44ba225d512ee9116c4b6a649d813b80eca0e0f078b81ce01e0e076403c284f601e1c8af7041fb187820022d1d1ffe4bab42490249c1df48b5f02d901d5510ae0bb605f5a17d98ba07982251f2de208008b474294829580f0cc93b075ba1154575c1001168e885625cd214a414ac0aeb422c07b0820022d1d0c328fff02a30151427a2848e0248824980e0a0736076d83b7c0eec0ef6077d23bf80eaaa84642ed013b8173c083f03b8a2bdc6bd4483517e103b993cc0855c45ef017ca31bd2a3c3ab418650a8c185b028603159088085f1021d22f385f543ffc1e34cb6a258dca8f87ff924ec78d4e5a07cdc373d0dd086e9437521a841a8c06a4035301b900df20dc706ef037a896b008571f2d0a7a05db02fad96a617da0b302ada0c328f9b63df11ec862b43e6d0b1831aa968f0619462b2739518f613d60a49089a0ad30b47430ca3ffc963685fa05fb018a40c540e3f0753816b80b600ffe4733329e10c8a0a7a057f01fb99662928f20d3128f02d0ada8820ce86a046a3a1a840d480d56035601b480ddc0de606f781ad80c2c08ef45db0e4c5090a05f66322852487ff92c4d11d604760380238e96b6c864560e70fff2587a19140ea071ee1ffe4b0a2583a1f1939d21ca61d2c072e4947995187ff92a500e400721072301ca00e540e5b072f81cc50e640dff1f6622e781cb4858125792f7fd1b9e86a102ca9ba6a56581c957bfe8dcf437421ba50dd486a106a301a900d4c06b403788355c0d720d6606f50276c107e4ad21b51023bd165c045502322f84936d285e20c2d8143017d4a3fb0be3089a02c612b3114760464422b120582a3237b9effa373d0d42040045a3a1a800d6806e003720375c1bdc06f908598f7fd0dd086ea46a301a981bf60dea2556023bd165c0455041326da5107c185b050b062e50b94306e0800861945038163087ba1251041323159107c083b02cb18b9894904648358a35990d4206a4035a01be40dd2e46a080086a803588216d107611921ffe0afe254824d3c3a850ef0833c3ffc0ec48ebe03ad03adc1d8e0e07039a01c890c8a4a784563829e87d989aa222040ebb83562356d0d4206a603753914848d0246c39143ffc94e00762476381d710e44864502b0c2b787ff929a00e628e66072ba19140ac2058279d10fff0ca71299010ae3efe0c8a118b042b81f849a7c3ffc1fde07f943fd03fd81c5e0718074b81d301dde07c003e081f440fa40fde07ef839791d7e848c0b6992791158c056007dda1f91941605d40b6704d489428851a041f8419d0d448d4746a301a901aec06b606fb023bd11fe09db0c0802d190c308619462b2315c0a080a0603cc277b50f58964c5bee2742d0cca866645e30dac4191c0648022a8b1000c4a86700346034f819ce048645eb0142016b485900be48c768833a1ed10d408d47435081a900da406b6163a8524823c0276c107e1067443f01a811a8e86a1035201ac40d700d960369037d893e207ac42ea061c926a4184403cc24dac1fac889a0c02218d4a05c27980a04044c0292223f92d9c046443da21865142e04e6096b0c56830248529be2a2e7813b6083f24ef0215c7ddc29e8935416ce24e8a11e06f1a89e60226014089338886f0833a53643504da880a8c1067421301a810d448d474352a35390d420d46035201a981a9e0d56035601ac41b9c0de606fd01b600dca06b606fb01b881bb611cd0477a115408c8b93164d62226c0a02058e02b290f74577461ad3032603e258a49a744f5b68da4af215e41facc99324d08db58946c11e01134378d44f301408251a86a103588119120ce88ae0352a8d190d4d214692f68a07044d021bc20ce8b4742a301a810d448d474c0221a841a8c06a405ef016680ddc0de606df036e817d4854502f3044a42ad42d1d0a8c128d435081b101bcc1067421301a891a8e964d06a301a901aec0dbe035b036181b7408ef42a282cd808aa1a54055b21219096a0b96028d0482c2db461c913cc16ce0946a1a841aac06ac0358837381bcc0dfa24a701ed1115c046442261e60830ca15180a020524649e011910898089b0833a10980b1c0d474b26849440d4806b606fb121c0477c22b83da42d1d0c328fff045b027689146890e052381470147c05222452923601fde07f803fca1fe81fec0e2f074b81d301dde077803e001f040fa207d207ef03f7c1cbc8489048b023bd0d6886b5435b235b91ade86a106a301a900d4c0d4f0362037981afc0d8e06cd037f81bb40d87037e1215c6f8a8b9e081103eed084a0af7189d1112c30e487e4647ab23dc18ac8bce1aaf8bea85ef016689dfc2d190968079863c481344444207a24ecd07425117e87b44e56020bc08021681444f8bb590cca8ccf429603238192e068c034c87f0116b48c0e05c3012a9b4643ffc1236048a048b81c800e420e46072381ca00e52072a072b0396c0e5c0e5f039801cc50e640e6606ff823bd0d6886b5435b235bd0d420d4603520353c1b9e0de606ff037680df848b242b086b2d90a6395e0c32c343072ba109488960e5a4396215f00b2a059e458b8315917bc4efe0e00891b0e31040047ff9220d103c081f042f823ac08ec0700438101c181c360710071701c611c6c0e37071d238f81c7e28a51a5b0d6d90c8a3ecc435622e780d420dd721a183899084b21161ffe486b4204010241bfe87010382838681c3e07160717a1c680e38871e04d781914158e3e835f37c86f850d8c56a43690e64389429e888101c521ffe483307f781fe00ff287fa07fb03a5c0e980eef03bc01f000f8207d103e903f781fbe0e5e5a7f92141158c056007dda1f91084b112e163618d20d94136a107e484707ddb212c202521221bec86a406a393d8a15b37c5853d0175015ee0b4643070f7ec889635ea241a8c1f4865e8a5a184fa32380c8c0cc60677834d9860c20bc0802d20a0c328fff23fca2c180b0c0b0e0587816200e920e96077583bb81efc0f9e03e801fc81fcc07f443fb03fb80e5c86450563865451b9e86e84350835180d4006de03720375c1b8e480f421284f607dd4d25027b00fba45a3a2bdc7bf605d42225915c41f8e87ea47aba69500f429ca20230222fd111c089f02b522bad0c0a618a08008b4747ff91e9d0a4a05280294829580e820e86076f01ee00f740f9f03ea01f541f5c87d903ed0206c1cac86450563826bc107e47dd63eb82bec7cb51f581f36b9684374a1a900d5210ba8896d27e8f5a8f9b5ed20186572d0b1aa06e7a1ba10dd486a106a301a980dc806f906af837ec1ab647bb05f531ef818ac85960575218303d841865162e06300ad1061942f911ec818ac8b1723d7815a5113c847c0881061942cb031dc575428180c091446150e86da46db21a840d4806e97229061947ff91a2d13dc04f9027d027d813ee073e073f83b680edc07b907bf83e1c0f8807c643e401f2408e208e60627818a00e52b4da032282b1c8f14857c0f7d47880f7d05f0133746ca42f4020fc8eea8b9e23bc03d3d8ef842b607bba2bdc3d34d0b2216689e706eba688c969d15c515ee42b61eef0b47638c31b306b7a85d40346234691a368d1e47bba32380c90064a064d033f819bc066a032604f61109e06a04351235390d420d4606a7835781af406c4036701b480db40dc606e78377c1bcc06b006bf036381b3406e503790376c25a685a242d0a17d90b1205e2238e03de98e4289b60c2e222788e4a05b651f7a12840b980b9a02f708de0096c04c14543a3ced13ac896604338295c09a0089f054f22a7d71a28552022481321128e1032168e8b7e05bf8da2c543c3d3d8db089de02f70255826642d1d17b605b642f336bda36724f61109e06a04351235390d420d4606a781ab00d8806ce036901b681b9e0de60358036680dca06f206ed84b4d0b4485a142fb216240b2005e2234b11be01e7692483d390b4742628134039441cac15e291b61136c45715e91861716c460f7a42f8a666017342378022022a1d13ac8867052b8227c08bc84480815a10f0141e46c64483a5a05219032fa168e8f4f44ef011686c4605f14ccc02e6815dc8566150f0f77634fa3d7d09e274de8d48c2b605f5ab0546f34283c8d5246bc434623479191c0c9a064d8193073c8103208ca8466050791aa48d6a892f08d639e4820621919191e86494647019200c942dc349e1233780cd405515dfb0449045b81031120eb9e5191f0f77421291a55173c469b057b915c468589e9a1e9f10b346eba1a840da412d342788f5f85f5a37991bd486a1035301ad00dd405a142ca9112ce7441001168e8fff22d1a12380922049204930249c0e6c0e6f076d83b7c0eec0ef6077b83be91dfc0eff05af816c81c8eb4d7032282b1c107e466f42be0774a333877486efb19a837841b110d8a86a106a301ba1c8a4186572d08dcf437421ba91bac86a106a301a981a9e06c6036601bc40df206c506cb81bc01bf60d5b06f501b548bee8b9e2318b191017d48bce062b319140982886f0c2d8613d0c183b5e098011020c3285f20261228ec0a340504062b231dc139e3b5e0c32c63542f902f7c0984850418ad061945f522669179c5e3a1d9c84d1230d82fa934c205e20e3f918900ed0924004cd21da9146c138a34f21caa15e283b5d7a46076a44ef04e2860b013c430b418650be445fa4262869e439542bc52301a2f783d288c5642c6014140c68860403b5259310cca8cce4647019281a6c0ceb1620451d830ca17c533300635063d83b5d139e89de0a05876a83b423b5d0a1413320c3285f645f5a17888b9ec5db03b422f7c18ac8c66031802f381d9c84d122ee81da913f4049509202d6f50d188d1b46470192819ae066a246d04e2451b04cc830ca1518098a04d022e8065d038fe0bcf4767218987c1516ee8b9818660c32bdfb22e2a2f3818ac8c7b063b8be291dae845813ad061942a3065d038fe0bcf47672189809a245b742628f48c0be2876a5b419e9483b423b5d0a14052444ef01da98ae284951adea17400d188d1a5693832380c9006650663825384adc17d9738c2fae08008fff22b2a1104110e0e6e073f01d080e94074e074f01d411d4c0ea70390a1914158e09af1f6627b808b14842503a230d0d8aee3a3e168e8e8f58d5115dc20440744622581d190b2a05a146e7a1ba90d4206a6037c909d11bd40b5b05bd9ea686eba37690d4206a406e7837d9835cf7ec74ca4331045faac31865e8c8e041b0199412bc84ae4517c2b187ff9116c0e400e46039401ca81cb60e5f039801cc50e640e660322820fc8a328b9e228d914690ac23e8361de0feac133c0a37028f028fc134e04d5039321c95168e86195adea1a311a368c8e0325033a8196e069c15e28b1001cb4b96846e7a1ba10dd286a106a301a901b1e06cc037c81bf81abe0d7b06cb837ec1b6c451d07272393d899c0c564302114450bca359f02db213951834044e7a13061844fd448f857d8b88c72bd129c1c9cc4c50ccc914410ac21acb62258e57858b8634a1de0feac8a020e57622582bdc8912899e04d3813540e4c87254d3c874250802d422168e8619453d040888686899e051b81478147e09a7026a81c990e4a9ca20d3c872a8578a0e5a5cb42373d0dd086e94350835180d480d8f036601b900df206fe06af835ec1b2e0dfb06db0393d899c0c56458b818100c6885e202f28d67c0b6c84e5460d02238089c3d091eb08460820022d1d0b2c060c063f22f680b6c852e08e90a87a255912d115ec30cb0727ad8bc13bc381244cf0134409a043434392a1c991bae850102851a24872ba15e8806a899e04d3813540e4c872561be36bc855d015843596c44c1caf448d072ba15840c308afb1fd590d0d133c09a7026a81c990e4a89fa0b26269e40cca8cce4e55032380c942bc5069b033ac58803d234b418519853d1121c889712261b9e2cfe35960af7806b061844cf0269c09aa07264392adac4394409fa0b262125434f2066543332333939540c8e032401928578a0c9e065f019a40cdc0d160336033ac74a684480224841015618840c5e3f015e8116e0947043b020e90a3284ca4483a14c818dc2c9a1ffe44494ca726b0435968ac7021281ff81d3e077c03e281f581fef112e096a261a098a742e0af4e78e0ba80af762790fff220ea40490c8a06f946fb21bf10ffc0ffe074f81df00f8a07d607f383fdc0ff806a103520353c1b9e0d4706b7910a50af20b3a057d83ffc1f7e842502ea0c4f037283f3a1ffe13d807dfa10940ba80af71a85823bd62780fce42ca84a3059f50a4487a043ca42bc9103d0fc287ee49ec21a811a8e86a103520373c0d6cfec21ffe43d507dfa3ef8135e43c647dba1001168ebfab21de0e5a16354412a06e7a1ba10dd286ea4350835180d4806a6035a01b800dc806f906d701bc01bf60dde06ad837a887c60440441324af47f2a08ef57c5011f015ae8b7a0e3f88fec5db418650b180b17062b2412430b66d92168e861942e5016d9344205bc062b231dc5f543ffc87a287fc44d7bfb8a1de13d887ff81de80ef8877e03b8226be15bc20fe1e2c2d190c30972b74b109af87370fff21ca22e78878089af85690fff21cc0b0e087750ad20d40bfa91a8f0b47430cb0e6d0bf40bf605fb83e3c0fb00feb07fd01f856b7abdfb03462347958388c8e064d0227c0cac064c057d81181111c37cd03f730b790b1805a242b5241ec3744fb311f7cc34a27b10fff074d83a7d0ea4fb32856a89af21c723a1d1d360752856f438a47d381f60856e1f2a870c8bee07fd90adc3f050c8886960f7603ee01f780fc20fbe1cc22da6986f50cbe39441cac61b93b79219881ea50f6289de21b201e7909a01ca21be6073ac08c0841507dba257d0cca8c8e032d040a111fe396851f610c385a3a18650a1404a921a7a1a840d8406c606eb81be4099c84cc42e482f7c0be404b442db231590a020b7a1ed29cb58369014910a0205026d7b434285c106a046a721a841a9e0de606ed841c42044fb32168e861945fb02fdc109e0400441321a811a8e86a103520373c0d6c0afb1fe3816893bdc1fba08923a6508c1040c4647a19310c900c9a066383478168c91cf6155a2e38129c84d05ce7082f020090c508636c31947c783fea188c3dd80fbd0c46862e8f86856f04006188a2ede161c1fc41fd642b70fb9430144a3820d8860e87e15dbc822fd74ca42bb4268a221a17f10bfd76f242b7445fae99615fd0be40fc20fbe85f904d11110c2cc87dba10010af90ab208cac2c94332a333d191c0c97032d034d80cb0069915e2822fd08c093d315778227c111c08de423c0b1003ec08c27460702fe885bc42b7457dbfb885a3a186517ee05fc07b723d7915f63fc704ef023bd0d6886b54350835181b2c0d9a04e321468274412d809a2226a4665095e425725a0409a20a2e0517c2c289073ecca15890aec856e8f6a47ad23d1d852e1e6a0f4c879c47b730a5c7af4fb312b66408a1ffe0ffe03fe10a6c7dfce994561884604647013708cf446a1cb442d19081886464647ac32c239eaf354647019200b4806650697834b80c1484ae42dd12a5857d83ffc852439681fb505010285027780a48ac150da52c151b9f0fff053d0109484e4899e026a02698135e07fe07ff03a7c0ef807c503eb03f9c1fee07fc079b21e9115ee05d40e510751c34f21caa15e28d8c4680893d33a130b474925986985a323ffc841c8817048f0247c0920073503b603ba80ef2077a03be23bec0efc040602d50fb31173c04ae4332a333d0cd08c8e064b832680ca2065a0337033bc1a4e0d36032c01a6419f42bc5057b811950c328fff0230222fd111c089f2115304f439480772446f221ec1dac8478022401da53ec0b6134858a42ac0a0209de06070315c17ae422d029221b490d4206f9037f1a70850701428132c3b3e58801f605b09a309d181c0bfa21092297c14de8abb02a12295c1dce857c18d50e5a115ae8dcf42c602c5c0d4206e0037204124c5ccfad11576077260c60ee785a32fe8983c08526052701d001ede07ce07d303e9c1f5e07d8040382038169c05a91f58a2e7815ee0540433d233d90cf88cfa464701920192e0c9a032d033181a6c0661032c01a640cd02bc502302d841096c2c400613b0784095c895f4268094e826e093b85a32186183a08bee05f7817e00bf206200310818880ea20ffb1f6622e7815ee412a6b270b46430c30549176e05dc05dd83118188e0e9a07fd01694169e0c37030f0fb31173c056c209502bdc8342c1af20c72516c641087e55b0f219610b2a2de2064b8b6d0199e16811e8d067a467b219f1191c0648064b819680d2c0695032c01a64578a2aef03051f0fa0c4106390cf48cf6433e232380c900c9703230196819fe0689032c01031578a0a5a0e7581181162cc49a0a828abb82cf057c02ca8b7885df4e5a282b4416742a802aec55a698cd025b03f5d0af8396846e7a1ba10d420d46035a01ae482d2040c432321925191c064a0330019940d280cb715e2811817da6093b0300311e852d073ae0b041f956c3c859516f10bbe80b42857c1faf19cd467b2192019fe0689058b054c832b21961191c0c970323033bc0cf81850316704656094a1108110c08d7023603a6c0ea4080602028fb31173c413742bd022f90cac86594647032681a6c069a82790abb401b10ab19882b10014cc3655184f0b46457b8b389117c8550032b2196566208c8e064d033bc1a6c069a3ec5057e7f5b05d40232a186180be846e07c303e3c119e046a061d030fc15ee408c605e9038d14b440f14647019180cb40cc6067d81a3081f81a68433e233e9192e0c9a032c01a640cd019f0208081181082a095f5859228bc0c12309a0a300a2e0613225790c12253a0a600a6602a2040e1093230c818592c4e10ccc864803448b16832b019940cf40d2f02a03039c12be841512e7a2b6845f428b8145e08bf456d0c26820621919191e86494326232380c90064a064d0327c0cac067a067f01a201a5e0d17065b819f81a3c3f8502a2016508192852c088d2299881942d190a809f060533021b82070c0c045b782c5854f41849184e8ada5f8b040102290299c8138852c2052902a9191c0ca6032b019941a5e110c445f21460145c08974613a13704afc1a101a1c0d1602b2016502b742aec3314145b4819219e90c120c8e034203438c3642d1922f6919908c9819e90cf88c8e064b819602218851805170309d12bc895f42dd3acb9cc4810017dfa07bc455d8946c33909af1033d219f119f48c8e064b832680d020d160346019600cd00b270cf803ce980d08401150e301a51b9e86a1035001ae8104caf8a4597022bc0a18121a72d03dee081885320cef82d1930968558425282e1c4e3a257a08ca8618602422c1c0b08058503f883fac08d008d6030e030f87d988af716eba12d880960fc65a86015b202542aecd5f43f190b2ab7ee805685791a4282d1d0c32b50b201aa2ef80bc2107146f32379d0d420d46035a01b1411deb48c450398b18232a2d197fb4b58742008296815761aa042a125b9d7d3c1001168e86195fdfa10047fd040104597016851b9e86e84350835180d4006e003720375c0df20dfb0413222bc107c0aef4575a2fd80acabf957d990b47430cafbf47fd485fa05fb02fdc0bf805ae03f422aec15ee04654d5027230339a8466048781fb90cf88cfa52d08ff48192e0c9a02d1219600cd0058c045fa12b911de8f6e444f825180d6a89d646a30d9a857b8be09aa7c41c51bcc8dea46f5a1a840d4c0d4f035a01ba80d5c05a242d0a110111f648a27f74d61e0d6a8d460372810012260883b041f2ad882a30373d0dd086a106a301ad01b5c0dc70477a163014bc15a211be0b2e02d0a373d0d4206e402bb21210db242bdc7f743fb81ac3afbf43f442aec5ec2617a20e287ec46f3237a90d4206a6035a01ba80b4485a142c612289f66242cd1bae8dda435081a901b9e06b606fb0168546d648a21ffe07fe07ff03a7c0f8a07d607f383fdc0ff818db1fc0a2e7815eefe1a08008b47430ca237c165c08af0db2220f80a34185b0c5ca31590b940b170d1085b69fc23f53855d96e78417810046ab6d3f27e5e8af702ea0fd5509583f0b4647019580cc0067a067f0fd743c288abb1fb8210706414fc3608ca8b464206219250c98864a064d032dc0cfc0d1e15e281510117e84605f87211446c961e431f89901e85a322968082a049902a021181171e3648578b3f50420083ffc7dfa2f821f9d3f494417820d808382c1c160f0c435a7e42d191ffe040c43232323d192c8c8e03240325c0cac066506638343c0d0c095f42680fc39394836b704a7215901f9c8b8e05c782b6d0b20bad27dd48af71f85a32380cac06600332833f80ba8046545a32257909a20a2e0230210547e1a040c4324a1928196e067e1f87272906d6e08de5b258151011ec0479049da14b00b702a7a5f04c202105e110c69f90fff032301a3060be350b1f7e23f6972d086e9435201be06d7e0f5b4497bed582caaeb487ff8d7a81fb4b96846e7a1ba90d4206a6035a0356c7ddc882f02008d211a53c3ffc0818849617c20f3682ea02bdc6bd43dfb025721995199e8c8e064b819180cb40cc6067781a301a6c0658045fad01108a02f82185d040c8206220bc902c22386c9688ff0477a1630140e086f11fd3eb11f41a1c100e0c0e6e07232246c57e4077044ed8fafd0af20af77d6f3eb848c601d51084a36135cb30e658773cfad8269e1d52116c04257d6504ae48c285419f38b61385a321498149c0a4f070f01c400e80074207b781f380e54891b15f901f2913b605d41f4f0fa1115eefa6e0af23e9b057f0eb68232a22d8084a384602a023e5d0cf48cf6433e22aec191c0648064b819680d020cff032c0af1440e00460446f211e411ec2a6a269e3ada08cabe6d44078217c11b40dff438081c641c76091b15f901c497cde09db1f3822bdc0ba83e6e5cb3398889a78e0682be07149a84870985a3218617c928bef02fc017e40c4006210311038f80ea20ea603992246c57e407e05f2a215e4587009db1f2b82bf8763422d8084a057e6b273e4a445b02768084a0af7161c0e1186b26b9451cb40fdb89a78ec69e4801c800e420728072d8397c0e0009db1f1c01c956da239661f1d21228122e23be3332f7fe15fc1c8a096c04d11efa224387bfc857909a80f8280e448e5a42a30f3a01caeae231cb42c6a81b9e86e8437521a841a8c06a6035a0355c0d720dae0378037a80bec85e20e3f8f79c107e3e0d1f090119115ae84553bdd089b044d0393911de88ff6fb90b4742a302dfc52f4af151176045c045d0196971a20c8e1ade8199412be8496463339681cb53df31ef92f3a5578a8cb74325019241a362bdf1adebb799ef60e5a857d8395d7bde2e23793d0e575ad7a41d4c384f4010af23d4d09a8020fdef1c28ec6d44858c044d237b9ee18395d15ee07224d660e5a11b9e86e8437521a841a8c06a606c78375c0df20d7b06cb81bc01bd405f645f5a17886b3e1c7f0a2401c997a460e4e444d8271d08c888ae09b50a7a1ed2017d917d685e21e74af67d146c0a3b1cb42373d0dd086a106a301ad01b1e0dd7037c835ec1b2e06f00a240d67c38fe07265e91839396d4c844e0477a2cb8db4c37991bd486a1035301ba9b1acafc473cc396846e7a1ba10dd286ea46eb21a841a8c06a403530353c0d6806ba06c781b300dc80dd7037881be41af60d970378036d81bd406d502fb22fad0bc41c7f1acf851200e4c99981e91839397ac2868c468da32380c940cbb066b832dc0cd4069c1eb40da99138e851a02810136911de8458338f0400444701138104c88ef4417823fdbf8410016b7a1a791110867c1395406665da4a1920092c043503360209912f6883b041f013f015dc8a874567b686820021470147c052002450245c11de86b4435aa1ad91ade86a106a301a901a9e0d7a06cb0377c1bcc0d9a03790351c0d920dda037e017d917d691830a240178838fe07264ccc020fc6b3e3d2307272138909b48826441d81079b464125413f43d151ade8257d6fb8866546672283c191c064a069b033ac588014660d188d1b4647019280cca0cd7067501a7012b6897656200131828cc1001111c38d144132d67c113c889f020f045102714f3255c4635bd42e80395d0d188d1e42c00323819340656066b81930107e3cea429002468795c07224727222fd7424118279ca07224913a4a9111be4a8a0800846044470df341c9cb96846e7a1ba10dd486a106a301a980d400d8f06bd8365c0de00dea02fb2178838fe144f02062da24086a097b5acf813f1b53420fc44420e4f4ecd8393913bc057c1e4f229e8795c2bf1095201c8908c0a26a1be5a223811fe39684374278051a8c0b170503018101bf636860c690a3e048d01228122e07224477a11810d68888e0350835e81b2c0ddf06f3017d938feda121caea01e4ee021228122e08ef435a21ad91ade86a103520353c1bcc0dda6d470400448d8e77473868441044381110088a0446073f01d280e9c39df445b027683dc0060e041fbc78830c21424141e062544b382f1c4bb41861753a073c5df8a17506b7a85d003a221a311a348d1b468f232380c90064a064d0326c194c065603328335c19d40d2f069d81954197e0cc7033c01a081a5c0cb7033501a700c982bc516200f07115ec3a56060f83a3d0e74b1aa02688ebd873cc07465e1c81031763089fe021b014657880062542c52c10830ca18d40a100c5644b381be573dc12f208ca8618420081258086a0a6e04adaf0a071a2888f046f22539141e043c028ca241d13fee79e116e082e4232a1861129c88a74507810f009040519481d227fc859411950c3086195b178b0711d1eba4e18d501ce975ec04d11e02273ac11bc8481028ca39e909f809ff04ef08d190c4a86a1031a903b830c21031412a0836028ca39e912b689de024a0efdd17f40611431c860a84e3a2b59754c8d9742970d6b51fd42d1976d2384603a32ede477423bbe4747aeeb877b28656465721965191c0648064d01a301a6c0661034d0b1003ec08c2742dd311c845fa1181779a8c8e0323010315ec2083603a222579749c04d10e75046546530225d08cc1aa003a22ef04081888361d270c90930ee1cea5e6a98771d27073a8747aeeb812be84ae426881ce977648c8e032b022fd106c2f82775f064602062bd84749c1d120cca8ccf46470325c0c8c065802062bd8427a607445d2701ce909a2df2e08022f8203a22ee147710866543332333d191c0648064b839e90cd2068c069b019b00cb0069904ef01181104e0e8f5d2701ce909a28d9e12be84d11d2a073a824a01258082a073a42302140439440e7a473ba27780a1419db09c30b46428c028b8578ab646432d232dd191c064a0332834bc1a36095f44af230990b74764215ee3a5603a223a3d0e74b1aa02688888475ec3b5955e2a196946328c8e024b019944afcec5046323b490c3b8257d12bc84941d65a39e9191c09de06978ebcc75ac045e441b368985a3219950ccc8cce4667a32380c90064a064b819180cd20cfb034601a441a6c0ca70336033b819fe0695034f033ac1a0e069902062b100763089fe021b0146575e8892e1d6582d6914b63b1c42c502f1c5820ac13425e230780a6c096744c705c8830c218950c0006390c210465446f2225c08a0117a0c308619424b010d412be8665433323339191c06480325034d80cd80ceb16200ebd109f809ff0312a18d418ac86f94350835e81b2c0ddf06f3017d938fe359f09c90b170302056a9d5005198232a2d197590187704afa2579092809461d65a3238194c0cd706978225d08f2047a1d6b02d696d128d1b4b40819281cee866a02850259c139c84bc5cf706cc85a322e18094a0b8e1d532103117f406494308219280d38b102168c8646034622198232a2d190c308665433323339199e8c8e032401928192e068c069b0329c0cd8069e067581a6458800897423c811e811ec05195d5021250125c0b5a45c30ea9917f42c100308218e4312c2d1d15ac89c7429703659303a16da0c3091df4b41897b8232a26d874783a7e4224811201d1eba875d2b022e80e7484d10b26227e82816a31906672190011bc864a0284833ac28cc766c0e74b96602d122c5c60d6ba4e037ca1a849624e94c0e74ba561ae28b0a409b03a6502302289c578ab64644dd21969196e8cba45ff024bc191c064a064d019800cca25cf468d834e988e42d190c308656432ca32381934068c069b01a685880172b0fb02309d0c4a8c0f21930af703a22e938747c5931092a09fa0332a558033342d1d72cc306b437ca1be91bec86a106a301a901bcc06e506ed017d917d685e602db214e00b98ab5208ca85d41adea2e980d188d1a468da1a391a3c8c8e032401928192e0c9a032b0199419cc0cea033b033f81a0c06880349034ec197e0cb7033f01a700ce4064c15e28b10009b03a115d0901181183e09be426f224bc13f6361f081908b76f9b046547ff8e3455838844902240307c08188a5b046f23a3d73f88a2604fd013f8136e05e4058b0256d5826841973d7061844ddae61412b4073a428cae5980a1205a25835a18950b1206f9462fa1a840bc40de60bed0618450f013f8120e85920c4b35ff6c470648197f092f105d362f1cca814c060be15060e689eed269f35b643562356d0d5cb5ef161901a840d4c0d4f038521be40dd40deb0268817d917d6b9c6457d8389973900afe1c0f08b604ed379b830ca168920bc168657e439b942bc8e6f513b40af7730939bb49a78e6789a78276dcdace6c4736409db0e7481d640ec0075e72811ce91ccf046545a3222d813b4398442128e11873388442044303a680e8a88be455d819590cb08c8e064b81a300cf8305f2dc1398d5ccc01e6509a2de6e72cc0fd742be3988833d219f1191c0c970323019680cb02bc56c6339805cc32e5987310857c1ef705a1459738629b0a8791824a89bb87bb03a1c0fb807de72810465430c2e501160e058402c2811a011ac061c061f0e5b00ebc934f42c1015e40fb885d41cb6ae530833ce424797422d872c28af715f907dc82d0a2cb9c4e4373d0dd486a10353037a9b8d43ffc729484b61ca604f600fb8b84607e322aec357cb05f45d381a31191c0c9f067f01a480bc8054c42a72296843741a816aaee4121e5c84d115f901f710ba885de0dd486a606f5017d9715e2fae721a8de646f5237ad0d4206a606a781a800d6806ea03570e471116c38461c97b91482a30237cb59c15e4107e13d81c94abe1170eedf3208cab7cc5c3b877b560be88ef468dab07108f0064a065b8237908a0a97a20ce13d8722b061942d1216850b300b2f205b391202d0a2cb9a87c15e4721eb9065f090eae4268b8fe82fb22fad0bc41ce9721104d13f5938d91c7ea237c38c271a61a8e8d4e43520353c1bec0ddb6d8338df0eb938f25b04017c05c0a388b49ec03abd1d5c857903ae21341c6fce3787042b8ee495113d89c310e3890dd086ea46a301a981b5c0dc703780356c38fe38a01d7705a2447d85365a87c1750fd6415e4107e2bf203ae2e189ba2c20fc57e4e35a11bedaf671148579057b8e32911bee2b20d188d1b4647019280cac0cb715e2845e9c310e2e91b9e86e8437521a841a8c06a6035a036b81b8e06f006ad823bd38fe38a01f6f061942d1216850c640c7a062b21be5713806a11c3521ab09a8c373d713286a16e3505460597016851b9e86e8437521a841a8c06a61b8d0355c1ab65ace0b1812bd0220211f056bc168960d6858c2fc70dcf437421ba50d420d4603520375c0de206f9037801be028901c7f0ccc06149aff902e9c36ae1dc708c04655c31077b560be868c468da3479191c064a064d01958196e064c1c198237927a6ab4e11fe350b582fa34696c5e2c1c432401954114e882f6d3537cc1c0e0e181c17c18650a8c05a242d0a18c8163e904943508dce96190db457c24d6f50d188d1b468f2b071191c064a064d0227c0cac0cd7065b819a80c982bc502302df340f52b8461c1aa2cb80b428dcf5c2181a846e341e526bde35ff1b0436218232ae0d511fe08de4e75827f8086c040c43d8a12f1105e09de04b3a1315698ce0c113bc1ec608f01ceb1bf897d89c1107b19c1001e51444235981be5a8cc911fe090f0230211240f6287a944ef08fb06db023be586436d11b8d2af897c242d1d0c3284d1026801e510f3c8bce02f302f7c0bdcb7f6168cb7ff15e28d8c50cac8658432ca3238192e0c9a069b0333c0d342c4004af27d8121560c2745c7365585a32196919748c8e064d019941a5e0d3a04af27d812162ac4005c7042dc613c20bc206411950c30ac2c046f227f80978897b447ba259d6d12858902c501314170c05a24312a373d0c6a06a1037885f18232a125413f4164c4920219950ccc9a790e55032380c9008de4334819b0086c61ea5a4ed90e0af83ede08caa22111992125839d611d912bf0fff07f781fe00ff287fa071781c601d2e074c077781f000fa20fde072f2de6109180489048b03afd11de86b4435b235bd6da206a103520353c0f308de606a3837680df804ee05f5a460c289007a244cf84f441e2cb79b09ec0fbb853d0175015eeda926de484781bc8ade4c09dc3afe10ac09db1e2d3769075fa21586f183c5a279e1eb2107e04260833a215c2c9a06a046a3a1a951f7686a1035201a980d580d7a06cb0377c1bcc0df60365017d96d8205e203cc271fc6b3e04d102202219c11f4047c1b5301eb128ca94635ad00cd7845b020fc6e308a7a1ba583c5915ee35ea042704f450d408d4746a72d8200d4206a406a781f911bcc0df606ed82aec6d822a3242008d3f15a4029d7568f2289ca594255c15ee371e42810dd106e3605d43bdb040045a3a18650a8c35ef1b94a37991bce86a106a3036dc0dbc0dd7037c837ec0a8a369a441f01101156e88fb05ef02f6c18ac85b642f28301c31a417d95c0a2e994350835e81b2c0ddf0e3f8dc7d13bc1ed26b3e72660f58986a4ae7305f96192f8386eb81be5b60c3eed6dca0f1649ec21a811a8e86a546a721a840d4806a606a781ab01af40d9606ef837981bec06ca06ed817d96d8205e20e3f8d67c0f3084d102202219c11f4047c1b5301eb128ea9465466ba32380d18d6f66dc80f1649e8a1a811a8e8d4e435081a901a9e0de606fb0376c6d82daf66d043eee12ae36b44417820fc084c084f04ed83afd1f76b6d80477a15b1b6ac1ad16da206a16d7b08ff1b690db203f242cd9aab41ad10d6c8d6f435081a901a9e0de606ed01bf1b60c2bdc3540b05f468d2b0710c900655114f05f65b210beb84f381808617c151919ec69e44632222102062af14885c15e86b58305f354104005b548663c5f5c34d90d388c8e0325019940c920d1b182f99f082002663c6d4217da09c8b68a09cb0425416106fc23070a36260905461b4e83afd6d30419e116c05461b4c8b20820044f610d408d4746a721a840d480d4f06ab01ab01bec0ddb1b2116b38da1906784ef04ea85730ad684ef04da85a3224b8092c41de1af60d971acf84e5822704e485a3a255c0bb4367b42da03a78588c1cc26cf03677421607298216072e9b3a010b072f4d8505f5cd9c90858391e6ce0842c0e43366942450245c11de86b643520351db20418650a8c364043502351d0d4206a406e70373c1bcc06b606fb017d96cae0afb11b5816890c642c7e0b00364f3bdf0b46430c21a301a6c0b5a45fd8625830ca16000b4492d00b43046542240112480cc32dd21f62d6a0a302bc54d4f8c278224840c85a3a46c430cc10010854209a0c32854606db81b780df20545062b22f782ad4277c727c16000b4485a142c611a7845fac370cf541a311a368d1e560e232380c940c9a022901958196e064c186e040c82ca82bec2d0cd7dc6c02d82e08a0237a6c38add70f130b46430c2d65d17de05f802fc81881ac9c9454783c48106f341dc10ec8a5150ecd078543e523c9909a205d4442f0400441321655aab41a811a8e8d4e435081a901a9e0de6579d04701af935fa86e7a1ba90d4206a606f52e999afa815186b66ba665c0ab5e806f521a980dd4c1b20a8c0e8f5ada35d3835621ab90d420d4f06f5ae999ad60a75d89d4151858642e0546f321bd11bd486a1035201a980d4006b406db81b780df206a903750d6d80a8a35ce49e8a3a3d0c328b1702be03159165e16860c32b5c9062b22f78165e157208008b1a1adc22069adfc339919ce8c8e032401968195cb082085c85956b750b4642e802e985ad41685150c2ada11de8598374d040044330440837ca1a841aac5ace0b6c85ce09650e575ad09fac86a30de783462346d1a3cb59d46470192819340488032b032dc0c98c59e5870c17e2312c17e168e85c009410465468dab0710c940451230f222144d5358743cca3c5d09a287f2630eab090309234bd0d348c8e064d019646b1007ae44ef07b695832b0c82a30d42c6a9e072c42ca8d43062b08a361ab001c915c44b56a46f3237a90d4206a6035a036dc0dbc06f9037f01ba811de854511b5ad5a517bc0c7e42b8855a977e2e05830ca37991bd486a1035301be40dd40c56458d05a084ab9a8291fd817c00b6c84b524170452160e0b07814cec4360d42379a0800883e0dd326e50375a06a106f3118382a3015b06a6c857e15e207c901e1e9ded57c60be280b4285a25a87a16580d4210654356037381bcc06a406ed042cc0bec8bce17c18b1f98332d4c40fc4af8c1a952ad382ca8d45c0b42857c1a8c01e216a50882f0200b4ad983e8c20114b4309f4647019180cb40cc60677834d8578a30ba432c2325c64888ccf2ad109df354d0dcf437521a840d4c0dd7037c837a85da2460e0d6806f911b588ef82bf1f24847f8237ce2c4134500f43ffc133c0a4608732d2d869ae34da17b08d3881ffe07f944d78e5e87ff81838690834f103fc01fe51fec07d207ef83979135ed20a1ffe34e94523019141ffc0fae03fa01ff1a4143ffc6966899e08732d2d869ae34da1a6f03ff81f5c07f469a909af072b01cb81cccd32a1ffe07c644d7872987ff83be9135e391e1ffe34ca03a801ff00e6284d4079b28c64444213d36809046544d78269c09aa07210396239690e4c872542ca815f03944231902d0a4f4c11bc8dcf423c01a840d687a561ffe070044d78e3a82002d2b5103e0476071b838fda4141001694e8e96077701f4023506546168eb4a345b502dada45c2d1d693e348242da3493820022d1d0a52052a03e627bb80b2a05a146e7a1a840dbc2ada0af81faa08008fff1a458d2091d3c07fc4cc79071928a079a820023a9c0fd0859503f7215f08d4c15f03f7411955fde2d1a0800846545a322d1d0c308fff1a09214c80a680837020e0106858380b5a42960d06d0cac8658432ca3238192e0c9a032d01a581a6c0ccf034d0b1003ec08c27430522fe817fc05ba031c818e0095c2452046f211e058d0344842488249c1c1c0778477d21da91dcc87744322816540af81e9442d0a14040dd0a2a809c50fff1a1e01fe50e30074c03e0839790fc88f16589ca40494e4a37da1ffe34324809219140df88e3a03a801f181a9e0d6f3d2b040047ff8d0b06852840e18c38e3a87ff839fc630e1f1a1ffe342343a823a3d0e72ab210e8d0fff0f4aac1e40d688fce47ed21a840b2a6912117e88be42440af150cb48c8e06530bf2d17fc225e1ffe33ee071d01d401df407c603fcacfbc67f213d31a0221969191c067a67eb0fff0836a11e03d2a8fda435a235bd0d420d4f06e781bf1835c3ffc0cb08c97033e0150515760fda47e7215f00b2a46aa2c0e10020800b3e64809219141bec871803a601de0878ccf64663c8e7f03e0ac5613d340f4f59eeacc419edcc8fd6414078444ef8f5f820022d1d092204920493838380ef0b33c03b2acf3913be3b5e168c861859d021959195c8658432ca32380c900c97064d019a40d180d360330819b00cf8069a162007d810a8085414613a14b01576054902a502fe816b4877447732303c0af805950312a16850bfc062e037421da912740d460c3d0365c1d9c850109c5046545a324f4c6708852c02a0219e919ec867c464701920192e065a067d834d819fe069915e28237958800460423c823d8184e8b6f054f22a7d15761512168c861859aea3238194c067a069781505157607744773215f00b2a05a146e7a1a840d98336559b32b49c647e972b05ad21460578a8c26465d2303c19340d3a0c4b33600ed525cf445f23038113e04e91daf088e044ba11e19a141195168c8646032d01a301a6c2bc5046f2abbc16b4ac400230222fd08f0076a4447020d80830077442be0cd081dcc8abb0d7883099181e0b8732b705950f4a216850a0206e8515404e18232abd8464140ee642ca83b5d662013d30230222fd647e088e1939220d80ed4852c04ef0c9090ee88c8e02be019680b4288de4374211e01a8c1e9446cb81404270ccae40e30074c072f2cb580fc8b139078b261a9641409b603da2277866028656432c21965191c0c97064d01a301a6c067c034d0b1000a808c274613214b196c42d1927a60460445fac9c9113e083602960c909191c065a0346034d8202a8b5a5620011e0170c32df4667a325c0d320c264607044c011de8b36050b01219353c0d774352035fc1b3669a62d02095e43d1213440be007984b2696108331019a188e41195168c8abb128d8150535e2067a467b219f135ec0c8e03240325c0cb4068c069b033fc0cb02bc50fb024f4c08c088bf480aa20d808300479047b0bf5854fc1001168c861859518ca010a302bc5590501969196e8cba4647019281934067a06978346c1a7405404fb02309d0a58ca3208008b46430c21959195c8658432ca32380c900c97064d01a301a6c06610667819f00d342c4002a027d81184e852c188e02d69181e062542ff0ca093670307944438111808e4c80a0e722c6762b113d30230222fd111c089f041b0c8b862b0b23f0d9c0b19d5ec23248192b01195168caeb102a0219e919ec867c467d232380c900c97064d0196819f60d360330833fc0d320668046f2151058801f604613a11e411ec0a9e45b7b11c8232a2d1914ae052c19212c911191c057c032d01a3011bc8b5a423c02e1992341c3113bc385a38b01ebf5ec50f5644ef0f66833286a1509a2257a168c861855862abbd5a4e0c8e065d219e81a5e0c9a02a025cac1a74052c0312a7d81181e2d6a080084460473811c008e40e7a591281ce513bec80612ae2f6103a32165464342eb1176d039dd0be01a910f7005a1852b83a3d0af831aa02d0a373d0dd486a1035301ad00dc80dd7037c837a815d6853a3d4f2bc5490030f7841b81070117e8a2e15e2a47604af4c7b02a04119508c088bf441b8c7b00a80867a433e23238192e065a034c8237908f208f60747a15f06312273a03a326bd8863c295c1d1e857c18d50c62415aca73a03a322fe84a3605414d78819e9184e8c8e069b2c40830c21750173e29d7439ca1a311a348d1b468f2b071191c06480325032680cac0cdf033a033a80cf40cfe06978331c19bc06820697032dc0cd4069c03260af145880046058b38c691106e04180747a15f06312273a03a3229f914ae31aa056b22fe80c22860a4637818e081d437191b8e86a106a301be40dd0c1ae08ca8fff02062296839d60449041383a3d2086857c095d212040900058902530c62454bca74703a3212d815348a7e455382598607a09960269051982ca869ec2d0c2d190c30b15845f7817e00c420e3e03e4016980b50073255848c5e5173cb03e0c248d2f434c21a650d348c8e03240325c19340646032d033bc0cc20ccf033e01964117eb165586e044302064c5805218840c455d829697b1c1004106c2aef07edac0081e3684ae4ceb095e830cac1e509f209f7038703dfc08e208e60394a4b4d0da48da6436a21a841a8c06a6035001ad01bae06c506f504f440f0885d4189da482c5d521ce857b0afc2928a0792988cb0ed940a310e85a32299816b48499185921999199e8648064b833fc0d323125428c03099184e8ada05b7822f9104e2a7a168c8460445fa209c15b40a9e45b786128613a28bc4afc2d190c30af2416b50b464533811482214ac1c160f014b016b485640304843b456f462bd5e9c1195168caf61187b844310cac86584e5103238192e0c9e0328834380cf80540429602d690ac804a50f8da20e9120c10fa168c8a2e15e2a1969191c0665033d025790a8084a524630b4658658103114b4110a45330c36d191c065a0346034d816b4ac40186e219651934069a61991ced08cb046545a3219581a5e1ceb0e5202379196e8cba4325032681a360d3a05ad2b10032a442c60c8c9be14d541179832b2196139440c8e064b83318199ec2c661748658432ca325c1934067c034d2eb682302105461600a6f0d34233e9193406680cf80253825742d19614a1a68433e233e9192e0c9a034c819a03ec08b8e095d0b4642e302e3c3ec084ae4d37069985a3219580cca067a069781501610c19f01848232d919748648064d019e01a747d8a168cabc5023021054095c8b8f0537a25390cf28c9a0cc90b464647a473d0c9005c6033c0a6f82062bdb50a58bcd61a3caec1464d02968826410010ad83066443301c01088086ac46ada1a840d4c06f903750c1ac38ac16542d0418650af805a242d0a2c5c9574b8805eb42ff645cf0c0b054bc84b660b90b4642e882e9c5ad411950ba80b9f14eba1a311a348d1b468f232380c90064a064d019580ce80d2f0697032dc0d38064c15e28b100081884604224873ac11bc88ff181e8b4781cb4857c607106184280218680c5c060a0c2307244727a393947d8049e0477a1ad10d4206a8036002169095012ca08ca882f02ea0a75d0d188d1a468dab0715a4e0c8e032401928113e0450041b810600cac0682065b82379578a04780230211e85a3c072c472d2393d1576057c1800a373d0dd486a1035301ad01bae06f906f5023bd17d694485a632fcc5ff505a242d0a2c5c0b20104942ac21a85634c15f00b4485a142c62ff397d40bf110802bfca25f84f4608ca8b4657e922aec2dce1af10d7b014c832cc867a433e23238192e065a0346034d80cb02bc50fb02118127a608bf446f220d808300479047b065ad0a580b5a460782e1ccacc3c3d0e589d5917e601f890af8755a312a373e0cac067a069781501184e8837028c08bf952f2be3d0c308abb0b7386bc435ec19664206219e919ec867c452d032380c900c97032d034d819fe0689032c0af14588004604e758309d104e1f55153f2f923bdb18d5033d219f119f48466048783238192e0c9a12d0833180d0206580334012b9117e99f004a721208090005313b832f9057b0af8f97c101cb13ab207e242be075591b9e86ea435081a980d680d5b0477a21bc22041195168c8abb0b7386bc433909aa04c6a819e919f484660647032684b420cc6069b019a0095c9f604cf802e384a742d19081886464647abcd5191c064802d2019e80cf00a6f0a81057c3aaf0abb0b7382aec33909aa0433e262a89e9c2d190aa00595175622e785da6895717150bc790a580a5a179a810315df8aeb5176bab6d01e7e96814332a32380d180b5a57688bad40b42aed756da03cfd394404d008a1053f5395406664f78a192034ac2d190c3086464324a1931239e8c8e0325032680cc00665069781a701a3c2c4005ad2309d181e0b8e0312a2579095c85fe33ad2f1c5758aec18232abba05df8aed1175a816810b122ed7425b0b6d01e7e9ca202680ba055ce605e20e550103133e08bea55e2873ac0cca85e8045fa2379191c04810240019a40cdc096609932e224d3f22d1d0c328dcf437421a841a8c06c206eb81be40d8a2ea942de02fa90be00bde025a831590a08482e168e8401176d0bb740e4c85f005f5216f030d286a106e79a7e975a8bb5d5b683cfe09a02ed657399caa928a0796826808374228415025d562eb50f110b47430ca373d0dd086a106a301ad01bae06f91754a37ec0b780bea45ef031594724bace168c868c468d2346d191c06480325019e81a5e0678034e07d882a0415f0379c168611de88ff3d2b068c560e23238106e067a0a812ea74d3d8b618d3f42d1d46f416da5c5405f645f5ab8140bc405e802f802f785cb62e98174ca1a841b9e1aa40b430dd75ca12514078f2134039442e6617468b9cc5d029caa15e28b96423041a311a348d1e46470192019340665033d019e00c9814fd05379a689739867c13954040c4332a1999578a0a5a06470192008c08cfb067f8209cdf142d190c8c86494647019280cca0d2f034e053f412beac4005ad216e8613c5a05128e06654647019680cd2066e15e282598117e841809912e2342ea2e4f8232a162411ec05a0446f2373d11fe06a1084101be48c1c1e010f02899f05cf8a75d0d188d1a468da347958388c8e03240192819340656066b833f80d100cde0335019f80c98054417188103139d6043512948b8b14e9061ea5a4e0836020c0b479143c132a14b40435153d054606f321a840d400db7036f01515710c175039249450392c698c2004100108ca861842a302c1c0b0805850234023580c380c3e072dab5f90aa0059516c20b6180f12add7425b0b7ec5c0a8de6435081a801b6e06de34c90b47430ca17d917d68bce02f302f7817b60c564d2c05b696f10b7595b6807a04e5105a0509a009470332a32380cd2066e04b30b7a10bd0098f426421440083022fe168e8bea42de061a50d421a440fd3054606f321bd10d4206a406db81b780d520545055b229d821749450797412d85b3c2db403d02728809a02dc042f40b70d191c0651032a019a40cdc087b04b3013250a2008a7117f0c9f0332833f96d342d1d0a8c0bea42de02f3830d286a106e70373c0b4285a042be2da785a3a15180be00bea4d48816f0179c05a142d0261a50af806a106e70724c58fc2d1929fa04d005ad2257d16ec05b8024c985f85a323ffc0d188d1a468f26355191c0648064d019940cf40cfe0349019e00c981a684206229bd14f605a405c781790095c8414153d28140c57ad8085cf017500f12a814140aab4e45f5c3f191576251b16ad0a979081884b6052d0b5b1173c05d414eba1e250d18a81546470178819fc1532168c8fff0d788659919ec867c43240325c19fe0d26032c02a690a98882702f22118116de0518184f0b4642990b50c35e219664d5f019e90cf8878946470325c5028068103460196020b8855542ab214b008300b5a445fa2e1c8d1c2e780ba829d743c4a34695028064805f5a1a080bd015560c3285950d3d82f7827a285a046a3a18c8be5c237c165c0a160e31a1a841b5e06e0037201bc4239a66520d188d1b4647019280cac0cb715e2aaef87ef061d54ebcb118107e2c6816642213827a2a815540a01a810d448d4746a72178817d686a106a301a901a9e05e8035601b481b9c0dcf036881bc80d6c0df606ed8460c28901998167303fbc1c5e0e9707ef01eb10f44a9d742770174815ee2b61068d2aaa95838879843240100408a00836020c0267c314e8cde028404ca830ca151859c288df35a504ee53cf0b47430ca23bd088084780437823e8587a88fb02922164018f405a24507017c518ac850e42b6015c00af2057c05c302d6c46f00c574a270738078b83c590f120e0f03c12b25d096c04ee02e902e7c15ee29d743462346d191c064a03300335c196e066a16208b284595a08ef478326a911f641ad10d6c8d6f435081a901a9e0de606ed01bf023062a5e441791308232a23fc11bc84360c3d21e210bc405f646f522cb8d1fc1e01586404ee057b8a75d0d188d1b468f2b071191c064a064d0195819be0cea065b81a700c982bc516200b1fc22042099085c9c070d41046544378b1d011bc9ceb078321031105e1a2e489802858477c11951ffe08ff02408120011de8519435a213490d422c6646f32c398d9c0b1083c14119509dc0b9f057b8a75d0d188d1a468da3479191c06480325032680cac0cc7066f032dc0cd4064c15e282598289408bf56250103139d608de4240ac1f8417820d8345c8a0e132d0b47430ca2ef8502a1e3213bc3c1a4a5224ea234818620f1288560ebd0400447d82099240416820bd02fae168c861845ab01881607ca75d20ea512a168e8619435621ab90d420d4f58470465421a810d880cc19c10ce28c8e032501958196eb0821bae06f906f591b395e284608253099683422b068342c1a311a368c8e032501958196e2bc5117f06a1035013d887ff815780a881532178e317e168c861847ff82d5c17dc0bef02fc017e40c420622071d838f81d4c0efe03e401f640fec0ffb02d3030ec0ffc87fa439921914123609af05638af740fc08afb57cb06a046a3a4a890d4206a403690373c1bcc0df602d0a17d922b42fae27b086a0495121a84165c0dcf0b4308460210040c853d0af601d8c885602ea0f1b845b013b857848abb15e68fcf89e8a351d1a9c86a406a7837d8ddcc17501e369a7b02ca868f47edc17501e3689df0f6d1e4508cb09ea0da193d182ea03c6d56122b5d03d7213c85028281545f5a17880bd02bab42008211c27a28d4746a721a901a9e0df606ed8ad842306ab4e107e2b91432b232380c8c0681020624f450d408d4746a721a840d480d4f06e7837d81bb611830a2403f3d0f4aaae60299021dc0b4285900ab10400445fa227c56e4040c441781ed9104c86a246a3a1a951a9c8d46035201a981a9e06d8037281bc80d6c0df603710376c2306144808e68666031728b2e0477aab991f6411950c92864a065b84f451a8e8d4e43520353c1bec0ddb08c18ad841e6eaad35575a4f4c8d34186531308bce063d8c5695830ad68107eacb608008465432b232b90cb28c8e0324032680f6c8646032d019b819ce069a04ef810310c22a8140417814440a280a2f05f5a1379137685e802240125011bc882643502351d1a9c86a103520353c0d800df606ed812c92890118304a301e9528c83f3e117e8fdb5586232381a5e2af44308a12d80a220a2f158f8ab4d34f6057c205d110c09e98abbd106e0418041b032d90c902814066f01a081a2e0beb4593817a00ab004ca07e7a17c03d2c19180cb42aef0819046544878122157bc211c08922afb4657219650c900c9a067381a6809bc85140c2304654230273ac121e0518046f26a7d3894198019cc0d2f024e0a498308c119527a60460422408de83232ab95191c05140697a71282be0fdb832321925191c064a03300335c0cd4093a30f506184b958189533448bfe254b0b47430ca2fdc50761fba507c1d32168c861847ff8a79c55548bba05dd83118188e0e3607fba3fe81fde8e5f43f2a1e650c8a0ac704d782aec55782a0a128a8f178232a10d8086a040c43232323d0c928c8e0324019280cac0682065b82379121e08bf424101200557c1195168c861847ff8a97917dc06210311038f81d4c0efe03e401f640fec0ffb02d3016a0186c07fe43fd21cc91f9e8f37432282b1c135e0abb148622e780ba829e854c1210d8086a040c43232323d0c92864c4647019200c940c9a032b0335c1a5e0cb70335034784e2488de428881450145e0518047f822fd113e048003db2277c524aa81402f102fad0bd0193c04b381e9512ec894f02f701428092804b248b9232d87ff8a8c915740abb071381fa00fc887bc07e301e550e588fce44d78191454702a4c1505094514f442d19152c054a021a810310c8c8c8f4324a473d191c06480325019e81a5e0d3b033c01a700a809f0e02e30a6f82ea0a75d53d0a982468f210d4825c1195543885d414eba439853d0868c468da347953ac8c8e03250326853ea0656065b8193008188434021a8209c0f2294761ffe18d51504a386c0f8087c547c781ca10f2287bc456381914135e251b0206210d4541425141e0f095753ad046554f8a255c21cc29d654fa8a7e10cf4867c46470325c0c8c065a032c0103139d608274a3b0b4642a1296dc918c3f191e5ca51b021a840c8232a186153d09ded42c20161411ac0c3e0d5f0fc6887325898232a2d1908840886074d01d440e8a88be455d819590cb08c8e064b81a300cf816e048508b4687ff8a6081e4e0ece038503cbc0f308792079b21e700e74079a0ec403cdc0f220799079701c950f2a8645055d8946c08188a5a14c4894ec537489df0f210465540a0a6900a8498cd0d7b019e919ec8c8e0324019680c9c0cff034482379105c8a9f447f811240b12079654c68b168232a2d19173c05d205cf817d916b485e203462346d191c064a064d833f8196e082e454fa237908920589047f81e5931d68f1f42be0315c3c02168a08ca8b46420a8a560339a85d205cfa52585a321861501085dc02f102f1c178c293c47ff8a5b11c7c0ea6077f01f640ffc87fa439923f3d0c8a0ac7055d8a05948643ffc527a295f470d839f81db607b803e023e180f8a8f8f039422b1d4974a50114b429580ce6a2e7c52980e5b4a530465430c233d90cf88648064b833fc0cb01ceb12d0a2c1c0b0a2a6a1ffe0b9e05cf894a51c5c074a03bb03e7c1fbc8fe74d608191540ac2d190818a92220ed0fff52730fff14158a4b115740abb071381fa00fc8874603f301cb11dcc07cc07e721914315ea0565210040c4326232681a3c29255233051413770b46549082d69173ea43e1ffe0e3e075303bf80fb207fe43fd2191548bc1cc84a361cb2168c8fff1487a2e78173e0b5a43ff22b1d40aca4304a360fc633450b46430c22fbc0bf082c614b4253b0232a2d190c30a8f61473a2c1c0b0a0a9a467f233fd191c06480346033d816b48b9f339b0b46430c23ffc17de05f8071f03a981dfc07d903ff21fe90e64a0b1432282b1d40b42d190c30a8dd464701a301a6c0b5a4312a2e7c181e62d608ca8b46430c2326c0cac067a067f01a20105c99cd453f2223808920b9e05cf8297c162c0b5a454d234691a36864803250331c19bc0d3f065b819f80d3808de42a22189511fe090f055381550154c063502848190018ec88bf46070227c367004a60cae03ffc5118a88554528a2a1158ea1de0e420e47072b28a287ff81c01158e38ea511a8ac7039481cb80e600e6603932393d129e050a027521b311b3486a106a3035580d7006a2035a81be8506423be1ffea1d20e30074c03bc01f481cbc87a2543887b487ff8a1e914741012432281be90f488f6b46a30253c1b3413aa1ffe286c071d01d401df40fae0398a1e911ed6894f0285013a91b34908e27a3040042fb237991bce86f446f5237ad0d420d46035201a981a9e06a0035a01b300dc806f906ab81ae40d8206d4037501ab83d381951141f0a108508c284c141d2219808801c02168e861942fe01e991edc850a09d1040045a3a1244092412ca08008b47452b07bb857741001088c0e8f42be0aee8200223bd104ca83247b523d1d0952050a09d5061942a30315916340505047f24f4421cc11950c308fff04f7813e01c360e7e076d81ee00f8087c547c701ca10f788ac7032282aec4a36040c452d0a04d173c05f64c4a8de682a12633419ec86480327019b00d2a082e425d21124145e65f208ca8b46430c29be04fee89ef027c01f081f1c07bc44bd22aec19ae9930464701748173e6dae168c8618538709f75177605de062301f95157627df466ba19b119b48cdb464701920192e0c9a032301968195c068a0340088f0206425e9144c25de08ca8b46430c29c7114b4276113e822c1c0b0a0fea11fea2a790ba4990a0c308fff13ce09e7917dc0e3e075303bf80f9007d903fb03fec186c07fe43fd21cc91f9e8645056382aec4f5e27aa432b232b90cb28c8e0324032680cd2066c034d061e90a289c4a121e0518051709c49219492ee08ca8460422483f6d0f5c84f20c75a32380cb408de447f89ca43db42d1921409e2e08ca868c468da32380c940cd7067f01a20196e066a033f0237930f488ff048789d4813fe63a61ffe277046470326c0cac0cd7033d020b90a848449055d02aec0f548e2703f401f911ef40fc703a303b980f980fce4279019143ab22747451398938232a19180cb40669067d8237911fe090f13a9062cd4a720cf642a20192019fe2a6e08ca8b4642d402e7c47fa27234647019680cd20cfb069b0237911fe090f13a222aec0a8827474657219200cd80cff0344861e9153c89ff162d0460422486ce139d418614b6e98cd067b27d810c900c0f03360189513fe61ea1ffe0aba055d8389c0fd007e447bd03f1c0e8c07e6039623b980f980fce43f121ec90c8a057c11f6023bd0d6c86a406a393d185a3219e81a5e054042e306501145e309a081886464324a32380c940ca6032b0335c0cd4209530f50b46430c22fbc0bf01846168c861844ff09bfc12f6897a44cf8177812ce86694335232380c9406560324a6f9866ba19b1191c06480323032b839d6103208ca8b46430c212504cf288cf0234027f809102691137122eec0b4a07e5533f22aec191c064602062296839d6a64f15370b46430c23ffc4d508bef02fc016980ffc87fa439923f3d4cfc8645056382aec191c20b14323019a40cdc0b9e020622968082a049a0e75a1eb9195c8658432ca13c80c900c97064d019780cd80cff033e01a6811ee8a9b453f218450b120aa702aa03f6d0a220a2f025e215f012ce85a2426521ba5128c06a4036084b28232a2d194a52040c43232323d0c928c8e0324019280cac0d2f069d899f91a5c069c0230217480b7408f608e7a4a943e1c182a168c8b4f02d401690173e267e4647019181a6c040c452d073ad0cb08659464b832680cf8069a0fb08540832b0198039d604604224093a92f4811950c30a66644f7813e00f840f8e03de22aec4a36040c420a824dc2064868c46470195819ae968a168c8618532722eec188c0c3703f2a2aec4cb28c8e067f01a20162c153a08ca8646032d0103111bc8a5a020a8243c153684604e258cff8232a2d190c30a6404583816141fd40fc651fea2aec0ba4054e45ad2462467f41195168c861847ff897ed17dc0bef02fc038f81d4c0efe03e401f640fec0ffb061b01ff90ff4873247e7a1914158e0abb1058a2e784c388c8e032301968081888de452d01054121e046052980cae8232a195819ae0d2f0308a14440a280a2f028c012f108c088bf420a81031191e86494324019281fb68cb703350237912ce88ff0240064f10f6c85e802be0277c17d6a3ec08610de68232a2d194a52040c4323219250c988c8e032503268194c0656065b8347811bc8b5a4487824d8fe0c2d19169e05a802d2096cc0f780fc612d082e7c4b6ea5cc020622968082a054042e30973d191c065a069b040953ec0890f034d21181193419660cac0d2f08d1846085a3218610c8c864948e7a32380c940c0f02e3032980cac0660069d81a700a808625452d01520412a06410ce58c5f85a3262cd0a8285c6239f0465430c22aec4b2c89ef027c02e7c4a3618b34206233d90cf8841503240325c0cd806580cf104bc8232a19e90cf88c8e064b819180cb40658020622379082a50ee08ca8b9f128d88ff43166840c433d219f1082a0c8e064b819680cb094760c308fff078b21c200f1c073903c603c690f08078a0d6203c3d0f120780478381ce01e2e0f1b032282aec4a36040c421a829684ac68b9f029886bc431669aec0863a19e9191c0d360fb02303c0c4a862c3a27046545a3218610c32a529129d894e50bc40bc705e306bb116b48b9e03462346d0bec8c8e0325037991bce8c9b065b81a700d420d460417223790c4a86b4037c837ec089208ff031a831590f0487884477a2c680a0a6362111e1a7d39d70b46529682d690ba41af10c59a635d19ec8bfb0324033fc0d1263a60d1898884647027fcc75c1195168c8415049b82d690d188d1b4647019280cac0cb70e7581181121e237a168c864c4b73a3268173e05d2228705d40268a21884ab82eb817d685e8121e21a840d5806b806bd01b000964883f024a0128949c224ff527b093f5080824f7495f071203e52472927b093e80e2893be08ca84311272213b875dc2d190a4c0a4e052783e5d1576105014fd24eb427701d8049ce1c8a49d088670c63243b8c91242c921d24f4510ce631a49c20e8e12700ebb926f8766926b079685a32247c09200e464767a1101133e08670c8d098f83f122aec1e7ea4d044338110072d411950c30899f021e092ed0c90065506570331c19bc08a702530263d117e84f80513825ed19ae8c8e032d01fa446f411950c308c8f065b019b019fe040c44bba296809f00a9f458388de820021195080a0406041782099318c8867124a21060492ca49703de03f181e7c8eba443b0267c11bc865a46470195819ae1918117f08771e7f0f1e443b87958c9103aed0f2c8b465229092250c900cb6068d040e10b4c921e1e7e899f48ff0b46465b03468204a8b5a455d814c80a58478a195c0cde034101329106c041c045fa289c12f68cd746470196832a640960eb88794472ba1dc00fbc0f76074383ed90f3c93d142770267c318c88671226221dc48a41028432d232d90cb88c8e03240325c0cac0cd7066f0335830f484ca4513820d845fc4f4d121e0450032b2241d191c32fa4832843c081421969196c865c464701920192e0656066b8195419ac187a44538289c45fc1a8027a2396a0e28242c428a814484860242944bda19b10c90193c1e7f06184310818880ea264124854a4191e6f241905a321e441e5c0f1e4c8ca174816b48d1a468da19200c940cc7066f019a8094c0966132d0fdb0232a2d19481888d7023603a1d1cec899f0c9e264650ba4064821cf0fb745a3290050ba40b5a468d21920198e0cde02530657079fc8ff4320c87bc455d993087e322aecc9cc72dc5a3c186547de8ddf43508375c0df206fe062b2285c0b2c0bda277f0b4742a308f18e72c2d1d0a8c23bb02d0a168946d6859602ca841950b180b1a023f01be50df48df7435201a841a8c06a606a381b640dc206e606ed01b100da40ddf06f301bc81b0e0565029221428096a23c40e72a17c516b605c905e785f685a3a482c0b6c8c1a11de82bb914ee473608008459104d061946e7a1ba10dd286ea46eb21a841a8c06a403530353c0d400d8f036601b800dc80dd7037c8355c0d720d7b06cb81bc01bf606c106f501b5447348a0702922285c18ac8b1a24a32398422c920585a3a8e2c0b6ca3920f00813651c842c680a0a726e0c328c564e73231ec0c1813a2168e854605ad8306846f004e94275213650a341e01458d08dd5218204b249e881380087223fa0b2a0bdb30d30b4745cb82e6c5f5c14083c02840044132128014ee0aee42b2a11380c0813960c3285a142d12165883141001088a0446040d011c00e428744519d82d1915f6235045c3014e018340b5a457722f180dc8897b4350813f013f423460e791d9b0fb021cf1181c2340428d08d190d4206be03661c9785a3a35e81b2c04e144e32170825041518454e86a106ab01ab0b59c2d19098a1d8f44b38287813fc09ff0fdd8652c5ad41195461e2319046f24f4cf29c2d1d0c3286b4036101b181b1e06cc06eb81be411de84b404cd227390b6c8bdf026ca31590a040c0702f29cb585a321969196e8c8e0325019940c920d1b04af261dd10cc1195168c86184233011e0086c09fe0244022fd08c0889f04470112011ec227c514da19950ccc8cce4647019200c940646032d019a40cdc068c0348834d80cd8069e067581031105e20dd041b01060454a097b425e21250125c096745ad213140bd404ca45c301721141c05110284030380c4a8c57062fa2fe8457422ce4838a3da91eb48de644ef01a85153c8ac80f6287a947dba27780af822a74c2b01a840a488ddf06f30718d34c28b2e02cb017c511de86f246a306b58200211141cf4873c44ef08a9d138e86a11b2d0afb08d524125165c05960350823bd1b9e0de608ff85a286a30d97835f01b30d34c2d190c308bc705e30189516b485e902e4218d80c721466168c861844af220d8081886464647a1925192c9a790647019200c940c97066b81954198e0d0f033501a700d0c08a744a72259c0ac8053505c7012f115b68bc702c88625913c82579106c794e1ffe0665433323339191c06480325033ec19dc0cff0683815100abc054e45e322278232a3ffc0aa0224e111a219950ccc8cce4647019200c940646032d033ec0cd80cee067f8341c0818854402af04f4c11bc843604ff0889d178c092e12f70fff021a8125812be8665433323339191c064803250196819f60cff03448341c0a88055e0e758119511bc890f02302105815368a9a45e38b168232a2d1912bc98770ecd01031094a083609e982d69117e8d1b424411888232a10d809100460447b0296c54d42d190cac865846470325c0c8c068c06679d3d88390b5a853d01195168ca0d242a8087f10814081602210221811ae046c074d01d44117c8656432c21965191c0c97064d01a30199e069a04af261dc16b48b8e3f81046545a3286a50a4c0a4e0527816b01ede07ce07d303ebc100e080e05a7016a40a80867a467b233dd0cf88cfa4647019200c940c97064d01968198c066903370349c1a6c0ca70336033fc0d2a0ceb032c01a640cd0095e44afa59304386896f025c025b812ce8a9e42630871c11bc848840e306184487814650c58470208ca8fff10db08469086c04b9046f2243c436408bf45eb81200090286aa0c308bc70312a1800952c11950c30890f0284822fd0a3284800637013244a741195168ca0fb10c3a24780920076c0775010180b54095f4332a1999199e8668464701920192e0c9a032d033bc0cd80658067d0862411bc9ca40537815050a80854902a50977821b027f825d41195168c8618508c885dc42e88435024b0257d0ccc86480336025dd097485dc04f79fac830c218900fe07eb208ca861850a9a27bc0f8408cf0235079443c28a15d02a0214b00a92054a1090a8030191c095e4323019680d18040c4252903890ad0257930ee84520cca866646470192034da866c05e3105285a3218613f5885dc02d2830dc428aa11404af21995191c0646032d0837420648485191c0646032d01031425a8cae432c219650c900c97064d019b00d2a0ccf033e01a682c98054142a02152809788600028a0c278232a4f4c11bc843604ff01220097888bf4336220d80c90066612bd0ca6032b0335c0cf4054142a021528412a12f208ca8b46430c213e00bbc7eb208ca8b46430c22e3c08381e1d020622d69206406464647a19250bb805de0647019200c940656066b819e0196e0a6f4e5202379086c787a168c861845ab82fbc0bf00ffb106a883c5191c0d2f0c25064602062834c12bc964c0b40825180f5c87a543db227780be0050a026721b190d4206d206ef8379834c2149208ca8837020e02579199e8c97032c04f4d05a4125812be90cc199f0b46430c282c116ac0b5705f7817e00c42062203a883f3d157620c248e4a663923c019ea08caa0b202a0a19e90cf88cfa46470325c19340646032d019600cd01e48081908de424408bf82990633430942d194066208a1048a19950ccc8ccf4334232380c900c97064d01918194e066c032c033e841248abb0e9c215092392091e02480825412ec8a9709750a2704fd027f8fe0c1dc902242d1912bc895f4b26061dc123e049640d7046545a321498149c0a4f07b781f381f2e8540455d819e919ec867c464701920192e065a0340833fc0cb02070046f210d809100a9a447b04608232a243c117e84800241055685a32186140888abb0ea3a66280bb80bba05dd81778188c0c371025a1070081886464324a32380c940ca6032b0335c0cf40688065b81509409c84360f22103d9020a12f113fc2c5a0a82867a4647019180d02040c420c8aae83de01f941f8c7702168c861845c78107008189e1d032322d69191c05dc05dd81f9519fc0abb0a9d046545a321028102c0442044303a680e8a88be455d819590cb08c8e064b81a30199e067c04af261dc0a828b8f16b5046547ff87eb108600432046d837fd0e0a0e1f038e21008080808ce023487eb5084a1fbb400505300a8306664667a1920192e0ca703360196009788a2704fd1fc18fec07fe10d188d1a464701920194c0656033281954fedc2d1916b49fe705a327f01171c095e4ecd819950ccc8ccf464701920192e0654065381960fed434bd0d308699434d232380c900c97064d01950194e0ccf032c85930114e0897117d0b46486b87edc16b48a660304815010a8285490fe021a610d32869a43240325c19340ca703360333c0cb204bc4b260289c112e11823ec08c26469b21904191c7c62178c092e0c3ba45f04bbc1a311a368c8e03250335c1a5e069c0858a27fc178e12f239d2381a168c9e090f2887d503e728401052d01090086a049602a02257d0cca86664667a32380c900c97032d019b819de0cfb069b034f80c9c0cff034481a400d2a0658034c820b93f101f664fb222bf83af41195168c86184447811243ef48b0702c281870153c8bc605ad218000b8c184a08ca8b46430c215103ebc08de4537a243c171e05c402e3022fd0900048202408132823be851404ff831d8312c2d193e7805440faf029bd0b8c061848d20c268232a2d190c308a6605ad22f1816ee8a9e447b0316c58b41a311a369e1d46470192808440665066b81a501a5e066a0b26061dc12bc9681020e0259c0a80854142a4815280978851404ff997c87ff81dd81f3e781e0800861847ff87c210e94077607cf83f9d0c380e5b47e3273a40ebc84250f8c87c61191c06460206220bc0b2a46a60b2a05a146e7a1ba90d4206a606eb81be41bd4796608a40a670add057c0fd30b46433281a501a5e164c0c3b8257916b48b8e030006128df0a42c5178c09ff05fd8190462fc20fc3e047702168c854048c982998d38c79610cca86664667a32380c900c970323019680d2a06580206220bc3da49e084f77015f00ee807be03f51eec82be0f9b857f07348232a4f4c11bc84780244022fd08c088370224015010a581edf42be0e8f82a30716011de86b44350837381b9e059502be01681163e8c57030012b08232a2d193d1693d3046f211e0091008bf42302227c106e088e02240150114ae052c05ad22e183d28040045a3a16540b428dcf437421ba91bac86a106a301a981a9e06b403720375c0df20dc706f501b543d321e9c0f53a14a414ac2bae3d2a840045a3a3ffc088c0e9e03a823a3d15ac85b645bd118387a7a4b4d13bc3d7e0c3285860587815a43f547160477c391d0b2a05a1437421ba91a8c06a606ab8356cf3041001168e8fff02ca816851b9e86e84374a1ba90d420d46035201a980d4006cc036f0365c0de00dde06f50797c3cb6849102490249c1dee0efa45af816c80eaa9e6405db0766c0bec8ed743b5271fc32e804f009c509eb076ba22b8182c13a60a8c5ace08008b474294814a855b410013ca4209a2166460e168c987704af22d69094a1d9a08191e040e430b46433d233e9191c0c9a032301a300cd018703a7b095e441b022fd121e78de112e50ee08ca9e364332a333d191c0c970323019680cb0040c4e52044310910237a08ca8b464c3b8257916b484a5053302e3829fa040c42a0219190c92854902a5032380c9419ff466b832dc0cd4045104b38237913fc12f20d188d1e4647032680cca064c0c3801031092c257e168c842502a1215050a581a6d46470199412bc8b8f020e197b841f9d47857f1aa287f3a396d269e1d7a1ffe075049a78734830ca373d0dd086ea46eb21a841a8c06a606a781ad00df206f006f501b5411de8c564e732140885a416890b1823be08ca8b4647ff876303b800f27076701c280f308725479b21e700f2a891b04d781914157616e70e9c219e90cf88cfa46470325c19340cc6034081a300cb006680cf8074493540890f045fa118108a00482024001031082a04ae44a722e3c0b8a15621ffe04d10ea38389c0e8c0ee603e601fa01f8e0f7a03f221f980e588fce448d826bc0c8a1d84451d814683ab206194ecd81ea90a040a060e7421ad11ade86a106a78377c1bcc06fc0e732315918f4718e3a1a1862168c864643262473d191c0c9a03328347830ee095e45c70b5a821a8125823be257e3b1084d10ea386b2c3f243ffc0f30872545638f368232a18611ffe1d7d079383b380e1474da1ffe04d10ea38389c0e8c0ee603e601fa01f8e0f7a03f221f980e588fce4eb6873a875d41ec93a221d590eb083cf90a140524436921a840d8406c6025a1cbb8e51069e439541d4e03f1274250af8082f3aaf08ff046f9c808902816850b448596030ca1630162e1ce84b4e8c568232a435c39481cf04d280237939d6690e168c8abb0b73874e10cf48cfa4647032680d1806680c3b8257912be8b5a424b10728a2d91ca860b186183cc21c951e6c879c03caa2aec2dce1d124d502672135e21af602330243c19ec867c467d21920192e0c9a067f81a240cb00668045fa118108a0040c452d01054104e095f454fa28bc162c8c5b184f1ce91d5d061843d9227780f54940b430d1cc9892022f18bdb42d1908188a5a021a8125812be866543332333d0cd08c8e03240325c19340cef032701a6419f4082e4d342223c08920a6f4e71a171886c4119521ae1a3c4e52023790910443615fc4c6e15fc4d3e1f8e0f7a11df107105a3a151883d4119539441a790e5502379121e08bf42280103114b40435024b0257d0cca86664958232380c900cfb067f81a240d2a0544058b01801178c2a7a168c964c4a05a1995199e92b0432003238192e0bfe034601a6416b48c0f184d050a02922133109526fa617d485c90bed05244369236990d420d46035a037ec11de8b1a0c690cb74c2601969196e8c8e0325019941a3667c2121e0451117f0656432c23238192e064603460333ccf841794344217da0880847c09cb04aa09d30400420f020ec274c15180d580ddf06f30110117d4886f179f0abb0b73867210cf48cfa4647032680d1806680cf803db90a141e9a38b071d6168e861942a3109f8e35840087ff840490c8a0df64398a5b443b1471a538d88485050b0393d20ce8afe0350246b42d0c2cb8e35410a0413468788cec719d142c1d620eb08b2e0e31a11608f8c18650a8c695e147e0521051b02cb838b284f0022c047c8d51c4a2c3ac43ffc116c1b580df886fad13ae0a3f051b070340fcc072c47e722cb8e2541920657410013848882f04270107810761b694787a12190d420d7646bba1ab01a8c06a4022021b201b36086703d92119513bc07aa426c82759181c11cf0206211242f448c9b4327232380c90065a0657023790910118237ba040042a301aa01aac06ac03620367c1bcc0440421d22099085c8d4746a7212c409e406a406a782fad0bec8df606ed96ae87ff8166038129baf0ff91c060dfd9b64835086a88200215181076083e0243235d90d788d46035301b701b7e45aa08008546041321a891a8e8d460352035d81b7c0dba36f10fff0809219140ff80fce42cc1b948dc322cb8df444b1820046f91146e09af04d71bd58dd886ebcdf04151054f468685a346f5c0e589bdc43509b6983560373c088085a04d299b5f8dde06f4437a486a10354085e8db50e4f8db226f300b408dcf43509ba682a306df00c32854606ab01ab00da40de6022021491087484c0063386e5017d48bde18ad1a7b02d0a6ee02d04376c8c1c18650a8c1ba6435081b481b9c19670a490a160dd726e903f346e703d9415180dd88dda46a301a901b7c0dba22d5040042a31b9885a3a1865177e05e00838a15711bcc86a10dbd040042a306e550d4206a006db81b78dc4c373cd53410010a8c06fa46fb237dd1a8c06a40353036f81a8e0dbb041321514107c2ada1ffe07fc0398a3f390b301b720d0e0151836c89b77435081ae81b6e06de0d13048683560373c088085a042be1b5f87ff828dc1ed69b6a43508373c31b416860d182d6a0d7462c2080086a0035d020991076121a080085a149312373d107645b20a8c0d560369037380874852442820b1f8232a2aec2dce1aa0087306bc432cc867a467b219f1191c0648064b819680cd2066103360196011bc848802771b3f835021a841bcc1071279d0465423021120111e08f6023c811e8d9b4277c09e43d3a1ffe1af60d7ca65ad0a58093a0c3d06c7d27a286a046a3a1a840d4806d206e7837d820241ae60d6703d6d1ed68f36450b19d387ff81cc51c9e8645050b0277c165c0465433d233d90cf88c8e03240325c0cb406690330819b00cb008de4244011810890088f047b011e408f40e4e472d265ad0af8052c02d0a24e81bac987a06a786750392c3ffc1e34864533ab06184d76067150c820c5a184f06994c66a325c0802067c33950b46430c22f18178e19b64cd391bd830ca151827a286a046a3a35390d4206a406a781b481b9c0dcf06f3037d81bb61071086082fad0bec9ace08ad016850b40863232c909df05971aa682780e4f87ff86b1c0e628abe0e590fff056382afc7e743ffc0e488ac71e350fff07f3a2b1c72dc3ffc084a16e70ce4219e90cf88cfa46470325c19340651034081a301a4e06580334067c033c2087a02ab22abd0a6217b2191c0bfb32ef05a142be0f6682be078882d0a15f075dc2aeccb8c2aecd0b445cc32d415180be00486435d235d90d7886a106a301a980ddc0de6036e036fcd43415181b9e86e9437521a840d4806a606db81b781bbc0dea02a2912e833001994127612ba1ffe07314392269ec33321686105c91d0195d0dcf4d2e86ea85a3219190c988c8e064d019941a3c14fd0c3b8b5a862b22f78cbd4325c667c2d190c8c068c08f0840c825504ea8c380103114b41502142c393e0a8a0ab6453b082685a3a2fad17d485bc32e906a103530375c0df20dea234511b41bed06d206e70373ccc0417c02ae41ec90af8045824c50a670b40a45ed0cca8ccf429603238192e1125468b01a64215616521b9e68f60818887b4647a192032941a980dd4057c0b430b464d19a14b0346e1a1a08190a670b40a251c08a4481e168c919308bd853f430ee41de08008546041321a810d420d5603690674c21d415140ae42ada0a4886a10da50afe0ec50b4745bd016f031a411548f8c680c30cc28587b5c24f82db41931239e8c9a030491438232a109413b416e70ce4219e919ec867c467d232380c900c97064d019680cc20cff032c019a033f2237a1b4e06e902922319c59fc323d192c8648064b8343c0d0c61b2091008bf42302223c089008f6023c81031106c67a6168c96810a7e8134033b010320dd2168608a41032168c895e4257213441276852c02dc0a9f851704608299015590832041804af228b845fc14911b2e8d461b4d095f424c8b5a8268893b859719d2836a8140429243c19142c045803c4215f093142968108e150a0bfc24ea289411be081911bf316704e8489404d985a3218611ffe19b6433d233d90cf88c8e03240325c1a6c0d26034c8189533501792336685320210854185a321861319a18b34324a5b9d0c940847034e066890c4a8b6f254b067a464701a301a6c168016b50b46430c2103131aa18b54324a2d690c940c0f316d057c1cb50b47430ca31dc0b9817c6168e999002f8a1730c5cc65f430cc45b06f341004092c18b348c2895f834623479191c0c9a033d01930081891bf0299065743ab414910b4099670b430c7731730600184f18d516b50619462b2412463f419048cf43f7d158e658e0c32854606330bcf82980435c31b2854143048473ca254431d153e85320bcc8cfe863399648a25046f8c59c15f058fc3ffc0fe898df43228375d235a654628941506133e132a157605310340834580d22055842e421824593c2aec2ac42fec613c18650b0c0b0e0b410fff0563815887dfc11950c30865a069b034f811bc86254607816480bd2064018ed0cd70697825ed0a28309a198e0cde025304ca8232a1861160e058503a401d790a9c8cfe4c930cff8232a186113de04f8073d81e450eb2897a466ba19b1191c06480323033d8c59c2d190c308bba02ef01e651e8c899f0264a423c4bbc3a38c8bc289c4bdc6410320c87e2455d814c4321a11cf08de8103114b414fa168c861845c38303c0ab086254948868283f122aecc7b411950a2a05160289013b81d5c897b466ba32380ca8065a065f02298120e237a168c8ebb4c5aa635416b4852c03cb23cfd133e18e84647033f80d100b16153f0cc6033701a58094c04ca45eb060a87ff81fe021821fe61ffe0fe6086087f4859705a187ff815f07ed462acc5f4181031a4309d0c82633e0d188d1e4647032680cf4064c31670618487d12a68697a1a65191c0c970323019f0c59c1a9037341a891a8e8d4603520366820ca04e9427008fe85a32435c22d298b3429610768577a15e10af815960d381896239e11bd020625128b59421bc4c3c1160243443051bb68d4f06a713d18298111d864b865885a3a1518c49418610d188d1b4647019280cc00cd7065b819a80d38093a080aa1895086c0bc730f50501029221b490d4206a027a30a2e12f706a046a721a841a9e0ddf06f30376c179e05b645ed05f483462346d1a3c8c8e03250326819ae067a03350193014fc85320206210d412f6897a44cf89678268824b84afc1a3130de8c8e0cad07ac4276186b8212107c8ae721220089011820ac82b7a2f181eb22cfe1eb2168e854606db81b781bae054502ad214e82db414912df0607210dc2a7a2dce10320d481ada251613da0c328a1b031f023bd24b816860da486d543508353c20920dd60b430abb14df06b4037f05e40477c1928324c3ffc0c8c06810693810310bd805320ab1180f4c0f221bc140e182e05a3a2bdc1d7e97ed0a272261d20ce86a046a3a60a50d4206a402df037981b0c05f445ef84b582f302bdc1d7e97ed0833a1a811a8e86a10352035e80da40d8602508149109828a1a096b18192f1f06a11baf0dda037c042cc6174419d0d448d4746a301a901aec06b60477a286c08aa5e360c328af7075fa3f592ff6128d4350835e8094217e845e7179a830ca1a811a8e86a1035201ae01bec08fe458d8c5685a3a186516b605e60bf6221bc140e089a0946a1a840d7008fe4833a2c6cbcec4a3836242d1d2fae85be094701b100da40de60bf121468bd0444c837e41491098884c24833a21f81a8e8bea43520265c1b0c12d6226023be251a86a10369037980be885f642b005e9c0be286f246a301a88833c1a901bec315a0c308619457b83078181e0ebf43da213600c4a84f004570315c09fc0c56426f21be5111c06a10358846485a3227e809a204950b262490123be8668421a82a5c19341798067d02d690a62407e2f4808ef4b6886b6828604d48bd0424bc14b420ba0c3285244282179a862b2351d0d4837da2da4315a23c010320d188d1e4647032680cf4064c080fa14c820642cdc63f42bdc75fc286862b42cdc243459fc1d7e848c0b6b22ae80ac00ac603f223eed2db8164c03cc25b9c2cb4867a467b219f1191c0648064b819680d180d36032701a400d3217120b9101e892e70886709a905d690d42175c4200228e820248be7037d237d91a8c06a406c70351c0f6884ce425488268baba5d08baa410010d4006b42e8306d20292214283da410010c32851a0282012f818ac86fa46fb235180d480d8e06a381331104c89460417812b9125e10322e5a186211de8826447f820bc202a840c449782968089420ba2e521067430c218651a8e86a406fb040482e3e8504062b218d40c4a864102ff0c278833a351d1a9c86a406a7837d81bb65bde09a0095f449791428833a1a811a8e86a1035201b100da406b606c30261d11de84b54286168585a3a21bc140e106743502351d1a9c86a103520353c1af406c40369037981b0c0df606ed840482dee04c444c3a1285096a85be02fa2265cb42c1a906d3c2d19168e8618430ca17880bcc0bce02db23159170c063505ad218950930052c05ff8b7785a3219190c988c8e064d019e81a3c054242a0a14b00a622d6a0cca86684647032680c8c0cfa2cb516cd423c05b3d20248df643520351c833c4f3d15f43f5a0a8c169b4833a1a810d448d4746a721a841a8c06a406a7835580d5806c406cf81b481b9c0de606fd035d80d6c0df606ed823bd202416b1021d0440852d0542822025ab40bec897e2d470b4742e4816d916f407b4427801150142c1155489c852485a3a186522ce05f6490582f388d7c1bf11a9e35be20ce86a046a3a1a840d480d56035601b481bcc06b606fb023bd20240bea4220218650a8c043a45e70130018ac8a1b03da213c029242f1c0a10189609a044ea181e1896168c88b60ac80592913f604480244011810cac8cae432c232380c900c970323019c00d180ce70667819f02c9807984b2d059552ad0040c4417859342a440b5a45c3053f40f4485f00ad801f9128b63eee15740560056301f91246a3eee2ca6156808190b464417859342c200b5a424c1420889b04008268812544afc1001168c947f0a73855700f3095ce0aef05815105e04010b1e02d69226c5842168c861847ff8126012be84ae45170287c144c0419041b01070117e86564657232bd0cb08c8e032401928192e065a065f019c01a6c06500673833fc0d120d07033e04055120e84d80437026ed16de05b905ff815000c4a8b1602c90157854fc1001168e8b8602db2179822d8040046f302fa9202490f11bed0b4645a3a57b016b48b860ab4010310c92864a065b8405511fe08ef435a21ad91ade86a103520353c1bcc0dda037e016d9202405e617d5049804afa28bc144c0bfe0613a34bd0d308c8e03240191819ce040c422489bf820022d192b7c15cb05ad2126012be84d003d1217c00fc893d807dda20991576082f29250465468da5504aab41195168c8d4746a721a901a9e06b606ed823bd2a4408ff05ad2480046f42e1829fa156803d1217c00fc895a34417856d02a463eee2b608ddb46a7835389ec41001168e85b6481101798104c86a046a3a1a840d480de606fb040482fb4545808188fbb4324a1928196e1015447f823bd0d6886b646b7a1a840d480d4f06f3037680df810222a5d0b4645a3a11e0122c147f03cc221bc29ce14e04a6d054b41f7690220aa4855582ab8152205ad22e180b6c85e60ab4010310c8c86494647019280cac0d2f065b84055121e04604ab5231fc2ad204ae45c70c268a1d05f6826e0c2784978112412be8a2e0513011810cac8cae4647019200ce00ce7284106654667a5069191c0c970224943e83462346d1a3c8c8e0325032680cac0cb70326040550818890f022484608232a2d190802141a0a91054f816b48d1b4a5921928121e461e168e8b860252853f40b6c84ae43d1217980928144e436221b150d420d46037c8379c202451222a3684010a0d054882912095e426801e890be007e4455d94d285a3a2db8093005b644afa17b809a01e8a168e94eb0a8b016d916dc53ee2a0a8c8e03230196808189015422485115121e0abb023021f910cb085f0064b81e89199e53f60cca067a0a7e81e890be007e4455d814c42a0c13400948257a168c949245ad22aec0d188d1e43f223238193405f00332819300f44840c4268024bc4afc2e1817b61492455d87e4855d01580158c07e447dda5348288a535e29ba90124a6c86f98a6d0533c29962fae1bae86a1035604408a49210310a6206464827054188dfa19e928f219f220440fbb4a6402fa91bd68d4f0357044085a322d1d0bc405bc02db22e18172c149c42008506829548a2e0517852c816b48bfe024c014b0184e8b77434c2192034841a311a368c8e032501958196e08bf4228101585a32516912bc8498041b02d690d188d1b4647019280cac0cb7045fa243c80ac5249157607e442a3011010d5886a106db81b780a8a2ade168c94450206219190c988c8e064d019e81a3c48ca168c84a504a382d690f44868c42f8032380fc8867a28b704d1024a8513512be86654667a3238192e065a032c13d48200221bc28c6879842f1051350bec882f041321a811a9c86a106a781aa01bb61022085d09fa28b9043c09950867043781e6113f404d1024a845f44afc12544bdc2aec8dfc257d168c86654333232380c90068c034802d6917fc052c16ef082f104d0a07098909fa026881254a1541084108e10320c3291d705ef8c568224829680a84867a433e23238192e065a032c04055121e11821bcc86f446f5237ad0d4206a403530353c0d400d8f036601aa41b3c06d4035701364a0fc257d0cca86664647019200c8c0670067381031089204d81375083f09e883c5927b014131f7706654667a3238192e0646032d019609eac10010c1c13d6057b84fb9146c04f649fe0826830c227e809a2049504afa19950ccc8c8e0324019c01a6c0ce7026c018950bfc26ee0800882f041d8107813ac844046070219c10de11cf03cc2103109a2049527b70400429221ed10a1407a24268010b9105e083b020f0110109d288670437830380f3091cf024a8103112be8a5a022491d182002213c413423e822041031202a8450048788bf820022138413422d89e2c1a811a8e8d4e435081a901a9e0def06fb0376c8b7c4e9908fc13a727730c9f067f021b854fc2d1d17d68bea463f216f0182e16da0c3288560833a1a811a8e86a10352035e80d8806d206ef836181bec1352029224de018ac8b1b1fad128e1bcd128e06bd01b100da406d606e30377c1bcc0dfa030ca20fc10ac08570833a3c59257a0d4746a721a901a9e0d8606fb0376c26d61352029224de018ac925103cc227e809a2049504afa19950ccc8c8e0324019c019ce04d804dd226ed111c0bfa056b8fd685a3a18650a8c0626063d8286817d68bea425a816f009420bcf443784c1830c2186509f805050503831590f30863502688125412be86654333232380c900d360653819b019ce062542ff02f1c137e897b44138896827807b4847d8440896706198200218650a8c131b444381110088a0474047503a7808e00e7a4976a13c0136c04644967a1ac50d648d6644ab81a841a8c06a4036101b300df20d5706bd81b141ab40da7037481bd00b4285a24990214680c7c050a062b212d408808632021d21309241612860c3284e84292218f018ce315a0c3293030989a13e409f40f5f427804b142924419d0d408d47435081a901b9e0de6035b016850b4490710980823bd260084850278128b830ca1618957c237c949c4a3c0b4285a24833a18650d408d47435081a900da40de6035b037d820e208ef42cc8121418ac8c670a490400430ca221c08880445023a023a81d3c073c44f3011910d6286b246b321a841a8c06a4037c8365c0dd205a142d124ab90c328c67031889c6830ca13e409f41492162e411610ac1ce60d628d66435081a900df206e9037a041842d0c45b036944a3836942d1d0dac0dc606f301bd8257a12ad15ad0b4742a30423452f42d1d0a8c05a24374235181b5c0dc702b5215a50b82297a25581862251e168a0b2c315a241a181a0cca8ccf46470325c1a6c06990312a1900613c10010852209a0c3286a046a3a35390d4206a406a78373c1bcc0ddb02d0a168920441065463d0beb82cb1065822b082683240d3782c08fda86e7a1a840d40419e0b183f6a1ffe08c702310231824f807c603fca1cc520ce86a046a3a1a840d480dcf035b125385a3a18650a8c12270933a17e817ee05ae062703fd91ccc9067435021a840dac0dc606e70373c14bc05a2456b0b1f892da10980e520e5e439811f682d0a373d0d4206b4035d01218477c41a06e7c48c120ce86a046a3a1a840d480dcf035b1252891405a1892507b485a3a2f380c688bea42fb22de80b9216da0b428f5f24510b4745f5a17d90bdc05e202db2482c0f2489fa02688125412be86654333232380c90066903360259c4bb41509237e0a5a0819054242960b5a820021ca41cbc873008b60373c0b4291ef059708ef82002186510ae04290394839790e600e66041321a811a8e8d4e435081a901a9e0dcf06f301ad81bec0ddb02d0a168911de902202cc91f7889b102285bf02de82fb42d1d0bcc05f642df04c2841d2478c332c373d0d4206a0240311ad0d410826080110161a370619435b235bd0d480d4f06ed01bf02044104d0bed11ef0477a2cb80b428dcf435081ae8243418650d688d6f43508353c1b9e06fc02d0a16890b2c0c56458b8e5a86470c9e88548558829a0b5a864706468332a1999191c06480334819b0839c2379230c1996168e8beb42fb217b885ac2c5c62b414e4413446ac41741920327419192342471e168e914608d2853c8206229680848150a0c3086464324a32380c940d2f034e11b6832006258211014c82a0c18610cf4867c46470325c1a6c06990312a190061341a906ed42fad0bec8bce02f30315917b416da0d42373e12be91700c9d040042d0a45b06e7c2c5c824c10d846f42e685f5c1900897c1460613443048c1c32380c820d2f184d0d2f184f06d206e70373c22c614921a5e869946470325c0c8c067c231b066543342323819340646067d045ec20642bf8777c2bf815fe3eee191c1a320c940cb711bd0c8e0cb50668464d0cfa85a3a18650bec8beb45ed82f7885b425ed22e2199a08440a670a8106464324a32380c940d2f034e10b186470d2f835086c08324066c832406668859817d9217c2fae0d4206a0104d0545156d0abb0298053e85a3a18650bec915f17d7061942a3016852266168218cc0c56428322f680bcc16da0c328485063d0149118cc315a0c328546021d2452c090c852442820130018ac8c7a17d50619428d0286c18ac8bce0c690b4745cb053c827504da868f0b5a833d233e9191c0c9a0323019a00818842204a3895e830ca151818ce2c7a1bb6882646a78d4e8633908386a7835bc477c422c20041904312c2d1d17d68ab745f5216f0172c2eda0a4884864503104985a3213b808a410ee430482d691a3490880d1d04ee02108435c2a0c2d19191e8c96432621920192e0c9a068781a181a3c056405ad2182456dc223c2304108408a422fe168c90d702a021084108e040c4323219250c988c8e0325032681a5e069c068f10bc83250d1b85a3234d90d388c8e03250347c1a360b5a45e30b7783520351c413424fc2db42b7d168c8d0f486fa19200ba40b9f068d0b5a87ff8438909ac09af1e350fff0398a26b8392434391a1e8c8e0324034bc1a6e10b143208c2685a3218610cf4867c46470325c0d180d36034c842c5186c42ee0c248c970d3306480d310bfe16b50c8e0ccb0a9f429f233fd0c9033da1b9e906811df0b4745d7017642db42d1d213a18662162864106132309d0c120bfb16b50c5642f285b6863d852488488b4785eb062585a3218612156062545f7817e0309419000c10309a168c86814341232380c90067a068d014f9173e05d216b5063005bf0bcf884b816d90b980bda030aa18c062b42d1d0c328b7e02f28185518ee315a175e05d50b6d105119af0d460d450b7f05bd85f6841321ad90d48351e0c900c97068781a180ac815ba0b022c7e1bae8dda435081a901b9e10650b41042208190d461b8f0bea45f5a16f05e7c103116b4864c464d0d1e84b384ba8252840c85a3a1865177c0bbf17d5046547ff81f141fce237a0b18168a0d421ad208008426104d0619435b037d8816c2c6862b416890bec8beb4319031e862b419e919ec8c8e032401a0419fe055542a6217a0822418f8292424b84bb43238337415550d028c8e0cf5063218ad064c0819040c464d064c830ca1ad00df208ef42cc8c5682f10bea8232a39f80e94237a08ca8728072d88de8296014c481c41be462b41561151c156608ca8b464819023790fe00fea16b50b4643e103e385ad42bf80b2a168618ac8b1a11df046544f703dfc46f411950fb80f7611bd046543de03f1846f42d1d0bb005d60b6d0abb14ff046547ff81f140fac0fe70206223790c92864a196f046543e003f7846f418651ffe100803fc01fe51fec07c107ef81908190e315a0c328fff0643019100c8a0ffe03e301fd00ff8315a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17828 21923 == neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17828 21923 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 4] (by decide)), (m.upC 0 0 [2, 8] (by decide))⟩, ⟨(m.upC 0 0 [2, 16] (by decide)), ⟨(m.upC 0 0 [2, 32] (by decide)), (m.upC 0 0 [4, 8] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.upC 0 0 [16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [8, 16] (by decide)), (m.upC 0 1 [8, 32] (by decide))⟩, ⟨(m.upC 0 1 [16, 32] (by decide)), ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 18] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 34] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩, ⟨(m.upC 2 1 [3, 0, 18] (by decide)), ⟨(m.upC 2 1 [3, 0, 34] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [1, 11, 19] (by decide)), (m.upC 3 0 [1, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 19, 35] (by decide)), (m.upC 3 0 [11, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 11] (by decide)), ⟨(m.upC 3 1 [2, 7, 19] (by decide)), (m.upC 3 1 [2, 7, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 11, 19] (by decide)), (m.upC 3 1 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 1 [2, 19, 35] (by decide)), ⟨(m.upC 3 1 [7, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 19, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))⟩⟩, ⟨(m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)), ⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 0 [5, 0, 12] (by decide)), (m.upC 4 0 [6, 0, 12] (by decide))⟩, ⟨(m.upC 4 0 [0, 12, 20] (by decide)), ⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩⟩⟩, ⟨⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩, ⟨(m.upC 5 0 [13, 21, 37] (by decide)), ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩, ⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), ⟨(m.upC 6 0 [2, 14, 22] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩, ⟨(m.lowC 6 0 [7, 4, 14, 22, 38] (by decide)), ⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.upC 7 1 [3, 15, 39] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩, ⟨(m.upC 8 0 [9, 12, 0] (by decide)), ⟨(m.upC 8 0 [10, 12, 0] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 1, 25] (by decide))⟩, ⟨(m.upC 9 0 [13, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), ⟨(m.upC 9 1 [11, 13, 41] (by decide)), (m.upC 9 1 [11, 25, 41] (by decide))⟩⟩, ⟨(m.upC 9 1 [13, 25, 41] (by decide)), ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), (m.sepC 10 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 10 0 [11, 14, 2] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 42] (by decide)), ⟨(m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)), (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.upC 10 1 [2, 26, 42] (by decide))⟩, ⟨(m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)), ⟨(m.sepC 11 (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [15, 3, 43] (by decide))⟩⟩, ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), (m.upC 11 1 [10, 9, 3] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), ⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 28] (by decide)), ⟨(m.upC 12 1 [8, 44] (by decide)), (m.upC 12 1 [4, 28] (by decide))⟩⟩, ⟨(m.upC 12 1 [4, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 29, 45] (by decide)), ⟨(m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)), (m.sepC 14 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 46] (by decide)), ⟨(m.upC 14 0 [12, 6, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 30, 46] (by decide))⟩, ⟨(m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩, ⟨(m.upC 17 1 [19, 21, 25] (by decide)), ⟨(m.upC 17 1 [19, 21, 49] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), ⟨(m.sepC 18 (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 22, 50] (by decide)), (m.upC 18 0 [19, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), ⟨(m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 0 [18, 17, 23] (by decide)), ⟨(m.upC 19 0 [17, 23, 51] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 19 1 [18, 17, 3] (by decide)), (m.upC 19 1 [27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.upC 21 0 [17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 29, 5] (by decide)), ⟨(m.upC 21 1 [20, 5, 53] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 21 1 [29, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)), (m.sepC 22 (by decide))⟩, ⟨(m.upC 22 0 [20, 18, 30] (by decide)), ⟨(m.upC 22 0 [20, 30, 54] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))⟩⟩, ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), ⟨(m.sepC 23 (by decide)), (m.upC 23 0 [22, 21, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 19, 31] (by decide)), (m.upC 23 0 [21, 19, 31] (by decide))⟩, ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), ⟨(m.sepC 25 (by decide)), (m.upC 25 0 [29, 17, 9] (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 25 1 [24, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 26 1 [24, 30, 10] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [25, 31, 19] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩, ⟨(m.upC 27 0 [31, 11, 59] (by decide)), ⟨(m.upC 27 1 [26, 25, 31] (by decide)), (m.upC 27 1 [26, 31, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [26, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [25, 31, 19] (by decide)), ⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩, ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [30, 12, 60] (by decide)), ⟨(m.upC 28 1 [24, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 13] (by decide)), ⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 21, 61] (by decide)), (m.upC 29 1 [31, 13, 61] (by decide))⟩, ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), ⟨(m.sepC 30 (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 30 0 [31, 22, 62] (by decide)), (m.upC 30 0 [31, 14, 62] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 22] (by decide)), ⟨(m.upC 30 1 [31, 26, 14] (by decide)), (m.upC 30 1 [31, 26, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩, ⟨(m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)), ⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 27] (by decide)), ⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [27, 23] (by decide))⟩, ⟨(m.upC 31 0 [27, 15] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 15] (by decide)), ⟨(m.upC 31 1 [30, 63] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩, ⟨(m.upC 31 1 [29, 23] (by decide)), ⟨(m.upC 31 1 [29, 15] (by decide)), (m.upC 31 1 [27, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩, ⟨(m.upC 31 1 [23, 15] (by decide)), ⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩, ⟨(m.upC 32 0 [33, 48, 0] (by decide)), ⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [40, 48, 0] (by decide)), (m.sepC 33 (by decide))⟩⟩⟩, ⟨⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩, ⟨(m.upC 33 1 [35, 41, 49] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 34 0 [35, 38, 42] (by decide)), (m.upC 34 0 [35, 38, 50] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 2] (by decide)), ⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 50, 2] (by decide)), (m.upC 34 0 [38, 42, 50] (by decide))⟩, ⟨(m.upC 34 0 [38, 50, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.upC 34 1 [38, 42, 2] (by decide)), (m.upC 34 1 [42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), ⟨(m.sepC 35 (by decide)), (m.upC 35 0 [34, 33, 39] (by decide))⟩⟩, ⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), ⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩, ⟨(m.sepC 37 (by decide)), ⟨(m.upC 37 0 [36, 39, 33] (by decide)), (m.upC 37 0 [36, 33, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))⟩⟩, ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 38 (by decide)), (m.upC 38 0 [39, 36, 54] (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 6] (by decide)), ⟨(m.upC 38 0 [36, 34, 46] (by decide)), (m.upC 38 0 [36, 34, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 38 0 [36, 34, 6] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))⟩, ⟨(m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), ⟨(m.sepC 39 (by decide)), (m.upC 39 0 [38, 37, 35] (by decide))⟩⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), (m.upC 39 1 [35, 47, 55] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 7] (by decide)), ⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.upC 41 1 [40, 45, 33] (by decide)), ⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 42 (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩, ⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 42 1 [43, 46, 10] (by decide)), (m.upC 42 1 [43, 34, 58] (by decide))⟩, ⟨(m.upC 42 1 [43, 34, 10] (by decide)), ⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 42 1 [40, 46, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩, ⟨(m.upC 43 0 [42, 35, 11] (by decide)), ⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩, ⟨(m.upC 43 1 [42, 47, 59] (by decide)), ⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [47, 35, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [45, 60, 12] (by decide)), ⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩, ⟨(m.upC 45 0 [37, 61, 13] (by decide)), ⟨(m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)), (m.upC 45 1 [47, 41, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [47, 41, 13] (by decide)), ⟨(m.upC 45 1 [47, 61, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩, ⟨(m.lowC 45 1 [44, 47, 41, 37, 13] (by decide)), ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 46 (by decide)), (m.upC 46 0 [42, 38, 62] (by decide))⟩, ⟨(m.upC 46 0 [38, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 42, 38] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 62] (by decide)), ⟨(m.upC 46 1 [47, 42, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.upC 46 1 [42, 38, 62] (by decide)), ⟨(m.upC 46 1 [42, 38, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 47 1 [46, 45, 39] (by decide)), ⟨(m.upC 47 1 [46, 43, 63] (by decide)), (m.upC 47 1 [46, 39, 15] (by decide))⟩⟩, ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [32, 16] (by decide)), ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), (m.upC 48 1 [49, 50] (by decide))⟩⟩, ⟨(m.upC 48 1 [49, 56] (by decide)), ⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 1 [50, 56] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 53, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 17] (by decide)), ⟨(m.upC 49 0 [48, 33, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), ⟨(m.upC 49 1 [48, 51, 57] (by decide)), (m.upC 49 1 [48, 51, 33] (by decide))⟩⟩, ⟨(m.upC 49 1 [48, 51, 17] (by decide)), ⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 1 [48, 53, 17] (by decide)), (m.upC 49 1 [48, 57, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 57, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 34] (by decide)), ⟨(m.upC 50 0 [48, 58, 18] (by decide)), (m.upC 50 0 [48, 34, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 58] (by decide)), ⟨(m.upC 50 1 [51, 48, 34] (by decide)), (m.upC 50 1 [51, 48, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 58] (by decide)), ⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), (m.upC 51 1 [50, 55, 59] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 35] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 1 [49, 55, 35] (by decide)), (m.upC 51 1 [49, 55, 19] (by decide))⟩, ⟨(m.upC 51 1 [55, 35, 19] (by decide)), ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), (m.sepC 52 (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [53, 48, 60] (by decide)), ⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 37, 21] (by decide)), (m.upC 53 0 [61, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 21] (by decide)), ⟨(m.upC 53 1 [55, 61, 21] (by decide)), (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩, ⟨(m.upC 54 0 [50, 38, 22] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), ⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 51] (by decide)), ⟨(m.upC 55 1 [54, 53, 39] (by decide)), (m.upC 55 1 [54, 63, 39] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [57, 60, 48] (by decide)), ⟨(m.upC 56 1 [58, 60, 48] (by decide)), (m.upC 56 1 [60, 48, 40] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [60, 48, 24] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩, ⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), ⟨(m.sepC 58 (by decide)), (m.upC 58 0 [59, 62, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 50, 42] (by decide))⟩, ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), ⟨(m.upC 58 1 [50, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 56] (by decide))⟩⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 44] (by decide)), (m.upC 60 0 [62, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 0 [56, 52] (by decide)), (m.upC 60 0 [56, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 28] (by decide)), ⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩, ⟨(m.upC 60 1 [61, 62] (by decide)), ⟨(m.upC 60 1 [61, 56] (by decide)), (m.upC 60 1 [61, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 1 [62, 28] (by decide)), (m.upC 60 1 [56, 44] (by decide))⟩, ⟨(m.upC 60 1 [56, 28] (by decide)), ⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩, ⟨(m.upC 61 0 [60, 57, 29] (by decide)), ⟨(m.upC 61 0 [60, 53, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 45] (by decide)), ⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), (m.sepC 62 (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 58] (by decide)), ⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩, ⟨(m.upC 62 0 [60, 54, 46] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 46] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩, ⟨(m.upC 62 1 [60, 46, 30] (by decide)), ⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.sepC 63 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 63 0 [62, 59, 31] (by decide)), (m.upC 63 0 [61, 59, 31] (by decide))⟩, ⟨(m.upC 63 1 [62, 55, 31] (by decide)), ⟨(m.upC 63 1 [62, 47, 31] (by decide)), (m.upC 63 1 [61, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 47, 31] (by decide)), (m.upC 63 1 [55, 47, 31] (by decide))⟩, ⟨(m.bitC 0 0 0 (by decide)), ⟨(m.conC 0 (by decide)), (m.bitC 0 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.conC 1 (by decide)), (m.bitC 0 0 2 (by decide))⟩, ⟨(m.conC 2 (by decide)), ⟨(m.bitC 0 0 3 (by decide)), (m.conC 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 4 (by decide)), ⟨(m.conC 4 (by decide)), (m.bitC 1 0 0 (by decide))⟩⟩, ⟨(m.bitC 1 0 1 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 5 0 1 (by decide)), (m.bitC 6 0 0 (by decide))⟩, ⟨(m.bitC 6 0 1 (by decide)), ⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 0 0 (by decide)), (m.bitC 10 0 1 (by decide))⟩, ⟨(m.bitC 11 0 0 (by decide)), ⟨(m.bitC 11 0 1 (by decide)), (m.bitC 11 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 3 (by decide)), ⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩⟩, ⟨(m.bitC 13 0 1 (by decide)), ⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 2 (by decide)), ⟨(m.bitC 20 0 3 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 0 1 (by decide)), ⟨(m.bitC 21 0 3 (by decide)), (m.bitC 21 0 4 (by decide))⟩⟩, ⟨(m.bitC 22 0 0 (by decide)), ⟨(m.bitC 22 0 1 (by decide)), (m.bitC 23 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 24 0 0 (by decide)), (m.bitC 24 0 2 (by decide))⟩, ⟨(m.bitC 24 0 3 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 0 (by decide)), ⟨(m.bitC 31 0 0 (by decide)), (m.bitC 31 0 2 (by decide))⟩⟩, ⟨(m.bitC 33 0 0 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 35 0 3 (by decide)), ⟨(m.bitC 35 0 4 (by decide)), (m.bitC 36 0 0 (by decide))⟩⟩, ⟨(m.bitC 36 0 2 (by decide)), ⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 37 0 4 (by decide)), (m.bitC 38 0 0 (by decide))⟩, ⟨(m.bitC 38 0 1 (by decide)), ⟨(m.bitC 39 0 0 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩, ⟨(m.bitC 45 0 3 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 0 (by decide)), ⟨(m.bitC 48 0 1 (by decide)), (m.bitC 48 0 2 (by decide))⟩⟩, ⟨(m.bitC 48 0 3 (by decide)), ⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 49 0 1 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 58 0 0 (by decide)), ⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩, ⟨(m.bitC 59 0 4 (by decide)), ⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩, ⟨(m.bitC 61 0 1 (by decide)), ⟨(m.bitC 62 0 0 (by decide)), (m.bitC 62 0 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩, ⟨(m.bitC 0 1 1 (by decide)), ⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩, ⟨(m.conC 9 (by decide)), ⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩, ⟨(m.bitC 3 1 3 (by decide)), ⟨(m.bitC 5 1 0 (by decide)), (m.bitC 5 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), ⟨(m.bitC 7 1 2 (by decide)), (m.bitC 7 1 3 (by decide))⟩⟩, ⟨(m.bitC 7 1 4 (by decide)), ⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 14 1 0 (by decide)), ⟨(m.bitC 14 1 1 (by decide)), (m.bitC 14 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 1 3 (by decide)), ⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 18 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 19 1 0 (by decide)), (m.bitC 19 1 2 (by decide))⟩, ⟨(m.bitC 20 1 0 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 24 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 24 1 1 (by decide)), (m.bitC 24 1 2 (by decide))⟩, ⟨(m.bitC 24 1 3 (by decide)), ⟨(m.bitC 25 1 0 (by decide)), (m.bitC 25 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 26 1 2 (by decide))⟩⟩, ⟨(m.bitC 27 1 0 (by decide)), ⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 30 1 0 (by decide)), (m.bitC 30 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩, ⟨(m.bitC 33 1 0 (by decide)), ⟨(m.bitC 33 1 1 (by decide)), (m.bitC 34 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 34 1 1 (by decide)), (m.bitC 34 1 2 (by decide))⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 36 1 1 (by decide)), ⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 38 1 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 40 1 0 (by decide)), (m.bitC 40 1 2 (by decide))⟩, ⟨(m.bitC 40 1 3 (by decide)), ⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 1 0 (by decide)), (m.bitC 42 1 1 (by decide))⟩, ⟨(m.bitC 42 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩, ⟨(m.bitC 47 1 3 (by decide)), ⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩, ⟨(m.bitC 51 1 0 (by decide)), ⟨(m.bitC 51 1 2 (by decide)), (m.bitC 53 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩, ⟨(m.bitC 54 1 1 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 2 (by decide)), ⟨(m.bitC 55 1 3 (by decide)), (m.bitC 55 1 4 (by decide))⟩⟩, ⟨(m.bitC 57 1 0 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 2 (by decide)), (m.bitC 60 1 0 (by decide))⟩, ⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 1 8 0 (by decide)), ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 16 0 (by decide)), (m.pairC 4 0 16 1 (by decide))⟩, ⟨(m.pairC 4 1 16 0 (by decide)), ⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 19 0 (by decide)), (m.pairC 4 0 21 0 (by decide))⟩, ⟨(m.pairC 4 1 21 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 26 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 4 1 28 1 (by decide)), ⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩, ⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 41 0 (by decide)), (m.pairC 4 1 41 0 (by decide))⟩, ⟨(m.pairC 4 0 44 1 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 7 0 44 1 (by decide)), ⟨(m.pairC 7 0 47 0 (by decide)), (m.pairC 7 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩, ⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 11 0 (by decide)), (m.pairC 8 0 16 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 1 21 0 (by decide)), ⟨(m.pairC 8 0 22 0 (by decide)), (m.pairC 8 1 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩⟩, ⟨(m.pairC 8 0 28 1 (by decide)), ⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 0 32 0 (by decide)), (m.pairC 8 0 32 1 (by decide))⟩, ⟨(m.pairC 8 1 32 0 (by decide)), ⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 35 0 (by decide)), (m.pairC 8 0 38 0 (by decide))⟩, ⟨(m.pairC 8 1 38 0 (by decide)), ⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 44 0 (by decide)), (m.pairC 8 0 44 1 (by decide))⟩, ⟨(m.pairC 8 1 44 0 (by decide)), ⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 8 1 52 0 (by decide)), ⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩, ⟨(m.pairC 8 0 56 1 (by decide)), ⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩, ⟨(m.pairC 11 0 19 0 (by decide)), ⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), ⟨(m.pairC 11 0 38 0 (by decide)), (m.pairC 11 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 44 0 (by decide)), ⟨(m.pairC 11 0 44 1 (by decide)), (m.pairC 11 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩, ⟨(m.pairC 11 0 55 0 (by decide)), ⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩, ⟨(m.pairC 16 0 21 0 (by decide)), ⟨(m.pairC 16 1 21 0 (by decide)), (m.pairC 16 0 22 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩, ⟨(m.pairC 16 1 25 0 (by decide)), ⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩, ⟨(m.pairC 16 1 28 1 (by decide)), ⟨(m.pairC 16 0 32 1 (by decide)), (m.pairC 16 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩, ⟨(m.pairC 16 0 38 0 (by decide)), ⟨(m.pairC 16 1 38 0 (by decide)), (m.pairC 16 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 1 44 0 (by decide)), ⟨(m.pairC 16 1 44 1 (by decide)), (m.pairC 16 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩, ⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 16 0 56 1 (by decide)), ⟨(m.pairC 16 1 56 0 (by decide)), (m.pairC 16 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩, ⟨(m.pairC 19 0 25 0 (by decide)), ⟨(m.pairC 19 0 26 0 (by decide)), (m.pairC 19 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩, ⟨(m.pairC 19 0 32 1 (by decide)), ⟨(m.pairC 19 0 35 0 (by decide)), (m.pairC 19 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 52 1 (by decide)), ⟨(m.pairC 19 0 55 0 (by decide)), (m.pairC 19 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 19 0 56 1 (by decide)), ⟨(m.pairC 21 0 22 0 (by decide)), (m.pairC 21 0 25 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 28 1 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 52 1 (by decide)), ⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩, ⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 41 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 44 0 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩, ⟨(m.pairC 22 0 56 1 (by decide)), ⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 47 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 41 0 (by decide)), (m.pairC 26 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 47 0 (by decide)), ⟨(m.pairC 26 0 52 1 (by decide)), (m.pairC 26 0 55 0 (by decide))⟩⟩, ⟨(m.pairC 26 0 56 0 (by decide)), ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩, ⟨(m.pairC 28 1 32 1 (by decide)), ⟨(m.pairC 28 0 35 0 (by decide)), (m.pairC 28 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 38 0 (by decide)), ⟨(m.pairC 28 1 38 0 (by decide)), (m.pairC 28 0 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 1 41 0 (by decide)), ⟨(m.pairC 28 0 44 1 (by decide)), (m.pairC 28 1 44 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩, ⟨(m.pairC 28 0 52 0 (by decide)), ⟨(m.pairC 28 0 52 1 (by decide)), (m.pairC 28 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), ⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩, ⟨(m.pairC 32 0 55 0 (by decide)), ⟨(m.pairC 32 1 55 0 (by decide)), (m.pairC 32 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩, ⟨(m.pairC 32 1 56 1 (by decide)), ⟨(m.pairC 35 0 38 0 (by decide)), (m.pairC 35 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 0 (by decide)), ⟨(m.pairC 35 0 44 1 (by decide)), (m.pairC 35 0 47 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 0 (by decide)), ⟨(m.pairC 35 0 52 1 (by decide)), (m.pairC 35 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩, ⟨(m.pairC 38 0 41 0 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 52 1 (by decide)), ⟨(m.pairC 38 0 55 0 (by decide)), (m.pairC 38 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩, ⟨(m.pairC 41 0 44 1 (by decide)), ⟨(m.pairC 41 0 47 0 (by decide)), (m.pairC 41 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 52 1 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 0 (by decide)), (m.pairC 44 0 52 1 (by decide))⟩, ⟨(m.pairC 44 1 52 0 (by decide)), ⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 54, 65, 77, 84, 96, 121, 132, 137, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| pos 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 137/2=68 by decide, show 137%2=1 by decide] at ek; simp [b68] at ek
  · rw [show 142/2=71 by decide, show 142%2=0 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b1 : assign p 1 = true := by
    rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : assign p 8 = false := by
    rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b27 : assign p 27 = false := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : assign p 42 = false := by
    rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : assign p 48 = false := by
    rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (47, true, false) (by decide)).mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : assign p 68 = true := by
    rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b71 : assign p 71 = false := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (6, false, false) (by decide)).mp ⟨i, (coord (q i) 6 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b8 b27 b32 b38 b42 b48 b60 b66 b68 b71 b77 b96 b107
