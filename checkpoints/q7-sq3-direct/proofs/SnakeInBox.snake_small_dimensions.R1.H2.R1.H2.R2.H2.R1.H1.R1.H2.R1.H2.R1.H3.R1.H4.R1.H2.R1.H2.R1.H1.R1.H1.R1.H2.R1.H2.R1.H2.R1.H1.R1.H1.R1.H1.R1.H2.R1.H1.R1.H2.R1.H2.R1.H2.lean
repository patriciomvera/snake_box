import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 13745036271621) (.fork (leaf 22541129293829) (leaf 40133315338245))))) (.fork (.fork (.fork (leaf 22541666164741) (leaf 40133852209157)) (.fork (leaf 40134925950981) (.fork (leaf 22541666230281) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364))) (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869320014209030) (leaf 79791760605869320014209028)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085))))) (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 24740957888517) (leaf 42333143932933))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112711552835717) (leaf 1171471))))) (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))))))) (.fork (.fork (.fork (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607))))) (.fork (.fork (.fork (leaf 120295719893927177397289094) (leaf 1187857)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 29138736029701) (leaf 83418980732527781374738436)) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))) (.fork (.fork (leaf 99516071190661) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))) (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 6107160603)) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171)))) (.fork (.fork (leaf 6107127819) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 10537361547) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 34636696870927) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))))) (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528357404677) (leaf 55528894275589)))) (.fork (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 125905692565637)))) (.fork (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 56628003282983)) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383)))) (.fork (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 100617059360903) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 57727112241189) (.fork (leaf 57727112224777) (leaf 89462576903014139050622984))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421)))) (.fork (.fork (leaf 101716168335525) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)))))) (.fork (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)))) (.fork (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 59926403964965))) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 34637770743823) (leaf 61027123585067)))) (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 91277957943849737030778894) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590))) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))))) (.fork (.fork (.fork (leaf 106114751766673) (leaf 106114751733905)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773))) (.fork (leaf 64325524299827) (.fork (leaf 33538661720085) (leaf 64325524299797))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 65424767508503)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65424633258023)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185))))) (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 35738221912093) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))))) (.fork (.fork (.fork (.fork (leaf 139101174472861) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575585)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125907571875973)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286625992707948676) (leaf 1630279)))) (.fork (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56629748359175))) (.fork (leaf 56630151012359) (.fork (leaf 98531217821732469624815622) (leaf 98531217821735768159698950))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927)))) (.fork (.fork (leaf 127007083520135) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 1646665))))) (.fork (.fork (.fork (leaf 57730333745223) (leaf 48933166964745)) (.fork (leaf 57730333745221) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 119311039013063)))))) (.fork (.fork (.fork (.fork (leaf 128107132035271) (leaf 119311039013061)) (.fork (leaf 128107668971721) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))) (.fork (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))))) (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59929625469003)))) (.fork (.fork (leaf 51132458688525) (.fork (leaf 59929625468997) (leaf 51132458639373))) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793849541) (leaf 130305886871749)))) (.fork (.fork (leaf 112713566560397) (leaf 121510062301381)) (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 1695823) (.fork (leaf 43435743043599) (leaf 61028197556239)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 131405666967751)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))))) (.fork (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (.fork (leaf 114912858284177) (leaf 114912724066449)))) (.fork (.fork (leaf 140244250521373594172883144) (.fork (leaf 140848787191137255437123730) (leaf 135804250415303))) (.fork (leaf 135804116164807) (.fork (leaf 135804653068487) (leaf 135804116066455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)))) (.fork (.fork (leaf 142057860602720521998090390) (leaf 1777753)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369))))) (.fork (.fork (.fork (leaf 103972048106303450790821912) (leaf 136903762043081)) (.fork (leaf 119311441666201) (.fork (leaf 136903762043033) (leaf 136903761928345)))) (.fork (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626072629275))) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))))) (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555702301) (.fork (leaf 105181121517887267174711324) (leaf 139103053652125)))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 140202699514015) (leaf 144476007398866557538517150))))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332555800657)) (.fork (leaf 53332555800609) (.fork (leaf 53332287299617) (leaf 106390194929471084095537232)))) (.fork (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 6778806307)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563))) (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237)))))) (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))))) (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497)))))) (.fork (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521))))) (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 62129722466349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))) (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 149311710749391465442033838))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913489)))))) (.fork (.fork (.fork (.fork (leaf 62129856913457) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 2007157) (leaf 66528306044981)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582258228) (leaf 112434676543674628493180980)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205941))) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279095)) (.fork (leaf 69826975162423) (.fork (leaf 113039213253971786519593046) (leaf 113038991888536552793096246)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513))) (.fork (leaf 66528440164409) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003))) (.fork (leaf 16980598971) (.fork (leaf 17114816731) (leaf 17114816699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243729007) (.fork (leaf 69827243728959) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 141304358985975)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 154147487882384119948886206) (leaf 141304358969537))) (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947)))))) (.fork (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))))) (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (.fork (leaf 4243741) (leaf 4210975))) (.fork (leaf 4260127) (.fork (leaf 4292895) (leaf 4227365)))))) (.fork (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276537) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4276549) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4276551) (leaf 4227401))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4309327)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585)))) (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4276597))) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))))) (.fork (.fork (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))))) (.fork (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411)))) (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4456847) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643)))) (.fork (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4555191) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4424133)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4424145) (leaf 4489681)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4522451) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4538839) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235))) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))) (.fork (leaf 4407807) (.fork (leaf 4489729) (leaf 1204235)))))) (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))) (.fork (.fork (leaf 12214255627) (.fork (leaf 12214951990) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750))))) (.fork (.fork (.fork (leaf 14227767307) (leaf 14228217940)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))) (.fork (.fork (leaf 1794187) (.fork (leaf 1925131) (leaf 1925259))) (.fork (leaf 942091) (.fork (leaf 16643981323) (leaf 16644137080)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 11543928876) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1204291) (leaf 1597587)) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867)))) (.fork (.fork (leaf 13691412556) (leaf 13825064979)) (.fork (leaf 13825630286) (.fork (leaf 14227767315) (leaf 14228283476))))) (.fork (.fork (.fork (leaf 745491) (leaf 1794067)) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 1925139)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096))))) (.fork (.fork (.fork (leaf 113259898847256) (leaf 116558433779736)) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883)))) (.fork (.fork (leaf 13691543628) (.fork (leaf 13825064995) (leaf 13825761358))) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))))) (.fork (.fork (.fork (.fork (leaf 1794083) (leaf 1335387)) (.fork (leaf 1794211) (.fork (leaf 1925155) (leaf 1925283)))) (.fork (.fork (leaf 942115) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 98967321215016))))) (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))) (.fork (leaf 116559507521576) (.fork (leaf 11275034664) (leaf 14698217512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 11275231272)) (.fork (leaf 136350717116456) (.fork (leaf 95669054717996) (leaf 98967589650476)))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (leaf 112161729380396)) (.fork (leaf 113261241024556) (.fork (leaf 116559775957036) (leaf 11543470124)))) (.fork (.fork (leaf 14698250284) (.fork (leaf 15771992108) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 112161863598126)))) (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 15772008494))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316))) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 15772057652)) (.fork (leaf 12080537652) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 109963377180726) (leaf 112162400469046))))) (.fork (.fork (.fork (leaf 113261912113206) (leaf 116560447045686)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 15772074038)))) (.fork (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))))) (.fork (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1532019)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))) (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 136352864600136))) (.fork (leaf 113263388508236) (.fork (leaf 116561923440716) (leaf 13690953804)))))) (.fork (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 136353133035596) (.fork (leaf 116562057658446) (leaf 13825171534)))) (.fork (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))) (.fork (leaf 136353267253326) (.fork (leaf 14227824724) (leaf 14698578004))))) (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 136353669906516) (.fork (leaf 1925211) (leaf 1925339)))) (.fork (.fork (leaf 942171) (.fork (leaf 1794163) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 16644923512) (leaf 16643981427))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7d4078f01d240fc007f9271b939cd144e05622717b36f40ed44df11fad4e6b42db02db80b700ecf07f783f799c043f9a96d64dbd03c7139750e94076803b501f841fac90c943bd333541aeecb221e7d074824f9219309c784e56475f03e6a71ed39310eb8077447cf333540f32adbe429d019c00d4a710e1d9c07f825f003bb91dec4ddf665db23809b8c0a6702b4015000a7c0ee664610ee7a5f00eeb82380397c1d76076a25f00751824403b3c93e4864c0543011a412f40fef9c5d05629a354cbb271501e790ff12c5e177c87f802728289c9c02896e04b782aec157e0561110b938610bca074007cd01f84962c8b6f963f040045df23fb89c1a84be04bf039980ea40785027427e1497241d209c0685b502db02db816de0f9e03f421fa59ac135761f4f2c560b7537d69bf0874a078f81f841faccd9e45b7815700abcf23e0f1c0fbf07d3ccaca6ee2299c0ac20fee9be14cd51e7d0fa707df81d200ff2078e03fc137749bc68488029d136f49452ccbb9643448666ef135309b49368a9b7b288a997732b20c99121a9b1e44864326136ec9b8a8b0f05df337410bc84cd5265da15a26e6c1e389b964cd50f3d07f826e3c867827283fb80ff04d1d42e2c91282b4ccbb83fc936f41fac0eee474383e780f1407629b790b6f96d9403597c10488054301fe40e904d9e26a80249d9b5084e503c7136a50eb80f9a0497012601f3ca21705b7aa6887dfccac83c703e9c9b448fbf2514a2dbdffb531d80f388f3603aa4cb28493a32bd17340768078f81f8499760fd645b782ee944681f541e68a3cf90b8b31da096c096e04b7812e0157e0fee07d382ef9195e87f826aea17149ac28bc702f2018d818dc0c6f03a703b680ef890c64344a34590ce00ce7069f0367c19cc065007ffa71e4172e0fda45b78aadc0f42851913920721855603f8102782aac8098805210f85448645cb12dad16de81520ff2448643261354c96d68ede039882dbc9444cd4f9a83074826a0b352d150d32ee124e87500775adbfa5f34cbb83fc0885c97cc074826a223bed962e3b7a963e8b6f07dbca298200334e508140750658fa2a1816de4cbb0ec50927449d21a250ce0067a034a01a681f7e4d2625f3134ac963e8b6f265dca2983fc082e81df68efe428cafa9820022ef909ca4d20425f025f827452c7d16de07ea43fc121890ad1219e08028bbf428881448144c0a27267d225ec098204c204c301cd41d4e0f0e03c901df90f028eff5cc8134081e2c8b6f25b1a1505e13c2c3c13b6856902a092c98977c85b605b73c058200a125199c488270238025181cbe0ea6075d81d800eaacceb6243215080b9331da1d8c8b6f202692d8d93d0876e4244015040b8b2f921f4e078e07df81d2499a48741074b01cd90e728e6f666a9017d0a8533520ff12dd60ff048e580bf44864326133390a841e7a0fc007f8266221da41e7ecbfd647012fc50b8a0b6f93d107f8265d932e10ea8876243ab2b568778e0b6f96a507f8058792382434c1e790ff04bfd64792171416df2fce16de404d25f9a17140e924bfc0f3d0a272650a1714994c8f9f45b7c91ca01a92d500e880e8703b149f183a401f801d9c4c9c5a3b87ea83ea03fbc992887ea45b78aae596a88b16691f07f8263e21fa916de2ab965aa22c583eacca0425b1a337d19cc897a03380339c0e9206c8036a8b98098fa0f6743d4a14559f149b559f7c1fa916de2ab965aa22c58679e7d5a08028494427292ff508e008e704750251c09480e5f075303aec0ed4040e040f912190c984c6225f0014665f242efd0ff005b502db02db816de076643b223b194e1a05192614131250e14870c470d236dc1b7e06e1071b01ca80e5006fa08e189d1d3c342efd0cb087f802caa42000b0205ea471b238dd0e388db706dd01b780de80dee039301bd81bfe0df7072b8277d09e089e608e1826b9195c8656463d0198519ae0c8e033504bc027242efd0cb087f8022b10bcc5fc24c0d02caa42000b02182802f530da11c6c871c42b602b3c1b6e06de06fd0391c0e4c0df706572279c0c7c8cc613fd0bbf43fc01c290e188e1a46db836fc0dc20e36039501ca00df411c304efb280833e8195a0fa807f822432193091c04bf145b792db10a320fef97e549e87fe907f891bb07f807eb9233c1d0e0fd607cf03edc0a32404c42890289a47941508150c1dc2092887f8025212ca83aac1220979c84e5051381f50124ecb6c07df8b74960a48ce7060b834581aee06d51697024e908d320b697940fbf03cf2150a5e4c1f525b6414640fa84bbe478f03b3c0e9207f825e001f82594c1448144d2ef61e3d2e6a9772840142088104a5d352edc1fdf2eb60928865843fc02a380a920f0f03e703e7d0f4cc9cd0f61040145dfa1f80974c84c1026102619e0fc3b3c0ff04b9f03a203f5c841a854291e54b9d1491448683fc019300e9323820e904b8542728289c0fc04b8a25c8a1d410a74f0760ff049ef63b3819300e640751077b491383fc01d081d7c076003f1491b83fc12df515b60742075f01d800fc4490b1e6d07f825b9b27a108e00730075f81d510ec4c486432648e083f001d249322c48647f781fe01d9f241a161f2d8e09700562039881dd81dbc077403bd03b7e58fd2d4496564b5425ac12d480ee08f36077d81d500e6c079983db097b073383c380f132cca1f7e078e923904e5969b0f1f03f0888d0964e1dea0a324b2b07d3810010ff04b3442040102408800e5f03a083a5880bebcd1648421508182e0512051301ce51cde9de316ad01fe04133238a0f1c0fbf1e68b242118340c1e02b0127a141661d42171c1de65d206a228a4c0fd796410b8e79a3054202a081e59171e3b7e19ceb74a0f44bf9b809904b604b7025bc097004b9055d815841f7f2c560a33237290c83ede092886586552a139495ea4ad64547815241d7412e44344a34590d18c6dc03380339c0cec07a64364035f81b5c05180953050206f26179a573003e990fa2862403d8211994c8412510cb085ce02e801da425c88689468b21a318db806700673819d80f5886c806bf036b80a3012a60a040de4c0c6aae6003fa21fc118760f6e42dd011580b529f5b44210401424a23b3825c88689468b21a318db806700673819d80d2806c80673035f81b5c12a60a040de4c2f34863557300189018762e0c4fab01fe0955684440222811180e88873a4747a1ce10a2a12354372a1b991b6e0dba06ff037eca2dd121976f24aa60777281524244814d72ad2a6508e00730075d01da41dae075443a8215047f36403260268762824a24b910d12868a468b21a310ce006720673819d80d9006d806bf036b894cc8e7f03af03ebc127e079a4775215040a324a7407db30bd95b9210d420a9017140b8c0fa6497081f451f3e87a64887c368a536a305c39b60f9f45cb8f60093e63e9a6f261408097081f451f4c87a65553c368a52c21d301dac0ff7077b23cfd0a32054122432193091c00fd74e6d84b85e045286c9444ca4d224321d111d3e8e6e486a014645cc012e171c90401424a21930150c4a3f4473811d00ed807554763224790c30051905cba7588200a125194688444022283a6c1036093e03a2239b9172f2806944e859a1bc9af600182e4a2945cb928a90f40b0531fd5451c90d307ec2026079c83fc12891172effda5caac8e0940b073203a883bdc0ee08eee6288a150a24342c3c9210c04d0e6d817146f26063457300502025c2077950aa9282c1d3e076e07ff4a059dbc928201cdcb9560a323c031e16c04ca0262e5583090c019562c28bcbf54146412f4046c574801b950dcc8dce4815224991b6e0dba036f01ba01c9ea45e16ed12520fa927a61d8c07dc929937c5074f81db81ffc07fe07e7c91983a4c4868200a2efd0a22051205130289c93a284c10261026180e6a0ea7078781e480f02877e477fae64009dc89db460b8150891bc1e5a936a07e003a481f524e0c10050c9806180c4eab58438f888c606f7236dc1b6c041544cf91d5a243219309322c9b860f6926e81d8d25321d9e07f88a4d0751077b83bda485d25f579a28c1a20268305c0c6021550bda126100fc049a907db44868200a12510cb0c9924547015240ebc0faf025081e690f4c87b04c4ea1f453172182d103b25f68118c0dee4cec236dc133e7216931c07a003aa83cfe48cc10050928897a1e042239c08e804a403b602e584eb0247a08028412074d839b90e7487384ca72f568200b25dd082407444737225e9c725252892e4c94843af01f3a4b85121991bc3eda0802849445dfa19610c5c064c054312521151c054907d7819781f3e879a43d321ec1172e061804bd0bd3038f8989d56b08f788124c8dee46f7a23181b6e0dba0cee236d80e440bce020aa311c97dc1fb01faf246e182e494707f7c92b8200a12510cb08a8e02a481d780f9c0faf07cfa1e690f4c87b042a0825e87bc41c7c46f7236dc82860db607db26275172e08c6049321055107c042033b14486454301f8008028494648ea239c08e8076c03aaa3b1912f40b971748091e83fc491b83093cd1a48583efc922cbcd14309079e9c238df14890a87ea6434a299c0ad0056902a002a180a7d233a09ca490224834485858790135ffa419300a8448e007dfc04c828881448144c05602242a19300a8448e02473923c979168c1a060b818c05b3617b491e107a864728f66a477225e9e0441dc50ee48eef5553860b45ab448df305d0f4e43d8a778c5ab42aa71df21237e46bc2c3e2934f07024a50be617d501205f3a8b960f1810111390ca8f60c5c05d8046f211b1305c08a602de26759dead14983c5522d00ef407704773271e41dce877403a803bac0e620a27245d011a46e488c170953235ed90e2067023e5877182da816d816dc07784777a846e433c249d195ec8a9245122e680e94076803f081ff01e7c8a278a710e7b03ae03e680fb00799451391968e21c1fe40e90489245138145015740abe1bc923cd80ea80f2f43cc2172490f82e9921440f3a8200321f5102c075443acae7211d6c85c90342a34390ce00ce706bd8369c1a9c3726095301d595d320ec745b7380da43b879e82da816d816dc0f3b64338f3a87df91d9d0b6a05b605b701726435c35ed1afc8670067381a940daadc9a1fccc8671fbd0fee2432079e9f9e0aac04e48a3b2144e07f9235a91dc80f1c4846425c1216d8e741dd2700c4858639c8731a42823af81e9c8eeb639c04b9152821bf60fbd484c642184b915c0ede4e9090ae5543ab2bd30763c1dc55d323bbe8f6047c307674842a39c875083a403efc124ec82842440b6f95ba4b05243380339c182e0c1b0352835bc0d740d1606c781b545a5c093a64158cf345b762eea903a481f0fe6b008a3e9a814c903a481f239c81dc50ef08eef6404c81ba23a311f4953462cc6038dd7a177e865842dc816008ca6870a4386236dc1b7e07140717038d80e54072805bd0470c4f0cb83051b70658460b81858184e10985507311d01c6c8e37438e238e927308eef46db836e80dbc0dbf066fa33996038070a072d01c481c5e0e57038b019c019ce077845bd07e79238606c8036a816e40b0005781faca18d10c6aae601c1801890187607724330a1454119e0a9f099422d180b480664463d1e5aa3e281dc56e4e8518060b84a991af68670035d0814c522a0eef54b38b12c3bc42e5c8e70dc9e1cf6075c07cd01e95388686a546a7a19c019d40d7b16df03658254c077442e50a5045e9807d2488887d0829d014d414de46c3236791b1c8f4e877463b987baa3cda305c21308e36438e238ed1b6e06de0370837581bbe06e08d81479323cb9184440a71e568f2844745f9f37fb500612a682e28d1081dcc877163beb1e2d254c939f8f0b2a0e623a04e611ddeb01c169807788953235ed0d808670033b033ec19d61fd4441137fb495321460522a2c4b06bda3bbd1fcc8670035d1ac785cbc6fe83c711b688e7a8488025c11d991cf6075c07cd0710d2574b6fa68f8c14a1d9c07480493a3efc266446dc238e8b6f95ba4b05243380339c182e0c1b060f84a990d020685034a0351c0d4a0d6f0364033e81a3c06d5036c81af90d80ad2e0339019d812748d2606cf033ac8e4413a1239f0cf3456348a045dd43e9c8e6e8eeb45cb87d81a214305da2151b708dc6471d239821d41413646fe8e054727102991cad0e62c6fe1ced12e4236484f908e06a3a2152c04c523908814c8e361de627304d42080089274220822184f7c1a698dc234da8dea4705460b84a991af68d7e46bfa19c019ce0cea035281b540d3c3726051b0d0153c8c8476031c071d8124c856c423513e4146ba4e61f09c1001124e84710473381390bfa9e3021308e36438e236dc0dbc0dd606efa20b82002249d096c0abf0972211c411cc340503aca84b94f181098471b21c711b6e06de06eb0377e35c434f91a7e86700339035ec1b4e06c926570d16570312e182b0814e80a6a0a6f236191b1c8d9e46cb47c3a1dd15f381eea41420731439e29e5873b411a46e4e8c172308877983a821d651d6ca09b4f2d0eeb47bbabe703e2c11a4264e4691235c0dc9d1dd68f7745cbc46783a821d654137119e0800892742da816d816dc05b8232e2102008120441022102218126e0745474731a0d182e1098471b21c711c76a72446db81b780dc20ad6028c028b81bac0ddf0370039bd0e72c68e429d029bc4142073162338e76a33da12e0157e20a10398b119c4e7c0e76439e2131409b0491a8a6a46490398a39bd0970053a233d9191039cc32bd8ce686be46bf219c819ce069c036ac51b8657a4a988ccc8ab702aa119a1187c065c4f9021b5123ff11ae09f491348aa70bbe621e8179988d2869a469b219c00ce40da70364c55ca2d103e9e32a41a951a9c86700673835ec254d110a8c8f19420b2c85954577bf6fa326913715f541eaa8c9407a9428c2c4b87ab214604e48cf068c860fe643daa28b9625d16f48bf44613425c014e81f7e46210493a3f791d9c34a607bf318c50a983755049d2950812b516fa177c8ac6491921a950d4c8d4e46a7a13640ce006720673833a81af60d36034b0365a23fc2adc0aa80caf432e2369d0daa8670067381a500d3406c806bf0ddc08c19154e8c200eef45cbc60da2f581de140a6097a68730caf42ae02a9c0aa8065c4f902369d0da884d90338019c80d28067c034e013a109d489eb19e0446b860d8307c8baa45f343b2a3b1d8a6a1d421fbcc5ec49722345919ce0d7e07df92a6a2f5314d43bcc2ef90fbc077842f322e5c42fe097a06bda35fd65a007be4338033a8124c8a6f054b0131468fe0d3e034f011d8bde412e00a740fde476703efc124e8bbe42f3235ed1afc8670067381a941a2c06d522a2a2a580a98093a44ad03df968b685c51479b459820022ef9097c097e04bf820381e2e8f1a62c1114d41dbc853a138eaafa10c620c5f22d3219c019ee0d3705072283d154e22fe0cf4069a027c2153155ac1001177c8c17084c238d90e388e3b46db81b780dc206e506eb0377c0dc0457c425f025f812fe0785078ba3c694e489327051701e018b0404e8538e814d41dbc8f0745cba73e8657a1a510ce00d3706d39050832e4249d195ec539229e915750a88054502a301d70125c07d043e921dd14e48c495025c014e8145c07a54e21a48c91ebe86a546a7213640ce00ce708e82337c0d2c04c635910ece8ab30bbe4657b10f5ba4515540ef08eef5029c53a825c014ea2a94dd7463344c9c892a454c42e283f998a743f7a88848ce706a701b541eacc54262a21150c56341531a2fc80e0657d14fc0fdcb2e71ecf33e7451707b587dd21f790b92058068e50b974ee3448342ee24a7895341005172e097a2239311c551e632d01bcfa11540e148492447b023691b6e042c390b04e502a1018601fde451c428c863340b9215691ed3bdd0828cc51a8bee065ca27da16d48a1c07f907f701d201f4e0fbf03c73f2d839881de80ee9126a144c05c907ab2aa9c7b6615691f8681651160c0b070bcba466433a484f045bf016f816fe0dee46db955787d391298899044cf03fc913700b9244eb478d23c5d89dc44e2226944988289028987117136a0b9244df22691126189c2c4e207dd01d141d8ef9a2187e891a0fbc0e8e7e5b051205130e22e26c416d816dc1fba0f00c4d51dfd0f5643daaaa9e26a4826438f89136892b2ac91553855a624ac12d809700562224e1132526e21df226e3126a124e8caf45cd02e6c1e3e07fc07f3a3f7d0b6c05c9225da12e026e21dea177486ba46bb21af10ce0067206750359c1acc0d96225283d5d7b66059642caa2b9c15ee0b3e42d6218780c4caa8a893b1282144c0c3f084128db87d66aa8a0b9205801ed3859585cbbe69905084dbc398c3bac1dbcfe6e1e9c0e6f077f3f9b8993b3a88200a2efd215410bf020aa36d91b6e0dee03850cb2520c489df42caa1829bb943fbc85f80fee890104b8222124a642ee43e9e23f4ddc02f3511bc3fd435ed1afc86c043380339c0cec0cfb068b033acfea4a835600c4e62634c059548403f6f83fc83efc0f1c074888cd0c4e026c8a0f84c7030f827cc29fd07643b38862a444145c7829dc708e37c5604802db888a437c42229a1e7988848ce7036501b54450cc4492743345f0f3d0685468721a210ce00ce7033b035ec1b4e06ca88870cdf4675a19c00cec0d9f03603f9586d33f9586732a69a1b010be48872bf30887504d9062704a51b96501343f5510dc708edf160b6a05b605b7816e0880c0f3703d001d540f388770479d23ced12f4442742bc016021df410058742c41c4533829b80a7207984797acb49120e08f738e14417220ca14461eb50344820f105a0ad10f5a08029cf54493a36d955608db7028c037581e5cb0ca491c88454094c07984797ad3f849d4289c0c220a7603fc10de80fc00fde45dfb0f5d15ac097a025e025d8264e8eee43bc29b240ddc8dde53920aac01b6e0dba0c6421b941c3c071221f087e7515de057802f52a4c9180e08c705b32169046dc1005177e858102c104829082a928905f304c010b60236e87801faa08028bbf432c240d9556033ef4372a105514f60db702c30231c09080714071701c945af48b7a148ea17050c120cd6192f077961db8fe685932c7c90e18856806df8c7a91bb4c1fe0b00040161d7a15e087428484020ab0cd5558410053f3cae23438521c310ad00db706df878c065cc8db606ed10e415230249a08028bbf61c3810550b0408c721c5a36dc1b8e0e3621c8215a068e6bf3c202802c990be817aa09248dda46df81c30870616560dca0dd6081b215a0249436d955608db702b412478200a2efd164c85f402bc017a9082a8606046392868200a1251104e08e7023a023ac0ea28ec643b221d9912f4091f46eb237691b6e0dbf071701c321b3c1461a6642efd0b001f9e45c3288290be80604241505c502e303b3c0fc0435445b701e79144e061115072c0182730e046708e431642da816d80b7007f803f523f7908028bbf43bca1e791fcc897a0308829d80b0043351711ad1cd4e482ab0081b2c7c815de04154372a17a909080db7030228af85dfa15a0145c05180f1801ed51eacc32116b6a2c9915de05ea430210c880f9292394242837591b6ea2be68fedd120e14870c46db836fc1b6c06ee06ed09cf8422a07c95a3f8f7e9be237f5825b0158825c8c2f64344a34590d1885c505db019c019ce067616e481b201afc0dae0c659054825b02e600bcd2189076e00ecf172aa8ff827283b3e177cea15db3c2db882863a8540db056102b11041c9724267815360a4f4e1484f0a0ea214440a240a2602b102af80ac0429242da816d816dc0b6f215483d590fd48bbf432c30b10857a0f6743da30a287f2c84561392048dd6c78056a02b2015980dca86e644f3836dc1b74072a0397037ec13f489fe42680311861b617aa177e8658461b030dc0c3807f149930feaa1450c8147f2cb78402b210ad908cc3f9a11bc86e546db838d8177e8fde47f321600164e857805778be4918ae17aa08028bbf432c215c00ae40f4f43d923ef91f7687dc423301158813a88db4372a1b991b6e0dba03770387c264e05a84663bbee83fc81f808466c28943daa3d5951fe87f884d10569713b42420ff5428405dda35dd58184dd60800892745dda1ae91aec8d774338019c819ce0cdf03448346c1a340d0e2137a23f809120425049d2fda51136e11a08008927448d220bc11de040c5876093a82a0825e88470b88b212e243ed54c88592071da27680dc2102a72df20990e3e237b91bde8db706dd036d81b8e0dfe06e30c0d10b220b1f2126a267c868c1005082a84de0463010c122c2846c4c94844ad0902050c32450fbf211d23c7c219286ba4338035ec21a8ea160e900ece846911540887871f122406fde1f4f07ca80be40612032908190a820a7e053d1082483ec420d20f8308881ddc878a07bd2fd8c5b94e82608008bbe4657b01350c2004be04bf013001dbc8f076029819711b4e86d446d7219c00ce40676069f01a880d18b5ae841640511fb705c605c78eee87e723edd0b8d07e68408c0760ff541f9210023eb883d907de83fa0ffe20f641f0a0fd23c98809a1fb283c907de1f6eaa9480ad41f343c281f69809a3e7a83e0878e16e53a8583ca83f6d1df4ad9b79a341e403ca83f381fb68f5b43dc2f34512f5075608008bbe60ee215b815bc0fb7554a0ab9858bc25e883b2878e809b078a07b321ea1750a8c1755c74086458781fe40ff48fee20dd10710838c0748020023e9c8370881620e13f9b873301d4a0dc41d041d7f06e214ce0541053f01d410eb284b805c78fd8dce443a681dae0fa720a7a12d812dc096f025c012e415760abf02b084b910d12868a468b21a310ce006720673819d80cf4069a035d01b200cf8069c035601ad00db00d7e06d71065116dc0bb607df81fe08307041e82f8418f47df81fe08306b72683108adb03f201f791dd68fba45bb413883fc1060c820e87e020a2a8ff83c403b7941740efe478ba15040a32e13608008bbe60af105a01f7e415244bf025fc0f100f26040703b7941740f1a477f222fc0a82051902830e5883c041001177ca2464dfb231780c180bb7459b88d2515bc16b2195e85c503f010555448c9bf6462f0326c0cd0197282a60fbf82a541511dbd10d45ffb0f261870befda0a081e381f7e414a182941499edf01f800ff0077942a0bf2d82a081fe1f96c803086a418a16b2416d40b6c0b6e07df81fe0826a413942a0877983f03f8b938e015040a32fdea171e0a7703c70249d812040d1208390499092a40916076303f568ba867003203d078493a24e98240c0fd4553103485634249d177c8caf607ea19711b4e86d4436aa19c00ce40ce703640367c1b1c0d7e1f9baacfd21a8064102f322f6c0bb88c66425507e7c31541a251a2c868c43380339c0cec06c806cf835f81b5cfe56124ec0ea486a235ed0d7c8d7e4338019c819ce068506838345881d8093a42002249d81781772124e849568b70927606702b1981b2849502ee2d17568b6bd184673819c00d708d7e03688369c0ce406c97f2b40d54338035bc7a301772124e8689049d212a82ee41a951a9cc08d1a9f04004493a32bd156e4094205c233380bb8aa2146cfa1b451b4c86700673819d81a0c345d4344089a1129e091a421284808493a32bd0cb88da7436a21b551b5c867003390339c0cec0685068f8367c1b3c3f374346019451274c0a0431c823bc7ef039c348e70bbe5c7e2178032241005177e857002b903eed1e9e84561970a4e405a7c249d092a05551e6605dc835d235dd0d7886700673833a81af60da7036883659fcac1fe480be4061203283e9c80f2079507e703f6d1f9e0ffe20263019e034d01d880ea86100fd505c60fd507ea45b781e3808008bbe6026a15b815bc040404078b5596846ab9a1fb68b6f80ab0b8e02a08efa878f81f841facc04d1ff704004205405a82002102008120e8760268e9e8200220580ec4c04d1db72ae65aad0fce1ffa0fdb85530190092142e3877d42efd0c0c060508610b6f7a134037425c816e080821faa3936a14946efa46a0e43478c0390c1569686940331ffa21fe91d9c40381c1a81de51eac8a2f5f3f0b1644614032601a22dbc3f541fa9171cffd20a32402c03fd21de512f42fa11ead04004493affad16dc0c3f112301fe97fec2e9020022ffd180108c170e6da16281d9c0d7b46bf21b010ce00ce7033b01ac81a2c06b0067582cbc167c85a042e9011381274840c44ad0211c79a81de627c8077944bd03b39c1743bb90ec4097a08aa024990924bffc1bc9be138200a305c13be84f0421701080ab5417144236bcd14e6da35ed1afc8670067381a680d740d167a073fbc42db0ff59182e12e109f20ca987fba87fa4e4321c710dbc0ddf0993bfd983b10e13825c82d9a7c5f3cd142e28ba043bccff017f9c0eef43f9225e8172c15691295bd049fe60ff0de68c736d1af68d7e43380339c0d3406ba068b0f40d0b8a077944bd3422877721fa112f4211b68453fac1fd7afec916de3cd142e281fe90ef29c8644bd1e3087eda1fa15b301fa67f3e8b6f1fd03cd1860b8fe7d16de1cdb46bda35f90ce00ce7034d01ae81a2c3d0342e2bce087eda3bb90fd0bb7d0fd30b0f1f96a16d40b6c0b6e7f1737847eab0bbe4657aacfd21a80652432e231fc0ccc05e645ed8c669fc2243ed0e3886de06ef81464264ede120a320fde5fbd0fe686f721be11b6e06de06db01bb81b9cf72e0802bf4d177f040046d3a1b5548e686700673813280d0a0ce62ccb0bbf42c0816080bd4bf5909490e3682002103119be8670067781a14e6bc1a150d108670033b035ec1b4e0da6086a0a88173b4194608028bbf42bc02bbc8cac1005177ebf505f9a0fd343d4c1ea930a0184b2fab2724155809ce87e8c89df42bc02bbc8fdc1005177ea724155809ce809e0bf3c0593a16040b0454f61c2ea6c9436f012f01b9ccdf61afc06d1086a2a208c280612c2ed8b89d7e5f05ca0ef308df423297da9e968f6447cd4859a1f5b217147e003f21147fa3b385b3285aa39210c3f030f0fc0951fe864c0cf222fd81eacbdca0ab4828bc7e1a059445838466454bc04f048e181be52a90d0de7e0c04f0580b2267c09a00e3659768af685dfa37b90df2bf01340b0ece7a450bef5c0b04881f792fbec0a322dcf1fcd05aa0767070c50d748d7743380339c1af60d6e34f7300617468f4847022beec42d51c9e85df232bd7db2bed807670fb3d0c3c12ec031a21b210ce00d7b06d3836bc407685e6432e218040aa819a27dae8ece7d6f15361c458726c0f6a8f564f18071f1226cf8d60c6a86c84364a365d0ce00672033b0346c1abe0da706b301a00165e37c602002249d4016840c42128109008d48897049d2cf344afcf45d0194f9ad1d9c3ea97d610bbe45eb817b059f42eed0d74867006bd84350700c3ddb0ef30488028c8f9b8177684004493a32bd0d748d7646bbabeb00ce0067206738337c19ee0689068d8357c1af60da706d781a081acc0d0e086a0fa000818865c56e801001124e893a42aa811f812be8424022e022e83e3a8538409504004493a2ef9195e865c5697024e97ba205e645eb817b0391a0b2f03fd216815598041a16c7848e9f3608c252a14f6d835d43b397f443b39f3448525f034f78c60a43e1442d50c0707c2a85c51f17814647c940eef43b8aa3fd2ad23e5246f721be51b6e0dbf039501ca02386d0de177e84f044efa71f0602c84d00c3e21824ce5cf91d3936aac91ead04944887878c01eac984b1f1aa36d90db88db706dd037581bdc06e40249271f0120c04840234192a8200a1251602c86f946df83768f12c1001124e92e11f09acbb1406486c84364a365d0ce00672033b034bc1af60d3603400f85d089204180235222dc116c04f2105a893a89ed25050c064ca81db3cf7f9f07412516ff6b2e2449d81299bf8ced9d0b8a0f5647ef23f99145e05b91ed9be039554a78c015aed1420b2c85954577816040b0457b65fd43dfb550e077983bcaf7b15ada870a4386236dc1b7e0db60377037683936273e107601f2567c63dfa5ada87b54385238691b6e06e106db038d80df472a67baaf6f61bac8dda46db836fc1b6c0e36037c9ca99eec8aaa43fd42b5815ae1e301a2807fa950e014641fbc897a68210555417b051905bb8a3cc210019f20993b3e785dfa19610e14870c5ed3a36dc1b7e0ad7071b01ca80e5020fd195d0b8f7b733dae42e281de54a848a7703070183154e419c04a848d7b21a9070a470d236dc0dc20db660313da8486a235ed0ce006ba118487799ec987fa85dfa1c290e188e1a46db836fc0dc206e9038a038b81c6c072a039401be816f411c30657213c113bea17d42751569181e0fde8493a12d812dc096f025c012e415760abf02b08f5157ad4093a468b2339c1afc10d41ebe07798657a738d18bc2d832dd73d6f508d814645b9e115413ab01fd939c68c5e061f862281eb69c7c0f71211b1eb581fc90a32aaa60a32d042080089274238823980ea085191eb083b1d0b94d0427aa690d446bda19c01a7c05ca16e7845500eca9da14278230fc09883a0b0ead0401476da826c5d201de508ea012490eca9da144efa1878085c19e445fb11e887670249d1274b7930bcd21a250d1892e10338019d80a3206c806d705020531c388b1e97af4c4411e2f9d41a51f5242e2ae178777ae1343b8c305c0c303d0a1e86af491097007501bc989c78777cf4894d941d4260a41de60d128d164346219c019ce06760364035f81b5cbff63cb6249e0800a9a60841230fc089830c94364210640ce00d7b27b50efa476d812e18294a871c26417180c20f34619ce0d7b0368ab3f8f1834348493a2eed096c096e04b7812e009720abf1e71af39879a484004493a110008820886072f8399c0e7c0e961549271ec0e6285191dd0a13e9172c0c3f1a1107458493a1d041d7e24ea124e873603aa093a9e6d21de50f3ca14907ef2f3547f341fd91df487a243f9225e80a32cfbe42921e30703d0ece12753c8b4533815800ac2074879910caf45d3219713c9435be1d9c04004493a2ef9195ebc941e4aa173017360e9703b501e440fac0fc607fb04325554486ba46bb235dd0d78867003390339c19d40cdf06b3835ec0d540d9a035701b441b2c2ac514bd818d11e7c8bfe062702c6d5f4e0b1743db21de90832051604bd0e95521043c2b087807fa87d3afe89e48a30f840d818d640d817be791b05350537b76b87f703e9ddb3c249d177c8caf5d998f0d10b980b9a05cd81d281d2e076803b501e440fac0fc607fb024bc0932065a07fda2edd0d748d77435e219c019ce0cea066f81a241ace0d7b036301ab81b2c3c4c428881448144c0a2703db240551e7c854216ad0778c78a085e01e2ca9ca45f421dea08008bbe458da16390bdc0aea03192103115f418aa177c85e654bd8ef907f3c2ef93ea80635431a23cf90a843c43058da9dec86e49ca40ef4897a028c8f0f45f424056177c9082061f03f7d0bcc8c4e031301ed976f83f9e1f4e3b65428881448144c0a2702b13be385dfaee0432c41ed51eac8fe64ef1bbe48200a2efd098204c204c301cd41d4e0792077fae6443c0c7c71ce44f06908c87dce08028494446301190094abc1244cf846a5deacbe3451988a17050b0276d0df0a075436f0336c0e107db61fde0f5643fc2fa18200aefdc5dfc100509288411020901110088a088e074d83a7d0e8c87385dc00e8f826081308130c0792077fa1e310f028f1b42333486832c23f1c0fca0fbb43d923ef976e0b3ce431607e3c372c1199df0cee747792ef320928aaa71554011b1094a88a602ac0ef551bdca07546db818b17c94100538f89c86430a030b81c76ad5943708137908b41d201d9c3b820ef32155078f3bb08200a1da41dae0edb4757a1d5955c69de31553872190c280c2e071b238ed1b6e06e1037101bc81bdc0e2603700ab342968b5660fa8097a03f001d240f3c8fef03fd21fe0172c2fa10f18045501e8c9c860ab49ca9874b03a681d3cafa11cdf0401424a22098104e04700473811d01cbe076c03b723ab90eb0875542a10ee0d12f4091e46eb237691b6e0dbf071b01be4390c129542681a4e83a8abebdce8430d9dbf415080b74bf7a5f263d6a12f4ed9a4e48273a15582e8e825c04b910ea2868c4543019d81b5c298e0a042f868200a2efd0ae2057207dda3d3d0f648fbe428ab83398293b3685cb33ef9dae21b211b2c8670067501a240d780748076717bf831aa18d10e903b4f44b78ed551d9cde4e1d9c12e44344a19c01ade06ba763120181da3235ed1afc8670067381a940d7406d53f1b0bbe4657a5af40cb89408096c0333c0c4a2fa04fcaa2eed0bdc0ce713cc235680d5cb55e5f362fe043a8afdf82002249d0c983a851d7aa1108110e0937024e01014092c3b170328a367d0da086d14338019c819ce0d7b06d381ae01aee06ca031aa18d15d240ba6176f0bbe4657aec050d9086c94365219c00ce40ce706ab835ec1b4e0d9a035701b440ca4b9da032e231dd397a0c7f05efb84985df232bd0c6a86344333017f8195e865c4f902369d2f7c0c3e3eab0bbe5d54019450ca4bab61d750dee5388686a543532eab86a7c1001124e8bbe4657a12d812dc096f025c012e415760abf1d5da12681dae04061d6a818d50c688bdb0333017f8f9042ef90d9086c94365236590ce006720673833a81aae0d7b06d381ae01b3406ae035e0e768507c8c7f063ba2edd17b60bdf05d322c5d3ad02bfe1f4e12e45bc981a2525c27d56124e8bbe4657a2e68176e86ba46bb21af10ce006720675035ec1b340d966f4d09274657a367d0da086d14369219c00ce40ce7067501a241aae0d7b06d381aa81a9c0d770365035780c6a86345d43aea4117342ede1f4e040045df2ba4825c8940804030e9550bc0e7d6388610c96f730511028902898144e051402b102ae8157c05601ce70e9b074ec3a74475d81da9d35439f81d2ee9aa7410ba6e43c883f181eaeba641e7d0fa71c893a66854381f587220867006d38e7fd74a22ae50ca50fa703a40e9050d0a8d0e4344219c019ce067606d3835dc1b4c10c90328ae94432942ef90bcc8aee05ff0b1785dda1ae91aec86bc4338019c819d40d7b06cd0365873b40bbe4657a197118ee866621fd04004493a2ef974128471023902398126c07690403010180ec48eaf5ce4224680a82097a1d0baab940ca4ba2046d3a1b550ce00ce706778356c1afc087a058da16390c000bdf0bcd16bc0350835ec73b4075944cf04645135e09bb390f065146cfa1b410ce006720350834fc14b60eb644dd846450988099e029007599d0387ea9ce5865187f70e4410ce00cdf069d035ec1b4e39fe15728651925ba339c1aac06ae03688194973ae39da028d39f282f702c5d4e80163a177c8caf5cf2892dd19ce06d103292e3fc0bcc8bdb032e2199840d818ca124eb9da032921b410da286720673834fc3c928d77154a852285df232bd0c72ad1a0800a72917d3a12394e50058e441d33e995730abd56a148030710a39c24368a339c1aee5ef6080089274238811c812341d423bbe123a09288bbe432c219450ca48c7e031c0e679151e0548078781f381f5e079a43d821e99735a8a7e053d03dd95b961f12177cb98307bb218e40bcc864103e2226ec0a6087044382a36dc1b740dee071bb8488200a2efd730884c10261026180e6a0ea703c903bfd0efc87815cc48276d1bdc8def46db836e869768dfb054f28cc85df229f814f40f0656e587848767b97a9107a26781c0c8e0746db836e81c6c0def087d929583cf23fbc0fc038ce1c720e3e00ff0388b1ca803e9c72dc1ed60dc0cea2177cb96407a3a18e40bcc864103d22155813763941394339561cae248d54132902a46178185413b446fe177cb957431c817990c82e45a708a1efa0aac09bb154827285185e061554c10a3a07d382ef971fe05e645eb02f6c7252b93342ab026ec726e393d4268841291b6e06e5091a8e1143d54276d1bdc8db71036082a50c4818ca133c0a9b1c26840a9c87c12511e8c899e08150e1140f688b76046fa237908a89b2e177eb91b07a3226781536235a08150276d252ab845030301ed120240b766069391503d222678205412351c2287c88657a19000cb88da7433801ae8bdec1558137609db46f7237bd0df08db706dd01b781b6c0dfe071b037ec0e440708152d0ada85df2178018fe0caf463ba19713c941b3214fc0a7a1c7922ef90f74adcb1f0f38ed45df217f80bcc86391efd0bbe5c72817990c720bdb03dca18c90c805b4a0c821f2608028494422201114088c0e9b039c21ce908d886e54373236dc1b740dfe071b037ec21f6194e42b201598143684ec13f50401424a22ef9195e85650567815a4713c84440222811181cfc0e9b039c21ce9715038ae451d018e40bcc8c7f0320819711cf48da744dd819c0394286c806db818c91bf4a7e242a68e77487da26781c6c9f2913f50bbe4312017f8143e85e646ffa18e41b742153471b90fb9c4e388c9564932785dfa1961186e0c3a07ad23dbd264e86ee46ef260b51b6e0dba06fd037fc203e89da0a1d132743772377d55920db7036f0aafc7a34249d195e85cc05cd02e6c1d2e076a03c881f581f8c0ff603db23d5d1e7c90c9435d235d91aee867003390339c1ace0d6606cd01b440ca28652463f0e1985592132770c30bbe453f029e81efeadcb0f950bbe5c2683f7d70b68bdb05ef8b3e85df2179918ee90f0032081800147407ca42d60155813760fe75a5f9ca18a2a0400938f18cc9870a43ed2380726e15fe2c5e21f670a2144e1e7a0ba4255a177c8caf45dda81b00d748d7743380339c1af60da706d781b442fbe865c46278a5a487fc80c927c89cf608cc05ba1a3c34cc82ea019182e041fe9150c1e301c1301e790a322e814ef18f568200230fc6178b81504ad01031108e079e4200a14645d2033840e430451c124ca932421004f082ba01139864c1d65152cd016701e8488700b37fb476730528342a34390ce00ce706bd8369c0d94bff640a81fea700284944398024f997743b380928b2ee424f01f801e3cdca21ddc873203a801d441dbe07766797079e453b0df900e90dfc212eece4e1d9c37eb5977212982fcedf7a1ddc873203a883ba81dec0edf03bb37878493adf7d092c37a349cd37de876737d685df232bd0c6a86344bf4aa6480ce037d36f972a0d4f9c0c0489cc4369c17b6065c4657a333c0ccc1f95494d8c9f83102a1f93f8e86c54312b2c695661c919be1a18443cf4dedc6f728a77053b01cd80ea807705bc28be6d276a2eee1776a5b2195f0bbe4864a3cf90d748d7646bba1af114ec067003390339c19d40d7b06cd01b441b2c0652431aa18d117b643c20800892742208110823541005124c93d146eb237690af00db706df836d80e18041542c105959bc812e485130289c79741a251a2c868c43380339c0cec06c806bf036b9a65ca8490b8acf0a16dc81b608028494538e043ed0fdc8e36438e238ed1b6e06de037081b941bbe06e0046f2237d118e046523af040148d58bbf84c7030f809d08c66428104f883a501da0219286ba46bba35e90ce00ce7033b0337c1a8c06a81562a0bb89cc2a0e85df231380a0a0a0702f32263809f0924409d10bbe4657a1a251a2c868c43380339c0cec06c81b96235f81b5c04d9032e217990c500c3e18cd09274657a154409b034c71b96219c019be0d37069d01a841b4e34ae428d0d2b10d2c8ce706a702b190a98093a432e2256c0c5014260d2806a503640d3202744cf2c3f54814d9e1432bd4ba6722a0ad0056a02b2015980a80053e054301de560a4b47702da816d816dc07f81b1cadc201f7c07ee43f4adc24246e09e646fb237dd1b6e06de02e4a8f682e4a8f39b5c2dc100f8c37011f1f36fd03de03ded6c7809e744f32db4d1084d72c6de409e646fb236dc0dca36f3081b048d46a121ea6246ad4da08028bbf5b66a25686daa857002b9010400bd00fbb422b0237d092886584372a1b991b6e0dba0377037d80e540e1f0252a279d169e846605d387ca10c5819866d9e08df4372a36dc1c6c1098589717da4453292b8493a24e911de0a971b600d931131e04c80937013a924648694455314598657a4e8519be8ce643380339c0d4a06d54ba909274657a1fa11ef48f8e43ee0d72c6c7a84561b4ca4e85206c8cdf4338a33990dca867003390339c1b6e06a5033e01a380daa0df604f3a14045f2a34e8049d22a5d2ea4249d6cd084a6049d2154811fc368e0237222bc2f50b53c699b06e54373236dc1b740df6071b01ca81bf609e742808d9cc13ac8694434b234b96a7886700673833a819ee06a106a70343c08c08ac6448ba1369134c2efd0cb084c40264014010c440c4602f52198517ec06653e410927424a22efd0cb0b4c61b20a1b951b6e06ee06fb038d80e5404a544f3a2568127488ef054b8d931098805004311031180bd48661462b82eb80c8a7e9a13ac8695434b234b90ce40ce70675034fc1a9c0d0f11ff8520824a211b944200465226109e646fb236dc0dca40da6afc360803f421fa51ef48f8e43ee0d8700f5084c51a3f8d5911ecc88ef1b10a4e85206c8cdf4372a19c01b6e06941a5da26bd38ec100113acb48b434a2d6dc697413d008ac34c604ff2311809288658481b2a4c00dca84a546db8256808ca0dfe03950d70c0cc28f6643160a1f9ad8213d06c040fbe03f72172547ec2efd6bfab5e003de0d7e87bdc2efd0f8c0f8f422b0d325698c09fe461d82fb809288bbf53648a4c04e4828fd5a6621295213005ea42e281b9508ca05811556236dc164e8624038882d1c5b341005177ea6c91aec215c00ae20b2646530b27824a2a4c0094a895a02328d70c11bc86e546db836d81bd60e3602e4b5868344a34590ce00ce7034a03398359093a151d70927426c0d1d5152e093a501da34590ce00ce7034a03398274213aa0ce00cea044d0337c1a1e040c447f89178200a2efd0f92b5a742b8015c41f7ca6c902e48b269ad0817246b00b56403d4ad5cc3d54d6680f5287aa536489c90556005c951d9054c1a3a817246b1c07ee43da2a3cc11be88de445381190118ca4ca4d92358946db81b94206cbf1a1b6c0deb071b0a4e151d8058102c103d9d138ed3061ef6b5730f7d0494449d812984a8635161a99ad3486ae407c603e423e3d51e640da6a9408df4372a37391b6e06de06db038d81c2e35655ab203d3c51d81ea60f78d52e08008a9602628d1fc6aaa34d05a45a1a510d2ab53c4338019c819ee0cf608ae046089d0a10e019be8ce643380339c0cf4069a034c01140953ca3b07bdc100508aa045203d4a3ded0fdc8fbb1a3f83d9d08cc1235549fa1b950b044ee6124e8694433801a241a3634e812750f4f43de2d1fc3d941fa10fd28f7a47c721f7008aa352a5a3f8d3483d442efd0cb08f664bd40aae90dca86e646db836e81bfc0e3603950396c143e8c570316017a90cc2863c05d3a8258200ad3f46a2207e85a7307a89a840cdf411bc87a947c7a3ded0fdc84661a3f8f6785dfa1b991b9c8dba036f037a81c2e04d5430b017e42cb41548e45411500fd4840145dfa237d0dca86e646e7236dc1b7406de071b037a81bf60e17094b22fb809ac881e0211042602cb4154811fc257e0fd28f7a47c72115468fe0f664bd40aae90dca86e646db836e81bd60dfe06f50d231143e84d4462b820684e3c1150234e237e09d489d64262a8da826c04ea82dd123685b70d1f4bcd4d319a46cd2f856341361a5cc12511bf4a88446db81194e51428b8697691bc246b098e04f704bb0633412510ddc47160d12868a468b219c00ce40ce7034a01a8819cc0d3b028d34ac869d01a8555dc100109d49dd3029627d58084ac76a080084c5054b02b190d4a86a646a7219c00ce40ce7066f834d81a7e0d9a034b027593b82040c4417820b80a4889f6461f063a85b784f91562c11584fd4119923441314152c09d6434a24aac34ac125108ac22104372a469d1b6e093b22570551026c12c49749063589532ad110d809267274332dc16cd0b6f021e2b1b826c015449194c7c996dc12511c6c8e37438e2cefd4e488db706dd01b78118e0ad6038501c481bbe08da4593211540b482560094b345b553601ae41aee88e61ade06ba447304945460887ed094a932706db8cdf50e4c0ad742310bbf432c2b98552a88dd646eda71d9160c0db70370817a90e540729031e18529a1ca15b0393686ee4378a36dc0dc207260396319885dfa842032c4196132b2b197340b040145dfa9d4c5d028926424921bb91bbc99f24242036dc1b740bce020aa37b80dec0420254904b92f8f07d40f180455067de340f460b8d0400ff007ea4309018400f3c87fa59c20ba055d2004f058d799f285bb936f82002249d6812840802210221d9f341e3825c213e4076734048262852089720cff80928b2c5449d812999c9cab140ff0040147f32ca810b8c07fa43cf2ce105d201c8604932124909e084206195049442dd043a96534893b022ab38b85df22f7c57749c3c200c3a3965d89ce50d91055139152f9b42e301fe91fbcb3d542dd012511eac87d4022b040d96716893b65350f5647f321f5060382ac51741079e980e0fe682dd12348657a155432e41251161e33c519e12128065c83bda0928893f19720eea99db8779884c2bf396c204008200a38d91c768db7037081c280dc01309164d049444bd0cb8d127604a619c98ce9c0ff033ab42b401504150cce666752339f1ead0b771fbd05186069059a17468a698673a339447f523d6916ec0518022a338b82b401504150c07f819cb8a45178bc16685d1a29a618e4b0de8493a4db825c213e4049d2bfa81e3c331b66f908df46e721b780dd80926424921211734c10050a322e900e430249909249569523104552fa107ea59a1a1668534c0c3f084121b210d9286700339034dc1abe0da706b302cbc66c087f803f003f9961bc8b7619a4a14640f3c8a760537814d450f41f260ff030de4200232bd0fc00fe645bb0cd250a320a2e03cf21ed5541c8aa7156602b190818b18744f501098131c12ec16b2065c8200acd1121f6b2d8440d115398b1879e83fc0ccc81fbc845505bb81f80666607b545170237d3df6910f0f058b9a5118c1ebb637b17e725eb0fde422a82ddc664807e003fd214e414ec0a6e07bf21e790f928519138f2ac483f00a3cc65a008df44932146411ee079e45378f7e85338150414fe0a7b198983e391ef48a9638ef331142cd31bd99862cc251f2e87a0597787c1879d23e3d63743dee534c0c3f08412c32d0d9086c94338019c81a740d5f06b302cbc65f60f3761c7040055072ab300818b18758b101098131c2f2343dca14680aa4467a61baa83a1e3ccb921b6e1c260c6a8c3e031a2313c0c4c7c82145c48d60b0031ea164d0749076783fbd962c1460246e84560373262405a7c46f0388c1005400413ba0b2b04014887843ed11bc8e3b44639f30848381209499437591bb48db706df836d81c6c070c51d90dcf06eb023e8493444cc31a41f500802849445dfa25e86550857002b882b980fb8b2ac059321c291c2eb1ea46db81b780ad006ee07170373811bc84a544b3824182e0c2ddc16ec0fbb54d30fbe98e42ca4c3f5433bd0cf2867006738369c0d945022177ca06c031aa18d135b00c3e222104944372a37391b6e06de037701bb09f7c1fe063c4328f1870879e820022ef9177e84e515072c92d160c059002c002c1c163c32644533815a0150c0a7f053d8482917ac0be619342105863b48424193501fc90fdc8f7b47c7ac5883f84adf3578ba19c0640a0d7b088813ff845389bec46fc10056194041559048db68200a2efd3c6031ea02f522fa817cc13f742002105863b48424021303f795c5688a7082109bec11be8a2e1927229bd857c1eb90f7c862927ff0401424a22efd64648a67053b078c063d431d745bb82c990be805781865012491bac8db706db0371c0ddc04154252a1188086086060bd50401424a22efd63c631f518650c85409248dd646db836d81b8e06ee020aa129508c431df421821a510d2ca89d0303019c019ce2e2b18ca8369c0d9414080fdd0bbf42b4029fc14f631fe07ef24eb8164c85f4090521810515e8db706e78375811f4247e0e148e1746db81b781b6c06ee06e7303485bb82dd80fe48f7b47c7a1fb93f84adf343382e0298f7215a01fbc8b7702bc0229c5cb0237e63d40fde45bb815e0593412510e14870c46db836fc0ddc0dda27df0a8652a9059a17468a6998e4c211c08c4128658ed226bcee9c10010818915910f704014f18042604e12858005bb0c3811b6e0dd6038501249124c8b264210b0ca98c00fe683fc0c6c514ce0541053f829ec0fd4b1bf18cb0fde82cd0b8ad0f928f7e43cf27f09177cb0af461f026d83e4085e64553080686bf478c0635a1faa092489a66195319607ef22efd16ee31a60840062d02cac12510e148e17438624fb91b6e06de06df84f500ddc0dce06ed0236926cc12964ebe196233a832ba534cc35e0802849446db01bb81bce0e2e039281055094a85d50f1022e1d0ab40aae192f0400436421b290ce00ce7066f81a58fffc1f801e3c0401424a22efd0c5c31644473811d011d60ec6448fa2dd80b000dd646ed236dc1b7e0e2e071b01c300e400b86487d84260164c860402fa06199871ac57d5074100127c82741615f040043f522dd80b00311e420b0c4c452a807fa453b0c4e10a300a2e07ab21ed525c2289d09f2042096178840c436421b25154e04260ee0a19c00ce412cf04c70357c1af60da706d781aa8158c85760597813d8ffecc48d1b6e0e1b02cc09bc508a408f63df5056802b30c48d1b6e0e1b02cc09bc508a408f6046fa1b991b740de6137804ac8200a1b940e1408df441f8b2685dfac409150c0a7b188a236dc0e12070a0593217d057b41005177e8db6070d81c440e280e2e039284e15082a859805bd01750090808c7099422e19180e325e0800b0eb428c028b81eac87b549f204209187e30bc436421b25154e067003390346c1abe0d6605978ab30081884250212095f8200a2efd2120041542420231c25048606250d079e43f5215053ad4386c0b309bc661ae1faa615e89b66165066142ea0192818ac336a60fc0f1e0200a125161968444022281cc91d1e897a05bb0ab9046d41f51863412116ec418d53fc8958d0d91077944bd0c2940fc00401584f83f9916ec200216eba4ce8493a4b8421048c3f049d21b210ba4089e03380a27cfff4a274098a1dc1615b289d026284e8820024209187e04c5054b049910d92882e25350401424a2239c08e80766582a091f82b40146060ac040043cf23f991eacaa0e49f204209187e06c84364a19c00ce40d5f06b302cbc5598040c442381005499c8580038521c314b9c8db706df836d81bb40415447b092683ea01005177eb067426081cd41d4e0edf478da15040a32097a05bb04a551bdc86f8437ca36dc0dbc0dbf0377037381bb4422608028494582ea11140e648e8f428c825e816ec2ae411bd051903f001de50a82097a182b09d087f341d99351093cf499d05195b9f048817f421714171c0b8f1804a1394606a85aa172f01fe01e3c0fef03f521f5051fe8542030c01f804be087490ab4810050a320ecf05bb897bc4a5625f14d912d8d60630494446fa9bdcb6c41fe01e3c302c074f83ed9810c15086050afe4030c302683a48c0941f3ec0820fc007d407678146558fc1fe95a6207e007678b6643f54337d19cc86700673af01871b01be808028bbf44efa98882784337d19cc8670067381a940d900d16036a87e3831a4bfec3cf419e819f6baae19be8ce64675a19c019ce0676036401b540d8006355749063496df214e85ba4ad9743380339c19d686a5035d01b201a2c06d5033b018d50c6886c017491f8e8352a4db06a7cbf995d1a2eee5fc6936e1777270b0e890f564767afdf8ca7215697cd877183a4afd085dfa236d0dca8dce46db81b780e220e36037c0721813be98284304018285b3414617e5cbeb85f36077057aba83797d181e385f4087795749afc5891a8f6797850bec00ff02fbb427283fbc1776ad8216a90950d59d41e795b7c853a16e9219c019ce06a5035d01b200daa1f8d0c69277c56ac272997d3017790d749d6b5aef05c95cbf2aa716ad10ea93948b1b8493ab621092a9d6e0910078e5f371de35f3b1f6817771de30e4d82e59740c2e5d3cb4bd655ef48a6717842a8485e48846e0800842408c1097a5cf1040146db037f8082a84de0a210dfa46fda36dc1b740e3606f78721827841005092888e7023a01d911d5c876643ac225e80a3022104f7c091e83a483d591e3c07e007678bdc440a807fa572b2f70979203fbc0f3c87d4051781fe05ed220510ff52a125784829b85e5c0fde47bf21f251fcc897a04cf043a94e7409db4270026ec137e7d261d9e07495eab2f53124f097a203507d407f7af4a977f2b621092a04a9177f88dbc5e0811aa12f40518531307e0078f0bc8408028bbf5796215040a320f5647bf21fe01fbc899e04bd04550252a89db430307210208407fa5509229b85e5c07c947f3241645560105640d81ad82ff7079e572b0bc900ff02f1743f523f795d321fea5ab0ab16150c0a7f1f0d2f0917850bc75150c1fea5e2684e505378bc500fd4af151fbd07a843d4a25e9715c7d505ddc1e790ff0051907ab23f790ff48fe644bd0aa9c8754b9785ddc14e55094299c150c0541150907a289cc2b6583080baf20d9006d5281116bc19ef0bbe4657a17792f7606ba46bb235dd0d788d7a572f018d50c68867003390339c19d40676066f833dc0d120692069d01a841b4e0cf60341034fc0d48069606a301b4419fe06a814c70ba945dac9f66432e22f6c0ccc327a0800892745df232bd3ecc865c42f002f7817b606660667881e85d708495175e212a008900ac642062ba9c0a78aea9028d029790850042611ad040042352235d08481186124e893a5755a81f808b004dc175702b190a5c2a9d1535055e17552ba98523cba6c20041468e24c1001084a8a92446e8534146d04004493aba7c0818847944a713f982002100808342e9808d5046a555188d6828c291582002103108c0882f020d08d7853baa1285df28000657c3759554a9d62390c72a6177c8caf435d21af10ce00cea06bd8369c1b2c0635500006348ef189d644eb00492449321005092889060242055a4f10c2efd0cb08c3a03f8a3fa91ede84560875211980dcaa88406db827f91bfc0ac7526d0401424a2237d212006e5420aa36dc11ec728a2ad283ea531c18d20a30a3f60d7486bc4338033a81b4e0d9628110dce484c8b26853b2a12825b0158425c88689468b21a310ce00ce7033b01a500d900ce606bf036b85c408c17031a218d5281012d803120a6385c5c0f3a43f881fb91eceae0c4517011983eac07e8491aa1b951b6e0e1b0388816600b005b1a5c56079e570487ea85bb81fe05c4a0f56428c0a3f43fd419305c423d5a0b002aae164d051852292e0803cf24a980c688635496c0a6385c189f5607ef210050f6a87ea47f323d59145c0b770ff02800855604c26177c89d64fbf93528fab1fa38c461408868b27c78953436dc1b7e07284f0d04004657a33dc1aae0d5f06b38369c1b5e0b2e16e6a1971397a855502aa0109045f41a501a7c06a5035d01b100d900d9f164027e353f1606d54673833985bc206204f9021314136c13a208008bbe431c82f78193e9dc102742103114aeaa7a120ca4ca0e148e175364a36dc0dbcad0e19cc0d7e5b7904954ec1054104bd27428657a817032e418e48cd4833086a41a251a2c868c43380339c0cec06c806bf036b821a8502227404a9a19be0d7b09532d978493a14e8254c8c1f060d835ed0d7c8d7e4360219c00ce40ce7033b01a040d0a0694034d0351c0d4a0d6f0364019f00d1c0d2606cf01b601a2c06d5067582b19127493a145030b8e447105c5545b2be21fcd2724390d13a1541b0caf466fa33990ce00ce7036401b556bdc1f504a56b4b60f240fc7079fa3f5d0a32ada2174c8bbb435c219c86bb4109045fc82f432e432bd0d7486bc4338033a81b4e0d9616b1865c8200a36d81b8e770a0d748d77435e219c019ce0cea066f8343819fe138e59e70fde51050fe68533829e814fc0f0743c1272f9152e73420aa8283a0a2406280c690dfa46fda36dc1b740db6071b037bd3134778c993c46fc4edc5af066fc9d0058bc1001177c856e056f0b1791f90b4e5177e8618030a030b80fd80ec603ee03c581f3e074403f4a1fa10bd485194e492cec4533815800ab8053a053b814e00a6c2d2b17770fdb43cb03ed80edc0e9f07ff03f3c4e3c1fca0c301faa0b0005b949f72d2c124f273c450704954ec50bbe435d235dd0d7886700673833a81a6e0d7b06d781ab81b0e0d96031a2319d182e0bd7168ba1788560c309a08008bbe567aa25ec12fc097f039a03a980f0c078803c803c981df687954783a1e09141c078042ab026ec0a2c06585519aa8f41bdc86f84993836dc0dbc0704039501c202386273454890bbe567685e682002249d449c227a446ba892449d482f4b5fc81b0563c2ae5125c81fa959a2897b078781e240f240f2715a201df9177686ba46bba19c019ce0d7b06870b1dc123687965606017240a840618471f040045df2b209182e06344319214440a240a27028a02ae859448817039a03a980f0c078803c803c98100e080e05e30afa10f0090fb430c038d90e38879546db81b780ca286e506ef84c9c246a0f1a45dda5afd0d748640033807c75498a8d5706b382bf963cc2eed08008bbe435d235dd0ce00ce7067b8357c1ace0d7b06d7834381236abf61642a2b6c15bc0adf03a101d801f3607e203f203cd90f628b5b087daae483ef4af8157f40b2e0b5d2c6f47dfac7e85138184431a42eed0d74867006bd81e3963bc249d12b62d7a177c90d4159fa18c90ca4953445ed831fc2f3412510cb0ac4f4547815201cfe075e03c303e6c0f9c0faf07db2ad100f348bbb42a1035dd19ce0d0e048da23ec581807c44324814c50e08870546db836e81bdc06dc071ba49195fe213940a320fbf58950b7657e7040045df2b07912fc097f039a03a980f100790079301784178c0795532d02eed092886ba46bba19c019ce0689069b81a841a1c0d87048da309811f606344289028980f008efe4c25871f1264e0dee46db81c102d7eab1a43328129822ba81d6177686ba46bba19c019ce0cdf034483438091c891b52a183fbc0fc007fa42a101fe00e920ecf581508fe047fab5a8ab4885904a6a04005600a11f811fc040c423c07b98493aad69127488ff047787b995f40afd03cf42ef90c3c16bf4bce85e682002213d587c3efd5a2410050b0005c912672a4f85270870a425e036dc40042b3b11bf040045df212f812fc0efb451389cf82a101465398c1005177eab4415d20af41098204c203bf21e591e368542030c017240a3224ce4e3389db85df22efd57448e7f03af01f381f5e079a47db23e990a84061802e48146416ec24ce438521c311c34a4cd06db836fc0dc20db606f5838d80e5006fa1313013c113be9ca903d321ec1144c12f54633a2f5c33c88bf60272217a9400485f82bff0bbe55a80caf95d0214643cf41f8056d00ecf03cf2ae2d182e270b030c018d11ffc07f64289043ed0f708e36438e236dc0dbc06e506ef84c9c91ac10050928ab7f4222011141d360e9f4747a2dd80b920580149f08db85dfa196156d68c36061b818701ffc8fea45bb017240b00132609bda1fc5115e046607b7a2eed0a242b692f5307fa42a12b1f861f8c67824a21961173c05d003a603b581fee0cbe03fa23cfd4cb023f203ff2172530b41001124e86ba46bba19c019ce0cdf03448343826541032177686ba4338035ec1b4e10d4159fa18c90ca48bdb02f3231fc32e4833159f436d81b9c0415422908df886a065182728289c254ca83608a4721656608f0f03e701e691f6c87a643d823e990a840466313b040145dfa3c78564e857002b881f711f76a6ed1e9f265603fd21e79563e07e943f421ea10b74824a4e623f9a55cc2b0603c72b0d8513aab88493a24e9397c272b04ad83c1d0a1407804324815581376299a124e895b117d0bbe511c02eed0b1c8b1b4319217b958141001177c856e056f058c820021ae91aec8d774338019c819ce0cdf035503438091ca728041d0aee911c02ef90b1c8b1b45ff01001177c8bbb506607c750d7485e6442b019c015d44a1e49701aba49701b462134933a0802a0990c25871f11bdc8def437c236dc1b7406de06db037181bcc0e27156681055118c04de0236264a4232289f72257099f22e104004417010642d04377d309686de038e10fb8fab2ab990538a8cd547a0dee486aa0ec86f7036ec0e3810fb3953051a0a590a2e519b0b6f03092a0e830907d593b7c27380870045009f309df53a204f086db29c886ddc385d38d043aa18cc86c8553606ca90a4a756823319298372a61411b6e0e36390d082e08a30bbe43f084325253c179a105e291a146c291a177c8caf42f3235f919ce06d5126f865c84a785de87e7218407dbc3a1d0c203a7a08028494432c218b80bb01850151e870a1264e0dee46f7a1be11b6e0dba036f036d80e0007040e50a37ec0e100e5e051b8297d5494046c421601190082a84a544cf82a780a008ada43348198866f419c019ce0cdf09d0a76a8e21aa8350d4a9dee3ead0c2f087da18541c6c91bf06db90fd8200a2efd0e5495431caf0bbf432c218b80bd4aa4c4200a2efd114c0454152501055470688c606071161828021988623c1005092888a6022a01055090c12960cb0a37e463d01985155e0ada429285308200a2efd0ddc8ddf46db81b781bdc0dbb038e0923427842efd09e089df49b2a134809c04652543e0fee1513a81b454248a770ef3254203f525aed0ce00d7b10362799853b8651853b8652824403fb8543605ca0fd516bb5028819c01af6279946cb233a80d78220d0ff50caf45dda4ed44b627d4a09ca283742e283e9c0f1c0fee146503fbc1e3c29794533829d80a740a6f029a8a679534c077943ea01fe90f92874953ef0c3b13fd29d7076781f801efca9df42b601594393686ee46ef236dc1b740e3f039301c14177e862e02428192414cca783432b2181818f6186a090a064907f321fe03c880490447b8a259444c3b3c08028bbf54d42a6c453708571057301f940928848503248a6951c5c8e2f438c236dc1b7406e106eb01c981bbc0e56038301241238608f7032a212950a4c0aae4eff064914c3aa63516f4871446db8375891cc15b00aca1c9b4377237791b6e0dba039301c154d1c1ef00f82a616253aa59e090a0649170d0485032489dfd506085260ca9077943ea01d241d9e097a03fd21f801efc87c954bf03f990ff09e922fce12ef2fd32210543a8a1f89ce8caf824281600170ca88b1c5d123745bba8f383fb23fa84f0007be43dca19240b000485145ba9548bf385fa53c9450220c4c057c0b59092749bc8a3a051aa093a54b92a59d4b342ef948ce97e702aa818d10c6aa8de0fbd22f784eb4189418fe19a20b5470c6177ca46742aa879d052be06344312a92085df21b210d949e7e43380339c0c4a0daf034b019a10c0213aa177e9e30084c055a441f48dd646ed2376d38ec8db706df81b840e54070c03948470c0b28865645f798b584bd02a18ef6423790dca8dce46db81b781c6c0e173e6d26c9136a059585dfa1961186e0c3a280504014817049483772a4ad1b6e08a6037288df8200a1bb91bbe8db7036f01b941b7608de44638415874fa2e3c399417993d3612d11af7040146db038b8082a8484170d08f639eb2786452708fa85bba8fd87ef2115816ee12374372a37391b6e06de06db038d852100e173191040145dfa9c1915de057802f5210550c080484515f077945c787fa9479848dd264e86ee46efa36dc0dbc070a06dd81c7147641b951b9c8db7036f036d81c6c0e17084c18c8827521320131e49ba195ea89d09a0a27590ce0098e036407e100c68908251bb201a0d2d1f2046679e4c907d865683dca2638098c49ba098a289d13ad06894346219c00cec06c806d7018d1508e18d608cc11ba0a30045413f50927424a8129850e88a67053b014e814de0535515306ee46efa1bc51b6e06de037081c980e38072c084c211c82b28726d1bbc8ddf46dd01b780e0a07013bf50bbf438a038b81c6c0b7a0c5a0b8687f783c781d9e077943ea01fe9512c07f803a48a2783e4c357c597c1925444c1a510d2c86700673835ec1b4e06ca25b1074903fd21f800ff00f7e43e4a31e80c92048504bd0a2211b6e0dd6422b0485510d049453ba06588dff09e0c249437e91bf68db706dd01bb80dcc9686177c862042f32456836241fa90fc007f803fd29e587bf44494372c4de4509e8ce7067301a101a1c0691069381a580d400d560357035b81afc0d9b03688275909d4a85c031aa2ee9124e84aa02e924ed8493a2ef917bc05e6430087e1109b209b6033801a241a5e0bba42551ee986a701b280daa0634431aaa0e8508e8670507b0bbe4657a1a503f0809d645ef0a0f9199e1e9b3ef5065c195f0bba4493a8b18657c32bd0a9813890cb9040045df2a0c5097c097e125c84e99415a82d8377236dc1bac124640788a760ff528294533a03c87678a0914078853a40a306210cc92805501e229bc0a6a0fef0200a2efd0c5c2806420a01308130e0f0f079382f3c0bd20f0643c229ff80c920485029921c110e0a8db706dd038fc0e4c0e56030d211c83ea27c694000a0044f8ca7ff1dbf27ff1dd50ef6429d203c824a219614fde8b9e05cf81e481fee203c429a83e590c92048502e1238b94f9a38be08028bbf53eda1308130e07350787880f10a6a07844324812140a6487044382a36dc1b740dd606ef0726c249412510cb0a7c54547815201f5e203c429a81f110c92048513bfa1c110e0a8db706dd037580e4c0e37084c055ac24941f804f14a7ac474b83fd8219286ba46bba1af126f286700673833a814de053506bd81a580d5c0d9607bfa1f290c68a79607eb216394f442c6e1f4e203c453789e950ff0074913c00f7e9036279b8324812153b841001177c90f845ff0215c0bcc85f109d320cc03f522eed0d749e4a4f11278c10bfa42611c6c871c46db81b781bac0ddf0e4da73e83702723d08f480f10a741de6177ca77b4efb0e360395042608ec415b03936979f0ca91f6042ff064902428531900e05e685dda2ef91aee86bc4673833a80d5c0d96408b06ee0395085f8e174726cf184791108ac1a580d5c09d6427527d68200410011a1c069602472246d13ac84ea420e1dc4825308ff4094c9aba195c8656432305560cf9412991fec78c087dc78c0e434375922f49d4e3c601569107d22efd1bac8dda46eda71d91b6e0dbf037081ca80df2072908e1813c113bea0340cad040148fe8bbf85bb136f8213040c82002213857fc7ac8200c806420041724423c85921bdc86f846db81b780ddc0dce2f9f0ada464701538330c172416ec05800ab489339499a9b22124e84ae3e3b11d208010400448da163910ac75a61c6c871c46db81b780dca0ddf2f9f0b774e39053a09d10401428c843ed1c6c871c471da36dc0dbc06e103728377c0dc01327046fa42bd36b41d550c301dba1d3e86181cdd07f243fb24a7530142efd4ddaa6e5030281600160e26ef45f307efd159e12374372a4c211b6e0e1b0b330401428c0237d11bc88a60231041592b2049482e88bba85dfa1fe02f542ddc164c870a470ba36dc0dbc06ee06e717d18200a38d90e388e3b46db81b780dc206e503850377c0dc00b26499382c1c11be88a7082b05181ead0494484c238d90e388db7036f01b941bbe1eec423284a5853ba5b592d804948200a2efd0b2a870a470ba1c311c348db7036f036fc0dc206ee06f5838d80e540dce039401be8264e1ca908e18237913be8656442d01824272498a514ce056802b4815904d40a67642e2817244a86a6a21336a66e8272892d130f412511fb40f1603ee03f5c0e880ec607cf81e284b6a0fdb42a1015000a7c079c47bd23e39483c08ef09d084de44aee1b9e03f4a1fa121d486e546db81bb8094a85d5023288e1d11f609174342a343d0ce00cea06bd834b8254c602a08008bbe532e22e3c4cdc84be04bf092ed336c1fe52dac1001177c84be02600201c101c0efb453f01e0911de0a970290234fd0ce406780343035d926341fe44ca8995a0f2a85421df707fe42a10f3f83cf215083fd4990508008bbe425f013000f2a8540029f01e091e0e8a970e69a34f91a7e8670033901a98158c8aa62803241e09d084de44c660fef03fc01f501d9e074903fd214f80f92a57712e78fe68200a2efd0ae207ce07e383f3d0a7c07c652bb86e792b8c952d0a6c07f94c41040145dfa4a5513be84d004cf91fb930ea950d0f1c96d64b50078e12da81fe00fc007d407f7a60485dfa18b816ec24ce42c001c291c348db70370836d80e220e36072301be80b629ca904efa182062d43c784ba4980638621fca08028fe6476781d240f3c87ea43fd214642ad2216407bf22a5c4bb625ef12f822ddd0ff487f02cb470c47ef42efd0e14870c470d236dc1b7e06e1037481c501c5c0e36039501ca00df40b7a08e184a5513bea17d109d0cae8657a1ae91af48670033b0369c0d500ac64553065c876781d240fd48580024a22efd0cb0862e05bb093390e148e1746db81b780ddc07140717039184b408dce0252a4c9c16f405d502328170111bc8c0e033525798657a2e3c461286ba526f153283852385d1b6e06de037703738094a93273fab078e120f04e8426f2257812bb896683f544c9cf97c12510ddc07110252a175408ca2d9e0928862e07f781f801d9e07f803a481fe91fcc87d405bb01600499c870a470ba36dc0dbc06ee038881c501c5c0e4606e701295264e0b7a02ea811940b808b67446f21918191e0a2e18b50b8f49a305aa12ba270c52afc95540c688c4f48cf0401424a22efd0ae00572074301d841f768fbe42ca22ddc0e148db7037701c44094a846502ea85b28953235ed1afc8670067381a944aae8ab73f2b0ac645532467820021b2919ce0696027526b21136c04da0f3f21324206495201fde07d44a8305c512a1a29dc0ff224e0496d07ea42e487fa8657a93410cb224e203c7094e90a7494ce4a6886ba43380337c319294ce0c9294a64a4e07fa43cf23b3c0e9207c9478f01f800ff006490ab48672c32b29246124ea41e09d082ee9129e04aa02e9093e50ce00685069f01a940d9006cc0fc582b190c6892a6460f81af91afc8d7f43390339c19d40d07035a01ac00daa069e112c82cb8464005ae03fd21f801e3c07f807ef23df90fd48fe645bb8160043f692910b2b069206bd84a98279a24ed0657a18d149d80628066781894137448ca3e367e72177c8caf431a218d5199e1f7a4fcaa2f7819ce06963b830b8f053b81e3817768caf435d235dd0d7886700673833a81af606d106cb043500ca286660c69241f441924a003fca4bc85bb22098385238691b6e06e106db038d80df49246087c50160d748d7743380339c1a0c0679068701200087c246e496c1fea0c2204e8434b2339c1aee2eee195e953346130bbe4657a17900c6c0c6e07ffa1e85171e0a7703282367d0da28da643380339c0cec0cdf06bb81a20274250160c9807f903fc03c784914a49903a4a4978200a91ec5dfc55a40f9286490cac8672c1d9e040145dfa1464252a89df4270026fca9ec91b448fe87ea43a4892050a74246a475309150783c1e610eaa915248fa078e48d5053a029c0f2f82b8015c40fb887c642ca219240e1498100e190da7436aa19c019ce0d3e069d97bc83c403cdd0a742426078f245b85170a1b8657a19711b4e86d543380339c0d900d7e095307e100c6a9f253e4107ea47bf21f800e920ecf03fc01f250c9204945221819554238a391463d839591cae8b060cf9036e80dbc04a5471781c54121c78e60928865843932393d1b6e06de0377037ac0e080714071701ca8484687080252a2de8238604b002eb012d0121c1cac45c321985160c0b0702a702719145c2b6a11de0a971208879e824a21bb8385c890e094b13a1466fa339919d686700673819d80d4a06ba0364034580daa06c00953230b8657a19711b4e86d543380339c0d280d3e035281b3019cc0d3b056324e84146c227942912132031d4245d14ac2b1a46b68a6702ae0157814ee053a029b014e046c8a38911f7a3ec87eba1ff90c303cfe0fd4879e430c07fa83ea08e910b8a048a048b08f801fde07fa43f001fe01e3c23da0fd5089702e90235d12ac867e43390d1a8ab481f25177e86490cac88f19179c19f2024a21e791d9e074907bf21380094aa164448702b5c4706953842310bbf43cf23b3c0e920f7e47ef21e383850216451c881ed5145e0655431403d590e4c8e4e4394280901b6e0dba06df8319d0e280e2e071b039180e3c070c061d82de80bd4a174057785fa820022ef94724897e04bf81e401e4c05e105e301e551df68f0743c5217240c9219590e1408d4c3c048dac5ddc2efd18f680da08028bbf4260813080f089c2a13bd0b8e043ba377824a21bb81bce04b5094b0494437701c10094a8aae14cd0dee437ca36dc1b7e072a03940470c653c249d46e405de51b7812a446bc100146d6880e448b206b19ff0bbe4633a2fdc31ac1ae90d78867006750337c19fe138e449d07f90657a54cc17768927448b02ee9095212f22803078e46990dee46f7a36dc1b740700070381471107c18a0141c8d374338036180d900c260c69234811a201fe51a14628020041ae9453e8670066f938e85c7021dd146c2ef94610938e443b010d819be8ce6433a219c019ce0cea067d8347c0d340d3e035281ac80d7406c80366034580d3006d5034f08c244616a3130633a2f5c46461b9e463708ef054b82b19195e865c431d02a98146c148a1336188b444b01530416a846a45632281827942ef918bc0bf70cf2217b03f1a889702e905a2831a26e78fc742e3c5ddc249d453e228e45c788b5545fe8cdf4338033ed15848ad045888cfb433f233fd0d0086700339033a80cec0d06069d035ec0d200d3f0362836681a9e0d97095302ee90800892745df232bd129e04aa02e905005122ea2af056328964154c055406678120118ce840205eb8266c2572827e124e8caf516008ad045888cfb467fa1a010ce00cea033b0353c1b2e063445dd212a827125006124e88d751520253848bc337d19cc86700673833ec0d4a06c8068b01b5411ae8634444b9f8e8493a343919ce0cfe110c08d785df232bd152e0ac64a00a2a98199e0a360633a148917ae18ea080088d7513d21120109e103208008927435d235dd0d7886700673833a819be0d0e067f8235d44f4844804a701031109e245e44a8092742ef2501509520d0e446ba339c67f4249d091c894f0bb90536029c07b982002249d156e0ba651332256c44ee245e0b70235a139e939c0a412273451f011e03be4273e0800847a454d2100808380c3f0cf9a6afc08c0850418cf0a3b0a59092742ec94038200232bd158c895f423f023f80cb8840c4643872300cd089cf497609ba82002245d158c884f05530480835d21af10ce00cea066f833fc124e88d6446ba81410952736612b60458101b848c82d51dc08493a1ae91aee86bc43380339c19d40d060687033fc11ae894e39ad0ba60bb920cc39b7092744a7012a0523c1f841fac90c9494f1cdb82002249d28749cdb46bda35f90d8086700673819d819f60d6f035d0345819d608d7510d2125408b00bba4206272445d34249d127484a917750c1f060d818481fb40e8703c501d88fe5c1198f97c2a6c133c14a20b8c2eee144e80f2393683b20b7205800b2b040150f803bb91dd40eef4ab482ddc43f68db70385016590b2a8578276d0bbf471b01ca8238621114394236fc0e18059642caa2bbcc5a4842c0ff021de03ff03ed80fe48fdb47c322ddc12f41e30108aa37591bb48db706df836d80e186322177e865850ea03de90f800f760ab4825e841f49e30420b0494432c286cd173c0b9f03f823f5d12f40bbf50dfa36dc1bac070a106ba42000db886e046dd01b841c5e0e3b436d0bbf46db038b81c6c20d746ed236fc0e18108002f52323c160c17020928865850bfa1284197e07d147cfa25e8177ea19c46db836d80e280e2e038c838d841ae8b7a06ed236fc0e182185084005ea85dfa37580e14072602492835d0db88dbe4370236e81b7e06e1071781c680e2c0e3b05bd086140bd48aef063d8165116fe19560bb00c8f0583017010b2a85b9175f2139177f19df0cc3049445dfa323c09c2060a027001701170c8966121f040145dfa19610c5c09d7026881348082a85ea45870323c0b2a85c04e1b216e40cd8316e08028bbf50ad084612386866e0395261681b6e0dee41ad040145dfa1c9941b61ca208cc236e150c05410f450401424a21110088c0e6e473ba1ce1145e099e054d99d885dfa15b015ac1c9b43772377d1b6e06de06f701c980e3804f044efa1959406832ba0bf017aa425c856c0e4da1bb91bbe86f146db81b780dc20726038e20df907c8470c41cc20f005dfa37580e4c20ec46572377d0de28c7b063d01b780dc2071c3be70dbb493320e688e1a1109029a056865725e7ce4dc32b9406a84460dc0105609248926448301210f0f483785dfc19610cac8cae4323031e8330c1251128e04a4418d1e300ab4883e91bac8ddb4e3b236dc0dc2072a03948470c0cac8646064795598f08040183952395d0e588db7036f01b841bac0dbb0378a0ec86db81bb81c6c20d40200a125109248926423e023dc9c8c2efd1b6c86e046db81b840e4c0e3b10208cae832b232b9191e780e1b6e0dbf071b01be506b473e0200c13c123fa277e1bb686e1408707a247ff01fc90fec8519088790ea86bda35f90ce00ce7035d03458bdfc1db00eb4876e4d44237591bb68db70370838d9021c2ef917ee51560a782b1a08008bbe425f025fc100e455e0a98089613df04004493a2ef9081408160238811c80bcc891a4b910d7b86fb037f8ee4c37591bb48db706df836d80df24d960e628b971d3d0bbe42f32188017ee319e0ea08b971db706e546e7236dc0dbc0db6071b01be0e54c612c30a01327206d2087077503bd80ee0877843b8a3bbd30a043aa172e07a243fb21ee11eb687fe07db01fc9329c43aa124e895b02570777446b4100138de9398101f9f388d2318a4832c237b90df08db7036f01ca80e1011c33c05206a46cb233a9019c32bd0c6a8634430f080390c4a065c46d3a1b550ce00ce703660367c1afc43c208008c4f0e5ea19a10b588c7f313d0fdb42e50efa8e4c877985cb0172477742e583bcc1001124e844804a701031109e12320800848c44afa11e9080411820b1c85ee0c6b0bbf4e3b231e818f677ce09d28535021409ba89bc8bbb8657a369c2b4e85540cb9041a081905ea463d185a82fc19f4835e0bbb82002249d26a02024096c2369d0daa8dae43380339c0cec0cfb067301a309a2c1001124e86c846cba19c00cec0cdf034493518657a4b4831a4339cfcac21bca1642ef9195e8635431a25ef8401c862505ff019713c947722177c85e64b5e0d7b82002249d0d908d974338019d819be068903401fe282c10231c84e41878969c7704206471f431ac249d177c8caf4ff2218780bcc865c4312818d10d9286ca46cb219c819ce0cea06b3035b80d780b3f42e9024e9177685550334231fc2e4418d538c8168211ae9fcf11ad049442cb242c50e148e17422a036dc0dbc06ee06e70129508ca237a080089274c47871bd11ae9c91044b92a0822d07cd45dd42ef91f6e10c249cf85e68657a19710c408da7433806c4831aa5b49154c7e72177e9fb546db837e80e14050042cb22c9917d40b0624150bbf470d838d80b3205a849caa387d0e208dba0370838580dfc0b26428022c18919c19610e54072e33bb0bbe4fc20275917bc7dca0aa22b1a0b0005b9164d092746cb25f9d19d40d4f035e07e185634249d1a9c06b906bb82b193cb62eea1b6e70ee25c80caf432e2249d195e8ccf056325fa509542eea3e421a26177c86940364013a917fe18d2177c92e44bcd21a2517fe7cb6195e9dd00fb921881388606250a9906c4854f04a585df217993cfc0d7b4c2e0635824a211900ab204a5454f0ada86bb2773835e417792f760d76431aa19c80d8a18822130871c4f1821b781bbe726e31201b9a0b1c8b1b442b820ec206477b4200419c0fa944de508747d36177c86c403640367c277018d6080086ba49bca19c0f9cc1005177e86e54373236dc1b740db606fb038d81bf6041544f3817a9115c09a7031112f8821a9287835d27cac9bcc42602cac249d195e988b43152333cf2e447f820ac16e808ac11ba0ce0069409d50670066f939886db8dfa86f5837f8138e1442177c8bde04eb2795d0ce01a52177c92e8195f0ce71afd091b4e6c0bbb820022ef90d9086c94365236590ce006720673833a819be0d06034481a481a5e0d7b0348034fc0d540d9a068701a580d5c0d6e036881af013ac84ea4864812f83dee07f928030b7704932237d38d01bb2195e86590667015540aa80aa605dd22eed3d941ee203a41ee9846f2165525204c9e177c84f20f6c817990c0409b70f561edd82002249d08e20472048b87508493a24e93d3e894f3b8704004493a2ef90bc005f102f8026e9193e0406042b810a81274907e04a78245c2e441001177c84880f6001799137485f102f80215c20fc70fe177c85e00301026dc0e907abe08029090046f21b951b9c8db7036f01bb80dd8049249260241c20ac13c83d580ece3d3f04004493a17181634863a041d8103115dc8471047302cec24180522099d040042062263c18ee70fe0800892745df212f826f205e645dd235ed0d7c8d7e4360217480ce006720673819d80d280d47035281a381a2c0ceb027522b1912749c8c0206210a00854257e08008bbe436421b290ce00ce706bd81a580bcc84be13ad092745df218780c6a86c84364a1b291b2c867003390339c19d40d5f0352035980d2c0d4f059782759158c85f102640168109502a6a158c84aa174d06f406fd0135828042ef9195e8d7b06d38197138869cae46a722f7819ce069613ad0bbe48ad9e3883380da7820021a081a7e77c6098a0a960a430bbf46eb2787137fc8db705f381c501c5c0e3602f52161416f42e1a0d2806a5036201b2013ac8ac6431aa27b83104100509288e36438e238ed1b6e06de0370837581bbe06e0049321249120c04840f0604a582408233825ac100524ae1252177e8dd646eda36dc0dc20e36039501ca423860656493a019202f542499092484840f00223d820ac12510dca8dce46db81b780ddc06ec09b384a5863d85ea856d22a7c330c1005092889060242012953bf21056146e14c60ddc86f14cf9236dc0dc2057938dd1c940bd504280819052142912107023cc19c066fc10d4d66c146016ec1371484c2309c22a688c725050b76030c137186efa1b780e381c8630970400420c099a820021ae90d78867006750346c19fe095f4235210949cf4100109d4841809d106a646a7a19c819d406c506cb0188031ac27982874356c0d740b17459d05de8215040c8240091782180415894c04008e6d212d812dc096f025c012e415760abf02b08767c0c6a86c8433801a243b60874e389104004ed5a102008120e9a3ad51da743a901e141e3e4b9208009da1475f03e680808080f200b1d6e47d71d6a87d381001177c9d81440b812f812fe0e6603a903c7c0f28080702f084b910d128670033d01a680d5206b2035d01b2009f00c67444f8313c2a6005a245dba16282bb410013ae48740075f01f840fcc04040407840150ce006b203640711d18ce8c4f2a611d6f474d01d38eb541fe43ad48ed707fb1ce38338068987d39d6882ba040c8493a2ef9195e9cef42e28176839e885cc05cd81d281d2e076803b501e440fac0fc6032d01de93a2206354633a305c0c52062603db228b83a340ffb454307504254c1cdb02f323cf91fac8bd608ea0277d137c47be08008bbe46bda1af91afc8d7f4360219c00ce40ce70675019d80cf4069a0359036180d440d9e034c01a7819d61c3e02d0a2cf909e4040c444fa17b00b1404f844238309909cc04c5028d03dfd190c1c63052d07ca886a217180c1c0d7b4e29819c0387c0b3e4354857685df21b210d9286700339034bc1ace0d7b067b034d81acc1c3e02d0a2cf9200a889f4e7d013c809f085f102f3218980afc72760c5208bb0b5d09264249211f00908105639c884004493a1108110e739e39d0892745df232bd17340b9b0e620bb783a41ce48e1d21ac90ce072f61d9c0927449d21a250d188670033b01b201b5c573231242efa0ff2733e0bbc92991a1d043e091d048c4247214d82404299c0a800782447785208e6623e680fc27262124e8bbe4657a726917340b9b078f84325253a8d764e2fa19c80bd80d66167d053639710caf46b38369c0cb88c4f0b5d04004493a2ef912fc04c003c283c7c12748552047f052c8e21a4a988fcc1924155c090e14cd040145dfa145809e089df44df01378a9ec1bb8252c1c000e080a370a610748392d0c674a1305ac89c5849487d39c9885cb87ea83a4072341f7e0ece38630658439481cb0c53c112846bc7234e18c1b841c764262391032be098c098f15350534054b0ac68e2c06ba82960eb688390bbf86db04158200a2efd20f884f0440d030b822a617aa38c8168621ac55da0e6285410e6d077c45430fff82a90ac686eb2376d1b6e06e1039501ca48ec4719449344e6046b41c280e4c072c02ca2470c16fe195a0dbc373a1c3486e10df513b91bad12a10d9304014ab48712908f81056177c86ba435e219c019d40d7b06cb1c4c833801af11b4e0cea06cb15cb85df21ac91acc86700339035ec0d9205e643130c6782429c2b852f053c876d10c6820022ef90adc0adf167d09274657a15100a8a2b1a193e172208008b3e441b85a18395066182002249d088208870b430bbf471b038f80bd48b06182d0bbb4e1321e38d63c1c501c5c0b7a0b8512540923064932b31c271bdf051634890dba1c0f1ad80dfb070880f1c6fbe195e855c03c7048fc251e1b994888a29d80a6a053a036421b290ce00ce7068d8359c0d9c0da706d781ab81adc065c42002249d189e066845dd2174812749ae0020621721190e843a02ba015f083f437591bb68db7037081ca80e5211c30ca9115321f70caf4344a1a310ce006760364036b8a03c249d177c923f094786e65222286c84364a1b291b2c867003390339c19d40689068d8359c1b5e06a4036081a581adc0d4f0ddf86f300bcc86260de906e7849d42ef935ba85550d70019a10c02489a080089274dcf024e935ba8c4f02aa82b1935c01acc02062132435a217223766861e0dcf01001124e893a4d6ea313c0aaa1ae0033426d1c20642ef90bcc892745df218980c6886c8433801a241ace06c206d786e74244c8601030106e7812748b5e44af019a0d6ec17485dd426dc0afc0c06463f9add8d6ea1001124e8bbe462786b600c688bba436421b250d948d9642e9019c00ce40ce7067501a241a3606920697834e81aae0d670367036bc19dc0690069b034fc0d480d660360836681a1c0d460357035b81a9e093a42aa819a135c0040c4db421878166e05e6430005ac8493a2ef9368e1b4345c706d590bc006420bcea18000c740a36022f0256c0b5884f202ce02cd8d8342ef90bcc8c87457f02bac0a6c08fe05af22b1908bc1ae9426e0265c0a58851e0be50bbe463f8179915d66b9a08009b34420c020d8107605a042e422ef91634857c05ab01799190e895f42949af7820022ef936360ac64d90217800c84179d4300018e8146c045e02d62172109e40b36058d267cc105e0a4615350bbe42f322bac0b909af7190f0bbe42af06c4c0bcc8aeb02f9231d90a68321e08008bbe42f0019080c00063a051b014f10b5885c84523a2cd8105e2c6a08009afe420c01070122e855e029c013e8266467cc35f4848a048b041e856322a6908f0291a124e8ac64d74a265c0be48a3f028f06bb108bc095b026e052c85af250ac0b12107a18ec0a9a44cb05f2832703268158c85f244cb8265854d41001117417e016bd0caf4d6c01971222292401b4f0caf46bda35f90ce00ce7036401b54a03c100113ac84e84213010e820644e8413ac93cd02640a9a89d089d68657a305c28e61abd4953235f919ce06d531cd0caf461f95cb8657a67790c48062906278189818bc0bbb42e286a2833c88bd605dd254c10cb886d4433901a381a4c06a206cf01e7935408542053d015040f988efa46431a268d4f03f3cd4ec3c78d3d42efd0f2c0ffe07eda1ee10a321a834643068980f9889bb04efa37b91b6e0e36071f017a9160c0c96182d0caf497390d48200a125111ce0474024887518657a19711b4e86d543380339c0d6c0d7e086a05c885df232bd0c9819e445eb02f6828028670034d01ad817749530432e225680da886d64339033a80d1c0d260351036780d3204f203cf215080fc00401424a2691511ce047404a3812900ed80758428c8693809220751464306898340a1a441d6f0bbf46eb237691b6e0dbf071b01be40bd489be13bf07f8348709bb13bf051902e423218344c049445dfa196134648b9e05cf83f5d1edc8f964c60026ec0bd495e913bf1a2f03d801ce8d11c68a8340a1a2344efa26ec73d412510cb085490a2907c48200215480a6c67a2080284944ab4867c8264e04a54d02813c113be89af0d0786850082a89bf0cfb8f5e84cf813441e8c87ae454b04f885dfa26f8340085ea450d038d930b48db7033701540c5442efd1bdc995946db8323ca9cc1005177e84de04df010550bd48452071b246f0236415480a6c08fe0a5d06090bd5044e09f30bbf43772377d0de28db7036f01b840e4c071c039618e5847f014b912be842809b90bbe42f3230991af686701b0d05d6094b19c617750cda0cc3040148cc8676120a6633a09e0937d13f50e27436f06f8831e01918330c100532b211f602782277d133e085a082b0e364c2d236dc0cdc07260cad0bbe4657a643c31c610d40cdb019711b4e86d44338019c80d9006b40633a2f5c284652720800840145df219941776952c42e2825680aaa19124457811781174192743380337c1b5e040c43342105818fc05fc02f322f58331e0f4f039c03ab81dfe0f5a0797264150f5807a607a3254d80a8411f60cac90d783cf254d80802849445dfa65e832e0857002b883a180ec207ce03ee23f1c0b28870a470ba36dc0dbc06ee06e7192a8200a2efd098204c2078781e481e4e0796427721508cacc100509288bbf42ec0655c3282847404758251c0948076c03b721d610a84195904efa26f80bd48e3746dd038bc0e340baf0b850dee4c0806f98200a1251088c0e9b074fa1ce90a84194a080d23739305086de04df137285dfa15b00aca06564393236dc1bfc0e3608908a1b83fd215083276193347d7862743d8412510cb08b9e05cf83fdc1edc8fd74c6018a485dfa1961325a8c36061b830e8a98c1251309618500252a4c9c08a811b2177c8d8603640319d17ae540e08028494422a012950ddc8dde46efa36dc1b7406de06f7037fc1b760415426f055dc277460810d908670289d0caf461f8319d0d908bbb43380369c2a58865c42aa99038c71843507adc1001177c8c3f0633a1b210d9286ca4338019c819ce0cdf03448346c1a5e0d5706b3836bc1a6c0d870a23a19a108bc08ba02fe013c808189502422702f6827cc5018c71c17a9238660a61af686be46bf219c00ce40ce7036401a380d5806b4068b01b5418ce840045df232bd0cb8944745dd2527117f4627a114c105616ee4dc630a048de21a812a60f4513a126f3040145dfa42000b2c859542f5215e00b081056137c0c8f05830277d0b808dee46db8e2e83110134009e0937d13f70c8f0bd50b060bd512a64c47835ed1afc86c043380339c0cec0cfb068b033acc46c383c56d41985238606450cad0bbf42f5257b5305638da0b5c85ac42148afe824a21961151e054903cd23ed930a01797426f0277d281a286e183c0c1a0bcd0dba1c3f12a6493413988c1c08d68953079e8c300bbe85df22aec25c8868943452345d0ce00672067501b200d3806990b75a13c48e9c1005177e85ea4af6a38d90e388db7036f037b81bf4070a072381c981bee0e5702782277d13ce11c304cf0217c195c859442caa1698169c063e454f89fe836201b2018ce8bd70c41067003620620832c238d90e388db7036f01c981cae11c30330a191832b437393050961b436f013849b942efd0ddc8ddf4be7236dc0dbc0dee038e013c113be84d021f904b9045b060dd0d908670066f81a242730141411af140846d3a1b550ce00ce7035d033982844139811af04562a6f06ee4be7236dc09bc44de191e195a177e86e546e7236dc0dbc0e36037c05fa82f542ef9195e8c674a9622f5c166e05e64a12217f00d6886b54339033a80da806da0a12865c86db836fc0e54072823e106c84338141b85df2299c150c0542029f015001ddc879c47c723de9274204ea44eb226d80990179a177c9408431aa18d11b4e86d44627818980ce0067202f32367c1b3c0bdb064f2194914dc191209a013c21ade06ba2fc306c946cb219c819d406b8035e02e985dd421584afc43500ca485602811062802aa0508824a2115808a807f003e884a583fa03e980fdc87e94993923785bb88df899390ea8200a1bb91bbe8db7036f037b81b76551212dc096f025c040150ce00cef06ad821e82c644b905ddc1878bcf415885ddc28d829041b211b2c8670067501a240d7812e40bbd0bbb45df21ae90d7886700675035ec1b2c05e6460f0187831941448bd341fa508cc3d9a0d7495344338015501a5e0d37027885088a9c06ee860f063585df219a10c002d7a0ac412e44b9086348200a2efd2d7415820ae5210550b8a0db6436e236ed1b7c8db706dd01b781b7e0dee06fd0383c1c4c0721072381c981c1c071207178377c0e1c0e57038b013c113be957608cca267809a009af03040138017ec0609030505d242ecc85b505b70236d11bc845603e89327824a25d4c2ec0173847cd85d743ef412510fb20feb48e184c9c08d88456022a013f00b3004a5456d212d02da416a80ff2062e02ec05ce11f36132702362237908ac5ce60928862e02ec01e182386132702362237908ac0454027e01660094a8ada425a016d00b9216f20cb09731422b011b10ad813274adc0ca7824a219610b3016d00b90232e80cbc0a9f033704c9c15b48ab645bd012d0096417120ce01a1624801a260c5c0c470b85216a82e188a87039f01ec10f88851202a885c4c2d78569e0c5c05d8025b012e011bc8eea45cb85bc88e1818f8653c12510cb096e10b8221cf82dba3a3a0928865847d385b882ddc86650330a2a380a9207b047d321f4513fc851202aa02d9916ec088f07cfa2e582b6e84b81dd50caf4b6905af9177c856209722319d0c688d1645eb8339c1afc179a2d865b5e09288658475d01d950cc293270b0a211b1175c0454094b0caf432e25afd1b5c952d25c90caf4a9906c88493a32bd17340b9b03eb03f7d176e93270ac5a223c23641fb90fd08b7616cd06584332818a00f601986195e865c46d3a19c00d742eee0802849445dfa19610b980b9e05cf817400cc00e9603b481e400faa07e207fd012881976164146f7237bd0df086f94aeca36dc1b7406de06df830ec1b6c06e906fb037f80e0807110717037181bf60724071381ca0082a841604530267c11b6846c42da812d80ad805650567825e813f48ef644f3a59502be4964645eb0584117d605f605bb01714194e884647eba11d82cc41672431202dec2da41001177c8c67431921580183405e646bda1b010ce006760342833ac1234848e4212840c820022ef90d9086ca43380339c19be0d7b0357010310bcc8434060d02bec58dc2efd0c4405a60af6a2119137c051046070303c194e863e4293017110a60243e0c5c05d80af9216f10b92584208028bbf42782277d2aec119944cf826bc09c006080305018241edc841547cb214480aa206dc46dd01ba80e240e2f02da01fd10b6c06290b0f211580fe095e80633a1b210ce00d2f069b95a88236225e8121e1712080286e546e7236dc0dbc0db6037c154485dfa57c82bfc860813bf040145dfa2f3809a010530278210550df086f94aeca22980dbc0dbf05f5837380e50046c42b60cae8200a2efd2bda95f202782277d133e060a020aa16d10db88dba0e25062e06f7a57651b740722188f0bbf48cc817a909e091351c6d0bbe461d818782bb204f044efa55d8233289af027003db917ec0f96428901544ad8410051bdc8def437c236dc1b7406de06db037ec1b9c041544530267ca9dc32bd280c319e08028bbf432c25608082a8db646db837b81c8e072602782277d2332899e02680182423ec8655432f063e85df256412b3415a74338056810c3c05e6497601af91afc8672067381a700d3004f1141d0caf4697834dc1b4e04f1032e218a050741ac80d7406c802d022eed0b1418d6195e8b2f459b8357d0d628670067501b200dac139d18cf0bba4ac5a1ae9165e86701abf0bbe435d235d90ce0067206bd835980bcc861e0b430494432c22298133e04f046f7a55cd1b740a8e02a4837ec4fd427dc50dc13c113be89be2333040146f721be11b6e06de06db01bb81b9c551e0ad8195a082a8db646dda1b811b6e06de037081c981cae0e3b05dfa196123ec91c3064781918195c85ea431e066185dfa19611c5c0e360395017090bd491c30323013400cc284f0431e01be5195c8dbf0e51041549938229823644bd820ac36dc0dbc0dee06dd81c7009e0841544d305ea828022b3c236438d82f5436dc39344c9c23641458145e3d1a195e86ba433814008a4d95178493a32bd0ba44e960cec1a32124e8bbe45dd21748127486894345234590ce006720673836180d9006b406bf0319d21a80bd7059b8309917f416b2177c8caf428c852ac177485d2032e22eed29e08bd7059b853d10ce00d860a81a1550154c0f6f47cba29e8a29453ec177c85e6461321af919360672036c066885df22fe80bf8149c433421ad519d41b6a177c8d6706bd8508c2d64100108028927424a22ef918ce86c84364a1b291b2c867003390339c19d40cdf0344834bc1aae0d6706bd836bc1a6c0d6e06a7824e921a8095a045d0117812bc0ffe420623dbd09e4066842a10105828a405fc07cba179917b405c8457f014d80b588ac642ce0152809f20f5a4a59a1150094a86ee46efa36dc0dbc0dee06dd90d7826f04158200a518413fc841546fd213781b6e0dfe143d0bbe46d3a1b510daa867003390339c0d9006b406bf0319d17ae05e645fd02ee9166e16b2080084014493a2ef9195e862903130313c18bc0b5707b7a2ee90a2c05d2032e2369d0daa8dae43380339c0cec06b20673035f80d1810d402f3224e91ffc85ec045d015080b40840c444781058089c0f5a4a308504020ac2ef918340c1e02f3235ed0d7c8670033901ae80d9006b40a332313ca2c4319d17748b3705dda16202d6436d90db88db706dd037e81bfe09fe45638a1f8338140185df232bd183c4ba20bf819a210fe840210fd09bb02ab0277d281a143a195e8689068d8355c1ace0da7032e21001124e8bbe45dda2ee916bc858802e902fe81274855504afa215857f41001177c8c1a060f017991af686c04338019d819f60ceb023522359105c086608190bba42cf0167018ce85ae49fc06c882aa86688a060bbe85fd05e68493a50211b5c8bba433b012a40d1824ea08008cdf06af8359c08188b2e04270b5a82002249d08b208b626c104de050f2277d226a37fa16b68c6745fd02f5c2f3432bd0c688c4f0cb9092742ef2253c2474287c7b7c32bd1b4e1972164c8596457b8305c0c6892af0d9113db11af06701acf0494420aa36d91b768db7036f037581bbe124309250401424a21c290e188db706df836d80ddc0dda08898415866fa339919d686700673819d80d9006d5036012d88212046a82002337c1b4e040c496c210909cdc10050af0083e02cb224990e188dbf1bb50bbe4657a14e826828670034a01a940d9009d64275218d50c688bde05ff827b80bcc8ac646bf2333c9c3c1c2921aa10560ca48bdb0c410b07082b06ba435e219c019d40d7b06d3836589c4410050e148e1746db81b781b6c06ee06e7042bc20ac24e90cb8868c433b0dae89140400849d240586bf420b8206418a032e414a851b411a91b2e86760d0104004219021b8206416a10b2c8e1f46dd0e1688890415870f24488993c1001086c0431081904ba04bb84a586678ac6886a12d8867381b5432e410051b6c071407170105516f40484058385c186fda36e86f7c165526e62d9a0d74867006bd84a989af4246d19ce343a25221c460df0277e172e097a085512fe835d21af10ce00cea06bd8369c1b2c4b6211ee249a0962124a080284f044efa1344137e10561274844808190bbe46bba1af119ce0cea034b0365809d489d6431aa18d117fe0bde0bcd0680268b04004493a35ed1afc86c043380339c0cec0cfb068b033ac11ac88d742248225895041001177c8cdf06bd8369c25b086ca467381a5813ac84ea426302638081889b70bcd06ba435e219c019d40d7b06d383658254c4b62127488ee091d058216cd131a09290494498c2231c0b040b664388a1c491b6e0dba037283778206c8976025e04a58200a12512610103644bb012f0251204a543772377d1b6e06de070f036ec0b508578082b04014372a1b991b6e0dba06db0387c082a8578045385a88200a4240217e10560802883e0210027fd159c13fa133e13c20c6a8634461f12ec8338033ec46bc119850fc19c01af60da725b10bbe4657a31380c5005e6432e235f919ce1b56124e896e04b7893a8344a34590d1886700673819d80d900d7e06d702ef9195e8635431a230f80bcc86250cb90670034a09d685df21a951a9e92c14338033a8131c0d7b06cb01799189c18d2152c04c5056321a951a9c86700673835ec0d2c12a609d106700d4b09274344834bc127484f2044b027bd08d48d364339067e83380357c1ace0b2e16b706700339034bc1a6c04f213df0bbe460d92558278227790a2c13920ce4359a12748458081912041af706ba490186bc867386d188d609f686738d778274210984eb42a784ff41464278419c01a6e14260b2c8db70e1511c021310cdf4675a19c00cec06c8036011118200a40c024a4337c2064124908608dd646db8dc78200a2efd212a88de46db837391c6c06de02f521bb01c2e05f40249221785934196123860cae432b218f0191c198608008bbe44db013680bcc840c4360219d8675c1b781cae470e08008bbe42062337d19d68670033b033bc0d2806c0043d81799131c275a11ee047c205d0c1f0bcd0dd646eda36dc0dc2072a03948470c0c92195a0928849244932120811ec12961bac124a09d089ef48d60695848304a5852d244c8328c19c036441a850d448670033901b200d7c4446090a05ca09250b77022b08df85bb0119846f42fa82f54100109700ac64352a35390ce00ce7066f81a5809d48867021c040c890f013a10d28869643380339c1af606ca22230400490a844451af686c04338019d80d280ceb241d0400436421b290ce00ce7066f81a580818841809d50c3f08d6908285dfa18b80bd48619471b236dc71fc19c035d419c019d40d7b06cb11118339069c837086e08269013440bd484e1082b0d4f431aa33a86cb436d91b768db7036f01c981cae11c30cad040145dfa47a10bd4842e071b2449824941005177e91d405cb813c122a605ea44d3017e0082a8db646dda36dc0dbc0726072b8470c6574105508a41296114c27ea172e455217f6283a0868043908190bbe4352a1a990ce0067206bd833d81a6c05e64228030f827d4129508c844ae0cb0866e066d86618815871c85dfa17a922f646ee1b6e1b9609288bbf42f5246651c6e871c4463036e80dbc046c46ff8377c08a809f72251113409f506721a6d04d102691195889b0415836f071c824a21b950dcc8db706dd01bb81bf604a5454f09fa85df21a841af60a5a432085e68200a2efd133e04d0020aa17a90dc086e11c770401424a218b80bb009db46f7237bd0df08db706dd01b781b6c0dc70377037f81b8c0de606e70389c22e00415446311798372a36dc71b411b111bc9161422a01158094a85bc424082d7c218410050928862e02ec0229821a2846c446fa108408cc046402de212950b4a0a9e0959049442362144108a80558094b040208a105e643380d7b866fa19c0677c27bd09f08c3f08a11124228f0401424a238d90e388e3b46db81b780dc206e506eb0377c0dc044ee0802849446f721be10df28db7036f036fc1b6c06ee06e703768082a84924493220f8896437b84efc36d91b6e37ba1a6c86720d9306a143380d9f8252a279d0de08dbf0df908f6219704944377037f8094a855814370db71bad0db71bfd0dee4838236dc377426f82f54125109bc08c604efa11b121f68454071b21c711b6e06de06eb0377c09248481094b10db177d06260bcd04014372a373920548db7036f036d81c6c06ec037c043ec0924892644efa1080085c10560bcc8bdb0c650dee13b704e10bd50bbf4617818542f541001177c858e458da43a417fc040c457505e685df217990bfc0651464f214e463bc16e881b42ef919be8ceb4338019d81ab606c8036002c6d0c68863545ff017b82f342ff82f3418d10c6a8626030f05e6820aa13784efc36dc6db42ef90c18060e0bcd049444530211908d888f6023204a58252a12c42364249d195e8b9a177509274657a32d8196e24ea124e8fd607cf093a8200a42d0124c86ec46ed21b781b7e0dce03860237d107e165a0802883e02108237d2134165a092888df446f2115408c412960802909f024921bb11bb486de06df837380e1808de442d85958200a10b010bc08de42caa37390dbc385e177e8616061385ea8200a1b941bac08de4216049286db236ed1b6e06de0372837581bbe049244932125111be88de44ab812c4252c2db8187e18d616ee0aef0b2d0b6f03090b1a8200a2efd20c48db706db01bb81c6c04154838013c1185c06140bd50401424a21be10df286de06df837381bb404924493210b00902046c44ab84a58200a37581bdc049242782276d0c28042e082984158483826fc092489db46ed236fc37cc2efd1b6c86e046db81b841bdc0e3b0278230b82f5410051b6c0df606ff0105513cc04e204630a1b8453811f0124c8bbf46eb2375d1b6e0dba071b037180bd4857a108d0401424a2237911be88c702328229c08aa04154252a36ed0dbc377e177e86e546e7236dc0dbc0e36037c013c113b68606061785ea85dfa1961186c0c3a04fd8f5a8200a12510888044508d90ce71a2d092743d283d5c49d42efd1b6c8dbe4370236dc1b7e06e1070301c081c76051c02f522f9c29441001124e8cdf0344810310fc224ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16001 20096 == neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16001 20096 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121)) (b32 : f 32 = true) (b42 : f 42 = false) (b43 : f 43 = false) (b47 : f 47 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b106 : f 106 = false) (b107 : f 107 = true) (b121 : f 121 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 84, 86, 94, 97, 106, 113, 124, 128, 136, 145, 193, 212, 215, 242] := by
    by_contra hno
    have : (neg 32 ||| pos 42 ||| pos 43 ||| pos 47 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| pos 68 ||| neg 72 ||| neg 96 ||| pos 106 ||| neg 107 ||| pos 121).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 94/2=47 by decide, show 94%2=0 by decide] at ek; simp [b47] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 242/2=121 by decide, show 242%2=0 by decide] at ek; simp [b121] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b47 : CertH5.Sinz.extAssign p w 47 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (47 : Nat) = CertH5.slot 46 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (46, true, false) (by decide)).mp ⟨i, (coord (q i) 46 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b121 : CertH5.Sinz.extAssign p w 121 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (121 : Nat) = CertH5.slot 56 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (56, false, false) (by decide)).mp ⟨i, (coord (q i) 56 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b47 b48 b53 b56 b62 b64 b68 b72 b96 b106 b107 b121
