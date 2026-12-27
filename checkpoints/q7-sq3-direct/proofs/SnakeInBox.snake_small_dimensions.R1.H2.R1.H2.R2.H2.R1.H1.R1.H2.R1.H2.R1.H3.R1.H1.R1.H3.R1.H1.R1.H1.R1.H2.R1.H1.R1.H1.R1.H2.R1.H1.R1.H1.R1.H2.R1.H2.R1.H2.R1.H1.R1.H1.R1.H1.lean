import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 1275125763) (leaf 2348867587)) (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))))) (.fork (.fork (.fork (leaf 2348965891) (leaf 4496449539)) (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741))))) (.fork (.fork (.fork (leaf 1105927) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 92918464454791))))) (.fork (.fork (.fork (leaf 110510650499207) (leaf 92919001325703)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 92919001391241)))) (.fork (.fork (leaf 110511187435657) (leaf 110512261177481)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)))))) (.fork (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 85221614641283) (leaf 1155085)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 95118293082253)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 114908697043081) (leaf 120900256599719085723467916)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629))))) (.fork (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 29138736029701) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 117110136316053) (.fork (leaf 117110136348821) (leaf 122108149311589196837830788)))))) (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863)))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 30238650327047) (.fork (leaf 100615985504407) (leaf 118208171548823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 48929945346069))) (.fork (leaf 48930482233367) (.fork (leaf 48930482233365) (leaf 48929945329673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48930482233353) (leaf 84626873552489231146975240)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 26)) (.fork (leaf 2080612379) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186381) (leaf 121506572230797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 106113677910161) (leaf 123708011454623)) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 29140078338053))) (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274378863047984037892))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412)) (.fork (leaf 125905692598437) (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))) (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 127550160291364786691915910)))) (.fork (.fork (leaf 1384489) (leaf 26940786647049)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)))))) (.fork (.fork (.fork (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)) (.fork (leaf 128105521160329) (.fork (leaf 128154696997159993552978084) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 33538124898341) (leaf 24741897609229))))) (.fork (.fork (.fork (leaf 59926403964965) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238057828838834188) (.fork (leaf 90673421238059478307602444) (leaf 103915460059277))) (.fork (leaf 130303739125901) (.fork (leaf 130304812884133) (leaf 130304812884109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (leaf 34637770743847)) (.fork (leaf 61027123585067) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))))) (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 91277957943849737030778894) (leaf 131404458746027)))) (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 106114751783057)))) (.fork (.fork (leaf 132504104607919) (leaf 106114751766673)) (.fork (leaf 132504104607917) (.fork (leaf 106114751733905) (leaf 132504104607913))))) (.fork (.fork (.fork (leaf 132504104607889) (leaf 92487031319405306755432466)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 29140480991253) (.fork (leaf 64324987412517) (leaf 64324987297813))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)))) (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 65424633159703))))) (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104730989123407757334) (leaf 105015642841239)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 132386453901670706190794902) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 12953559201)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))))) (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 136617030250594996665729156)) (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))))) (.fork (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630151012359) (leaf 98531217821735768159698950)))) (.fork (.fork (leaf 118211393167559) (.fork (leaf 127008023060679) (leaf 127008023109831))) (.fork (leaf 118211393151111) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933166964805)) (.fork (leaf 57730333745223) (.fork (leaf 57730333745221) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 119310502125705) (leaf 137826103698209809360273604)) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))) (.fork (.fork (leaf 51132727140421) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 59928551661581)))))) (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)))) (.fork (.fork (leaf 100344827939109294114897932) (leaf 1695823)) (.fork (leaf 61028331806795) (.fork (leaf 44535523139599) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 1712209)) (.fork (leaf 44535523156041) (.fork (leaf 101553901350691461298454544) (leaf 132506252353743)))) (.fork (.fork (leaf 123709085573265) (leaf 132505178595473)) (.fork (leaf 132506252353737) (.fork (leaf 123709085524113) (leaf 132505178546321))))) (.fork (.fork (.fork (leaf 132506252353681) (leaf 102158438020455122562727954)) (.fork (leaf 140848787191137255437123730) (.fork (leaf 121510330785989) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (leaf 117112149942421)) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 1761367) (leaf 65426780905495)))) (.fork (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 135804250415303) (leaf 119311441649815))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 122609976631447)) (.fork (leaf 135804653068487) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)))) (.fork (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (leaf 142057860602720521998090390) (.fork (leaf 1777753) (leaf 48934106505241))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426767385)) (.fork (leaf 123709622509781) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 119311441666201) (.fork (leaf 123709622493385) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717661) (leaf 143870437670901272314216604)) (.fork (leaf 143871470702081848601313436) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140202699579551) (leaf 123710025212113)) (.fork (leaf 141302345490649) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)))) (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))))) (.fork (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))) (.fork (.fork (leaf 7181492323) (leaf 7718363235)) (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331))))) (.fork (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))) (.fork (leaf 64328745918563) (.fork (leaf 59930162520101) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037671) (.fork (leaf 1908841) (leaf 66527500755017))))) (.fork (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (.fork (leaf 66527500738601) (leaf 57731139051561)))) (.fork (.fork (leaf 66527500509225) (.fork (leaf 136905372803303) (leaf 132506789404873))) (.fork (leaf 132506789404841) (.fork (leaf 136905372803301) (leaf 132506789388489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132506789388457) (leaf 132506789159081)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565)))))) (.fork (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)))) (.fork (.fork (leaf 140203907735783) (leaf 132507192058063)) (.fork (leaf 132507192058031) (.fork (leaf 140203907735759) (leaf 140203907735727))))) (.fork (.fork (.fork (leaf 132507191861423) (leaf 149311710749391465442230446)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 132507192107217)))) (.fork (.fork (leaf 132507192074449) (.fork (leaf 132507191877809) (leaf 132507057660081))) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 2007157) (leaf 68727597867109))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306044981)) (.fork (leaf 68727329300533) (.fork (leaf 112434676543674628493180980) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641074869) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 134705544077493)))))) (.fork (.fork (.fork (.fork (leaf 151125025727869210456785076) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 136905775308983) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 151729562424653919393988790)) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440295513)))) (.fork (.fork (leaf 66528306077785) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775456441)) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833435)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))))) (.fork (.fork (.fork (.fork (leaf 8255266875) (leaf 8255135803)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027)))) (.fork (.fork (leaf 16980598971) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 70926889607261)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 69827243728959) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)))) (.fork (.fork (leaf 140204578889919) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))) (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717))))) (.fork (.fork (.fork (leaf 4210951) (leaf 4260103)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4358437))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4309293)))))) (.fork (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4227377) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4325685) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4243781) (leaf 4211015)))) (.fork (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4342093)))) (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292945) (.fork (leaf 4211027) (leaf 4276563))))) (.fork (.fork (.fork (leaf 4325715) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4260207) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))))) (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4505993)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081)))))) (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4538769)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))) (.fork (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4473257) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4506031)))) (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))))) (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424121)))) (.fork (.fork (leaf 4473273) (leaf 4424125)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4506063) (leaf 4407763)) (.fork (leaf 4440531) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424157) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4424165) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))) (.fork (.fork (leaf 4506097) (.fork (leaf 4555249) (leaf 4424181))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4473335)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))) (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340)))) (.fork (.fork (leaf 11677319179) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825564750))) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 1794059))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138779) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 9663832080) (leaf 9866182672)))) (.fork (.fork (leaf 83572547584016) (leaf 9663963152)) (.fork (leaf 10939924496) (.fork (leaf 92368640737296) (leaf 94567664025616)))))) (.fork (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296)))) (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 113259361976336) (.fork (leaf 116557896908816) (leaf 9664421904))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 131951059927056)))) (.fork (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 10200743955))) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (.fork (leaf 11275493416) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 483347) (leaf 1531923))))) (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286)))))) (.fork (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072))) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (leaf 113259898847256)) (.fork (leaf 116558433779736) (.fork (leaf 10201292824) (leaf 14698086424))))) (.fork (.fork (.fork (leaf 123155503644696) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 131951596797976) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948)))))) (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))) (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 14228414548) (leaf 745507)))) (.fork (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (.fork (leaf 16107044899) (leaf 16107462768)))) (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 94569274638376))))) (.fork (.fork (.fork (leaf 95668786282536) (leaf 98967321215016)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664)))))) (.fork (.fork (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))) (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 11543207980))))) (.fork (.fork (.fork (leaf 12550766636) (leaf 11543273516)) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556)))) (.fork (.fork (leaf 116559775957036) (.fork (leaf 11543470124) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 12550783022)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 113261375242286) (.fork (leaf 116559910174766) (leaf 11677687854))))) (.fork (.fork (.fork (leaf 14698266670) (leaf 123156980039726)) (.fork (leaf 11677818926) (.fork (leaf 131953073193006) (leaf 11677884462)))) (.fork (.fork (leaf 12550832180) (leaf 13087703092)) (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 12080341044)))))) (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 131953475846196)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))) (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))) (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 131954818023496) (.fork (leaf 13422714952) (leaf 16309092424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 116562057658446) (leaf 13825171534)) (.fork (leaf 14698528846) (.fork (leaf 123159127523406) (leaf 13825302606)))) (.fork (.fork (leaf 15772270670) (leaf 131955220676686)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 14227824724))))) (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 131955623329876)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))))) (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 16107044955) (leaf 16107921520)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 16107044971)))) (.fork (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 113))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x27b5a14a00a5210d156b833bd90958400a1b0623ffc9ed685280294843455ae0cef642561002897746e4e94e8ca7825db03ffc9e924f4b27ac039580e5a07320733839bc0e728e77439e01c249e264f2b42c2ccb5a7a493d289e964f5024fdb3c4c97744f319e574f0d27a493d2c9e90852a9e194cf40eab4f2e1dfd4ea81fed4f3d65dd02b3c0ff4072103aa01df81efc07d003f713b983ee43ffc0ffc072603ac83c181f0e07d507f301fe53556cf2b42c2cf1687ff90dac26f50de61ffe0f0765dd072e87ff93c349dec85290327129d10ffc072603ac83c181e0e0f8703e201f541fcc0fe703fe039dd3556cf16422e4ea287ff83b599dc918b69e1a052a02940124494e88e769e194eb50fa30fff278133aa0092204900e0e839580e5a07320733cea583fd03fd80e42075403bf03df80fa007ee039cb27ed8cb2891f9dcb4ee203fc01fe81fec0721039101d500efc0f7e03e801f440fdc073956b8127ed8cb2885703b4213d00b031c0e1ffe4bb8267a13aa09d6a4eb244ef8149894e8ca780e0e8709d9da6cbba07f3cec487ff839580e5a0732073381ce81cee873c0384815980e6acec503963185a316c117273e43ffc97741aab43ff01c980eb20f06078383e1c0f8807d507fb93ad89d443b5a888b0dae1ffe07d665dd0734a75681cb81ccc0738073b4cf987ff92ee81e0e07c403fe4cf887ff83ff9977439ea1cee873c0384ccb5853f83ffc1fae9e12267c214980a420a47253a221389d1c8465045793a40831e08f66705b389c20041001164c420622284e84090da1a900dda05a4483022c980d4a9a8011ed040042d08167011ec844d08a001af008801206169e862647ff839580e5a072e0399039981cce0734073781ce00e740e76073ba1cf01cf407090327133e513be052602908291c09f409f7027b013e094e89c204398a1584384e85662136a177088588e6e67042114008ca08af022c138f1341e8425064f2195583f28c9f032b0313c0c9406080283032dc1a6c06a00349107a50c3a8896430a816409bf42d3d9c588668466b33725193e06540537812a019de0d1e034a834ec0d3841ff08fc85b28200263e80e60ce1f42d0815e4228005a8454b836dc0dd04aaf49ea057082d42313975264e0b047b21ae10d7286a4035301bb41b0c0d9603840169123f40c6f45f782679191e85d612af04004593046302d2410019aee88f705930113408404dec02d221bb51bbc86a406a781b280dca06ea06ff01ab010bc8418041f020fc9b921a6b4c7d01cc1133c8bef02fb0619820022cbc166e4da843520355c0d5c06bc03830120597768435042f21060107c4dc90c7d01cc19b9886f25d6a21a980c700bdf063fa3658181c099e42f884788102c89379af90c4e66d58743a6e0419a1842e8c9f0325032781a3c0d3b040b2299e090416a10c4c98fa039833671133c8c4f0304014180be205f605bd22dec259c99c6464f832dc0cea0d36044b224de5b5c16a10c700bdf9b07040046272351c0d9406f10381031bd0c7042170c7d01cc1104e840045a7a16a10830083e04cf217c40bec11e205bd2205916f609372101a257d09628c9f025481478146e0675069b016c996d68c36242f0c7f610b830380c1a0b7a45cb12db009628519051b92da1193f33ee08404d6326b12351d0d4a8d4e435521a900d4c0d4f06ab01ab80d9006fa038401ae81b1c0e0706f38492e6a1529e8376c3139152e4d25047b21ae10d7286ba46bb235dd0d4806a606a781aa41aac06ae036001b200df407060384037981b1e070526a121684166e0c6f431c1085c2f781ecb421d4b2f82d423139152e05a4458f847e818decd290f65b34bc0e608bef0647a30bc16f48bde02ff210e80b8a261e152e04c40c7d212d43112043a130d19f542821085d0c952baa0904059c02d2247e899f88d4f06e70375c1bcc1c5a4352134541cbe99f5582b217b210bc10010b508c4e454b81ab80d900827421d020f8107e04894d35a1af91afe86a6035481b181c0c0d970637a30bc190e0b7a44cf02f79924c35f8244c19d41a6d2dae99e239ba1ffe4bba07f3933c47ebc3ffc0eb4cbba1caf0fff2663b2ee80ffc072603ac83c181f0e07d507f31337c1dacc36b427a026b88e06ca7442c09aaba66ea4de035ac41811a8e86a546a721a900d4c0d4f06db81ba00dda06be035d0381c73aa8ace26661322847b431390b3808af02d231938244c31391ffe0e56039681cc81cce0e6f039d039dd0e780709265ab32b998b290ae46f3a35580d54787a0e58c643427a026bc8e06ca7442c0c6cfa62d226bc94e88566265321ad50d480d473c3d1e1e46a3a1a951a9c86a8435521a900d4c0d4f0354835580d5c0d8703640367c0daa0daf06db81ba00dda06fa038401ae81b1c0e0706cf0379c98fc8b2602268169108d08b37062722a5c18decaaf42bc814d50c1a15c2189c8a97047b210e898ee8a2e02444af086272295998ce4c710637a1670dc5c313918cc1a484286a307c089c0946023422719115c26da0b508c4e450b831bd0b3c4c5d0647a17f917bc097e5c4105a842fa06e16558c31391cbc89e7261b1295197a8852202920135818cc4bcc4593130ec98888d4746a721a901a9e06ed035d016990b3c23da988413900e6b0a7f18ec22cdc0dda86a4035c12ef047b41ad51adc86a406a7840f8dad41584384e8566039aaa8bc976a852202920135009ac0bfa05fd81cc198368b260226930750d480d47260f21ad90d4c0d5e06bd4bbba14b0400835701af2160c31399814859c059b823d90d708d774352035580e0c07050637a10800c703e8e0c7d3085c398d2f9597d64c05047b222be549416a10d7086b9435d21a900d4c0d4f035a8367c0da40708036703798191ecabb021001844185e09b605bd263e916f64a8f0398a307c089c138a1a8e8d4e43520353c0d6a06ba97b50c4e65ec831bd0b2405a44376a37790d480d4f035c035b897aa23da0e04ba93435201ad40a452ef6189cca5442910149009ac4bcc42c911104637c2d390dda86ee46ef21a900d4c0d4f06a381ae01abc0d7a06b704e40977608f642ce022be549c1136160c13600ad129d25a82253c94e9253c0e452a2f04f3839b996a488f7059301134973e0400462730a39973286a4020f01c0808d08d6e46a781b641bbc0a56631285a482870148008404b9702342116008009140851d05a8462721ad50d6c8d6e46b7a1a900d4c0d4f035481bc40e040d5e06bd038380db20dde035681205858285a4442f32010165e0c8e020c031bd0c7040b2063fa1cc5181c060d05bd22e58842e4b68464f819d41a6c4b6c0258a28de5b5c58f45a7c12c512be851e825f0626468f034ec8406a8530319307fd14cc049c0613904b50962895f61b4a34dd14760a3702ad01944869a8676027304dea574a148095f40420257783139152e04684447811380e62cb2b42d083238091008f6435c21ae51aee86a40353035580d5c06c0036401c181b5c0705021d031bd965e1ecb4f4021394098828be17be0c7f44c3a18342524100196428a2e047b21ae10d7286a403530355c0ddb2bf608008c4e6583a1bb50ddc86a403530351c0d7006ea038103838104e88f64637a1060107e0482028a8164815ee873042b7066a92256283c3d9704004627216910b240c6f4381238190d4806a606ab8375810bc883f952f0c4e435aa35b90d480d4f035c01c081bbc08f642ce464f88e005a484870119011ec86b84352428e8304127d8200329ec14acca95047b21ae10d7286ba46bba1a900d4c0d4f06ab01ad40dda06fa06cb037581a9c0705021012ad10bf8137d02002313908d0888f02270209d0e628418041f020fc133c4a97439822cdc31f499aa4637a19a1142e0c9f0f65a3279339c100108b2046842270209d09b4083e09d904202556a119214742fdc17deea520b42057915bf04004627211a1111e044e0413a1cc50830083f254ba2cbc166e0c6f431c018f8142e05fe4f65a17c43d0091e2133999aa82d2215b057bc22bc0b392a4a950e11a2950e04684e9486b5833423359193e0654069d9080d0d38285323e504004e2d21a901aae06ed042f21691107e056c0244a2bdd34d835fa1b5e86a4035c356387ff81ff10ff085681ced05a847ff929510b7005b902dd02f181c8e0725075701d600f0007c107d301fc00ff887f8473b219380922106b437d21a901a8e4a5807933002820c01daa10ae2efd03b53263c7ddd28c50a543f96252203fd80eaa0efe07bf81f441fbc073964fdac0fd3512848c024746a287ff812440920426f472b01cb40e640e67039a039bc1cee873c073d01c248c86aefd039aa160409e9193692b449ec24fdb27bc93e8c9f8032712870944a877403dc1108078b52884943e874c250c873483a09286439751080880a8e8694330efb07cf910803c8410019402ca134413122c8085927c6080085a86502a297814be053102da02db89410058521a5493882c291e39919d0d9a9164442023a5a16224f8d27e886f2c00a03c6122c8500d27c68bd527ce0edcc00a0ebd0400440f8104088401c4a1fff27ca1dfd23c21e0f23921dde44200f1b05a845bb02dde210d277914ae071a071b83a580e98077507b703e780fb007d9039a2215c92b63b1e08008fff24dda207c08620478023c81c291c2e0e1f0717838d80e4007224392039390e542e2543270357d0d6086b1435201aa41aac06f103810377c1bf410ae1de722c1c1c74c98f042b870d87ff925c092f8c999072b0395c0e5a072e0399039981cce0e6f039c01ce81cee8e7a03848bbf40e6ac99a4f0f2351d1a9c86aa43520353c1aac06ed037d0381c1bce10ae02c2bbcea4c7872c87ff926250e500eb703c281f181f5e07f507fd126387ff411723a24215c0ed8c98a453fc74482168fbfa2272bbf491640fb6038e03bb80f72074d07df01f200e9c085724ad876483fd03fd80e42075403aa81df81efc07d003f701ce510ae495b0ed1101262fa0381d1a9e0d4e24b401d541dfd1a261ffe064e03ff01c980eb2075a078303e1c0faa0fe6073ba215c1dac84f48d9d040047ff82bf891e6c90664a7220980e200f07478701cb90c9d241e1ffe4948073ba215c1dac85818d11040042d42193892668a5e052f838dc0e9807b807cf81f640e68c93a235e87c9842b81604763c23d90d7086a403768c3b03e65248908f00479038521ca85c4a8d5f435821ac50d4806a906ab01bc40e040ddf06fd042b9de75243c1cac0e57039681cc81ccc0e67039c01ce80e780e7a03848bbf40e6a85810396213e80c34440f6ba50c4e6483a18d818dc0eba042b81db10b02e8c6916522de1fec0721039101d500eaa077e077f03df80fa007d103f701ce510ae0768647a240497e6a470d0fb905818cb348ca2477917a884aa1e4691c8864e2473a38dc0e9807b807cf9238439a510801cbc8712919b0fff07ff01f5a1b7c10010b50c8cd452f0297c0a6207d902da02db80f18c00a0763b0d2886cc86ed435201ae011ecc78e44fbc365a21001e54916522f208008fff041301c401dfc8f07478701cb90edc864e2459100281dde842c0ebd442003c803c580f1a8e86500d2efd232f119800e9c0eef8cef0a7f2454a27e80e900ee707bd922a888401e2a63f1110a91428e9703bb03dbc0f9c48a2622c0f97a2100f17a449a102008840e7f074781d4891288857073da160409e8445002102668a21007428200216a18eda8492024a81258125c092f070f01d040ee80efa077d81e040f0c05b505b791e5915fc47fd03bcb20a81dbec84323c7121dc11ecaf510d71487543524799836b01be00e042262462722a5c0ddc8dde46efa1bc10d4c0d4f0354835580da006dc0374837bc0dec0701035801bf01b6c053521a3a31980a180b27052b321580b021d7a0840085703b731f1190949e22060b82ff90c00877142fd22eba4224189509c23c7105d701dc5145e84f175190a9704ef91efd09f409f71e6c109d088be0ef656640c7610ddc8dde43530353c1abc06dc037b014d40bc406004f1111e440ae4844d3e95481d44ef81484148e47bf427d0f35809808439077b2c7610dda86a48fc10c4e63c71200011ec86b8435ca35dd0d4806a606ab0357c0d900daf037681be81b2c06f9038281699779cbc920220b201017fc86450bf50c4e45ef825fc209831be08720a161e6b04c0a14a91f798fd6478e23f7023d908720a16026021b210d9286a4035301c080ddcc5fe0d7086a40376902684ef81484148e47bf427d0409d79ac06ed426021a90087206b8221908f6862722a5c8f7c89df0fa9af36088be0b3623ccb1e700b4c86a40377237790e0406a606a7831bd0db806e9037b02c9c0a6a47bf427d027dc0bc406004f1103bd9089a15ca8c4e1d7a8f1c1f53462722a5c8f3286a4035c01b581b7e0dc6038102a5862fe86ee46efa1bc10d4c06a906ab037bc0df80db623ce031bd0a180a5642c081d791dec8b36022686ec808d08459145f0c4e463302fb8f2fc357c0dda14ad169d476f03b7300280ebc84208f1b0c4e454b831ec2f84239e2144186813ce05dc23c281de50ac436bd0da39ea6862731dcc204e86ed46ef21a901a9e0702037b017880c008bff45f7017e018de877045ef813463b841bf10d520ddf204f20251dbf085723a2075ea3a9a38581c5c0e3f23aa31d5513de1a560ab8319d81a8e8d4e435521a901a9e0d56037d0381c1bce060045ffa17a80be215ec5d811a568ceb44200e234743221001e480eda0f1f03c803c581d0d1d22292e14ab42790789a3a2a41810b0ae75686f284f48bb504ac239ea1d001dcc077c222c077aa39ab1ce5286205810e7d0581042b81d881d9f1c268e60472f43df0215c8e1a1d8a1d4f114608d28626638822c58162e0ea607ef81fd050a48857027a111400fc285620d2b119d8084026df638d210600be2bbc2450c26df453782ad90d088685464f8194419f40d1f8c514708042b8695a386413d230a519d513be4627222c0766875791c1410ae1cfa08b804f48bfb05a847ff91bdd0b72072503fe21fe11cec864e02b40bbf48c583eee08008fff237591b390824075543ad2395d0c9c0568177e919503a7410011ffe081f0208010d008f00479038521c891c9cbf96129e0193808828d5f435821ac50d4806a906ab01bc40e040ddf06fd042b8779c8b0723138e3a82b307358200216a11ffe46bc452f0297c0f700f9f03e8a1f590e6885680248819388d7c464d0f930b0702f0be8c87ff91ac91dfc8f074397215a00922064e177e91850777c3ffc8d208a7f232a03fbc0ff28f7f07ef01ce58d2446a022f1ac0fd0918048e0857223d9339e379a0aca0fc64e022bdb84cb095ee068f21a41505e8c9f0653011481974066134931012522f8e07a342a40491c0e8d4f06a711a210c9c15700e730fff073ba10b43ef43ffc8cb2c65e233f039dd09221aab889d4660233d01cd50accbbf609221aab177e911603ed4c6f0ab8491808bfe251a05ffa55c1109e0d474352a35390d54b1bc035201a981a9e0d5606d7836b81c0e0de71895857b147f41ce18cb43ede1ffe07c4473321ee93556bbf61ffe07f9439ca1f71159ebd761ffe464d07fb839dd092318c20b488a2e2381064e23138395c0e5c0e66039a01ce00e740e7a23211002872f426bc8c60b60f435c21ae91aee86a406a7835580df40de60382842b85ede46310e138455839b4158a311d18510ac24624384f400a38410fff03fe21fe18c4e39da4cb06afe092205688c29050c275d2f6f1143118654cb08d1e43482a0bd193e0ca6065d0198630bcae890802b4c250aa11a613de443f0e630b4f47ff917f516bc0bc6039203abc0f0207c207d381fc41fee8ffa07f7a1ce909b0064e22ff3180113df117657b61faa3468357e80141e4a1ffe45e348092381d1a9e0d4e22f8a1f450c9c1f5a1ffe0ffe43270ff6a2f4a19380e440755077f01ce52ae0400a0f230fff072701d681e0e0e774ab8436b87ff917681ffc07d603fe01fe51ceec36b44d7444ea2e4900280f200f16074301c481e4c078c086881e450f2a076e03ca016045ede28870e022df584d7818680b02453744f7916fd0fa287d803d6b10fd69f42d3d0c4cc54222d2a18040c040c06060381ca40eb8078603fb03fec0ff4873c43da29d504ebe445003f3215888b4c842212c2a2eb9425c9f85702410018b12881e040f811e40e148722439281ca8102e2e25438b2357d0d62c43f17b701a901aac15ee06dd01b940dd406f1037c01c081bf42e531602c56fa2c123a9c1df60fde43f903fb888ba1ce28ac08771621f8bdb82bdc2e5322b7a99611a3c869054a08a0bd193e0ca6040b21148197406610f31904899790b6704fa28816560e032fd0cc4b98842250327c0cac2eb7519d234d81a7ee78a8ab08eba07fb239e90fda87b5621f914e07e7515401cae0739473b01cc5887e2f6e0af72ea7a2a601fe00eaa1a56601b454543ac01d410e8c8582221f8b2fc74fd11751fac85826dd7071803a481dd01efe8f8e073321eb1887e0f7a47bba1609697514bd08f4077403dc03dfd1f0c0f8f02102d24a2920395c0e5c0734039c01ce51cec073c073d01c28881ed836080085a8454b9139514bc0531071b81d301f3e07d143ea01f600fb205b405b701f3189ce8bae132c234790d208692464f832980cac0cba0330819544f9815ee0463a223c608e2d3e4fbd01eb50aaa31d85664109d079b0445f197d81bb50ddc86f0456fa18010be086a4035303558164c0508035c01be00e040d5e06db023d986f0295a5a7c842089010a97224ba2eb80bc0449f2258a1d041df60efe43c101e181e1c4461077b2160863b086ed437721a900d4c06b806df837181c1c0a9602100b67057440779560e02cd8365208164533912f00a8c853621a90babd11ec8b2789750cfe432a1b4282af2babd17ec050c1f47031fd0ee28c0e175bb988a257a3fb8d64d12a90eaa8758075d0eed0857416a1189cc4a14302018140c0c0ff643f6adc32232469594a3441ae0800881f023c81c890e4a072a08572ee8071f41001891e881e040f811e40e448725039543dba245a3a9c1df644511fbd04006237911fd0822075543ac01d705ede30ae166a83a7d5b38ae8a88e88efe43c1094e51b0e86c4477b21a901a9e070206ef2c0a82d423139607ea51b45e743db82d42313916ee06040302818181d740b6707fb21fb548c005821b7d0dc14f7ecb94d587857ba0df4c2720df94452222a9116588b01faa88ae8582888507e0621f8f5e83f881f89887e1ec288a0abac355d1a561738957087ff839380eb40f0703e203f9c1ceec36f4d41444287ff827bc887e3d9e73aa55c20e04919063b105810e02299611a3c869043492327c194c0656065d019840caa15ee4fa3442b43b7300280ebc846602ce134aa072136582ce016993a521bb60b508c4e620f22dd816ee0605030336fa83cab002886830a121ffe061a2201839580e5a072e03990399c0e68073a073ba1cf00e1244054d41a1bb50d480d470210078785d62072c439aa13d00b02b0621cbcc00a86d9059c02d321bb50ddc8dde46efa1a900d4c0d4f03548351c1af60dbf06e301ba80df0070206af01b240d8806f6035801bf0876e43bf21ed2117086d6c00a027a01db80e22079203a101e280eda0f170ac901e350b020420597b05a847ff90f0109240e1e077381dd80f020f0743c3016d416de076e43af2279c0858042002f102ffd0c0085f1045790f053e949bfc79a343780913137986f3040042d42297c0a62078c600503b1d115e2bde080085a8442b90e6914ae0a5f0298014c40e340e9603ba83db81f3c0fa703ec03b1d86a404f407cb21080085a07c942c081588450c0af742280a0bc4cb07006080085a8462723ffc152e0a960ab821248092a092e070f039fc1dce0776077d01e041e0e878603af294e50bc204f405d7010801dde858116ce0ae880ef29f4a42b022fb817ecf23a85083afa189c8a970ce68145418de844142fd021dd17be2ffa1ffe0f2761b590c5614243ffc80143c9e0c4c8d3b03511fe098ec07cc8376a1bb91bbc8ddf435201a981a9e06a9037501c080dd206f6037e10d5808581f2614fe05e205ffb0d4430042cec55f431390f98be9d1f488c6f8234a32fc0cc86a360f988b26166443428627231bd3cbc86460aba8a5682268adf82d4231391ffe43154302018140c6c0c6e039503ae816ce05b607ff239e984da864e053f816140fdac32c49bc906289bc8169913ce2f2008302351d1a9c86a406a781ab81abe0daf037a81be80e0006ba0312023d90bc431a0424401801792e295a1ffe430d423c011e40e148e4e5712a193960943ffc8612864e03ad1e1287ff90bfc85f8874903e2239990b0a14970a55a13c43d643a9c0e709379355d0fff2144839581cae072d03990399c1cde073a073ba1cf00e12369f45d7039b9161e42e75ae921bb50d480b36396b42c0072fad7490dda86ee46ef2377d0d4806a606a781aa40d7006f806af035e81adc06fc04f381080858e2f20047b21670115e04685af2a71690bd419cd028a82ff944e017ea089a0b262160a291c08d08458243b0a9744d135d24376a1a90080085a846a381ae00dca06ea0378837f80e0410a01ae921bb91bbe86a60354838380df842a1047b21670115e08274e2d220fc339a0a270d35a174430cc1001189c8a1605930e7d8260a08274637a20fc083c0b3734d7137d08d106b546b721a901a9e06b80381037798bfc10011aae06b5042f2107823443ffc0b0a42855924075a9cea906087ff83b591d9e0762076381db00e1a073e03962193884da8568053f8da7d37fe3a210ecd0d5f435821a900d520ddf62f304900248872c87ff909941dac876c03b221cb10c9c056672d10fff212e839dd1cf407354327015980b10d27e1ffe1aab212c810b03ef4193822dc042c07dfb22387ff83fbc0ff287fa07fb01c840e44075403aa81df81efc0f7f03e801f440fdc0fde039ca1da1123e18492058a1584159e056503ee23f19830c05dc06272611483bc89df02908291c09f007b16072a1fa5084010604220011981a8e86a546a721a900d4c0d4f036001b201b5e06f4037d01af80d740e07047b212250b400c6f431c1083d0cd08c9f064f034781a76420354298299a090416a131f417bc03d4a1e79328809875d4c2171416f605fe42f898e38313234781a7641fb0c650b4f42d48299829781516169e9191259d0626464f219410ca48655464f81944194c0656069b019e01a7c069203192a14c0a2054220c4c9a0f464f21949193e0ca6033a834d81a7c06325429c0eda0df21480084010604352a35390d4c0d4f035f01ae81c0e08f642410279c328a06264627231bd0c700a17028501e790f6297bc582b27a010cd08bd717978327c0c648be6259d062646272279c0840106046a3a3539831806a406a781ea50d6a0daf035d0381c09a20a1e0253063e95e5e0a56447b219a119aca8530241028b8121c07e9464f8195018de84684227032780ce20cef068f01a700c70088f03d8a18c92398150845f309f8840b41ae91a9e0d4e24610d4746a721a901a9e0daf035d186f847b8279c0840106042200351d0d4a8d4e435421aa90d4806a606a781aa41aac06b5035e0367c1b5e0d9603840381c1b3c0de720a201ec50bb8046945a7a16a13422c14642908291c119c0481608602c7c0fd2c0e10c9c21e7933b806400cf0066950f528bde0c448267916f484a505cb0175812be8c8f449b81270165e081642d9266550d20887a22d719752070879e827c0142408980a564240a1770189c98450234304cc136c40674a2a012d818de99dc028b07a986272145013ae145418df061d44e704de85a7a257d096284a9051b816c90c1211f1430ea1a51139c0654067704de85a7a18990cd28cd6466ba19440ca80656069381a7019fe05454537829b8102c85b2449b818240b84937c0c3b0b4f464f219410ca48655464f81944194c06560334033e81a4c0d36033c019841a7c0692080aaa14c143e40f045330daa00b64895f430a81875137413a6169e854548f8984d8304014180c3a89be44dfa1854139c04ad244d1a114d07a327937626c7e08d284d2028201264818a17bc4f40278f45e5e355c0334219a50cd48cd6450f0405550a60c9f0328832980ca8043e0677833780cf4069c205ea2419d994683d084a0c9e464f832dc0cd00675044b40b78313266452a10086e0319217b0b03c134809322f0644af218248ebc3079f9e4c0fd175c09e70210102ac08581f7214fe40770c229027911ee3002427c011300a124069421c841812cfa351e5e400a970830221381a8e86a546a721aa10d5486a403530353c0d520d5603570357c0d6a06ec037d01c181b760dd6035d0381c1b9e0de708db823d9115e046858d0301e5089c050802ca815a873ec2bea33fe994e3287140e203a227dd785500ad15fc07e96030101b85ea24dde11ee044d1801213e00a121377435201ad408d09060422c81aa144bc86a97e774048450b011340872106042d422a5c1a8e86a546a7264e10d4806a606a782fb8167c06f5037d0371c0dc20bfe454b02f78221a157a0b508a9709bba1a900d9006fa0830221380d4a8d4e4bde81a981a9e06be06e381ae81b1c06e1047b22a58167e08af0dd902af9091284b502e90148024542dea342284f80c2284ddd0d480d5f035a81bb00df40706200f879703cf43139152e0508052b3003408d0844c022704181109c059506a725ef4260a0d4f035d0381c7eb423da115e3f610f0f87a982d4231391ffe045c04f30fe510a540a460292814a07f2c3fc907f781fe00ff287fa07fb01c840ea8075503bf03bf81efc0f7f03e801f440fdc0fde039ca1230091c08f6435c21ae50d748d7646bba1a900d4c0d4f0354835580d9006fa0384037981b1e07051fa08c0fd175c101d03ee210980b023a6407e32ff297f980c6f45ef8b7345ff42fb8167c557a3d6c1e7a1ffe04910246824781cac0e57039681cb80e640e66073381cd01cde0738039d039d81cee873c073d01c2411ec86b8435ca1ae91aee86a403530353c1aac06ed037d01c201bcc07051fd1a1598384ebf3d0e6b0c4e5cd401cd5084c3a64073721cd90b040b3605a32164818de8bee2abd070a42488722820023ffc7ee8881f0208010c408f0047903852385c1c3e0e2f071b01c800e4487240392839390e52072a129e0b5045c4a864e1b4fa357d175c06a403788e6a01c7484267e610fff1faaa2038101e0709470b038781c5c071a071f81c851c8e07264394013600c9c05681b2b2d909facc17e017fc844145ef812f80872188111ed0a2e18df3f571ce5071c853f8e88438f43ffc7e460fef03fc01fe50ff40ff603aa01d540efc0efe07bf03dfc0fa007d103f703f780e72ad701f9d22b3c0aca07dc47e321099d324165063fc36784db410807e6207dc5f9a84049f994381d1a9e0d4e2b253967607f05dc02c082d3d74c82e5316ce06cfd14ce2c32464f83278197e0cf7069dac39862723ffc7dd2858902c6016340b1c0b1e03a903a9c0ef80efb07bd81f381f3e07f103f903f9d0fec0fee039c219380ad01aae4376a1bb90d4806a606a3837180dd406f103748fbfd084c15921f6f2d330ac903edd0b5085811ae70177074c83b9a03f121fa10f609bb203d4278cc118e88c64447811400ae08af7460f99e48200216a11ffe3e86452b8297814be053102de03a580e98077507b701ee01f3c0fa703ea01f590fb007d9020702db80e68864e02b40136008403ecb5f6282c1c3e4cfb100f98b1d846ef2353c0d58217e74c8b4fa7d188bae03e62d584189cb1d8566401bb50ddc8ddf435201a980d520d6706bd81b080d9406ea0381035981c1c06b01f4d02ff97d3a0c6f459b82bd915ee861103220186008a008b75d4581e9131f48a1e02533b308627216480c782b7a189c8bf61f48831bd0b243e8e056fa227d08fc1106189c8b3706438af6828503079d93415250dbc8dbe43520353c1bbcc5e6189c8fff1e7b227e80a0005010281028181d1e0749077301dd01ede07be03e103e180f888f8e07c7811d408ec0634031a839995aca064e02b40f9a50b043dea1ef4bd3042f8810807cc48bae1cb3bd3b82d42f6c57c122e2c42ee034791a3e8690434921ee9193e06510653019580d0406720336819542b24842806a3a1a950d5486a40353035580d6406c003640369c1b5e06de037401bb41bdc06fa035a036181b2c06d206eb01be41bce145045a7216990c008b1f02f50f6d41eeebe0e44db86739113e3e1205bd289bd09480ba702ea017d844ca04b60260215251e8e89de44b3810d40a6404d1022802a9d0aa8b1214557011280990894e102d05a842e302e385e1015260f58bd45427a817d812ae13327a6c85a85ef183d1d0bf005f607bbaf7c80f74959246a3a1aa9729806a406ab016990dbc06fa03800379c0c008b7a42e335c38234aafb1176e0d1e468fa1a410d248c9f0328832980cac0cba032c819840caaede6098804d11ee881ee957d88d1e468fa1a41193e06510653019a00ce4066d050f01298095c91b4131f05a84ac9210a01a8e86a5435521a900d4c0d5606d781bb40df40700035a037580df20de70a2822d390c0089ee045b8f6d40bf49ae402ea0311915ae2bea0b5085f505bd22f79799cf4ed2b24842806a3a1a950d5486a40353035581abe06c806cf8369c1b5e06de037681be80d6806d206eb01be41bce145045a7216990c008b1f0597817a87b0884f903d62f61509a218fa450f012980cd08c9f0336019c4131e8967425b2f3389550f4782d42f5941e8e92aa02fc017d80f588b7a45ef01718171e079844e3a134833eaa23b0f2e2d774111e06684334a1185193e0651045381148197e066c069d8331c19bcc1b60b5084c40268878cc3c7a27cc1ea2a26dc7734b4d10ce72ba241eee85fa4d720175044ca044142a4a2779086a053202280118508921023421f014447a5684864bfd242cc332416a10f5884f5045b8ba240bf49ae402ea02be915ac15260f7485811d3203ddd0bf0f4c60f58af35427c81c0530d0514237363d1e15cc3d095cb382ffd50501bea0a223d0e1e90a34790d248c9f032b032b80caa324c102d04694235014447a1c3d1a449b8463d92642059193c865043292327c0ca20ca614e9a55850ce4066d02ab2b0a8225022ec102c84865926865083dd210987a008bae02c08e9906b9c2cfc1cd3ac1f85ffa1be90df886a4035481ae01bbe05a6459b0e990f30c10010b508fff1de621248092a04960497024bc1cfe0741077381dd81df4078103c103c1d0f0c0f0e0206816d416de072e56b1019380ad004201e6ca160877b4f34077b437b979a837be0d9086c9435201a980ddcc5e678101dc2189c8a9718ec21bb50ddc8dde46efa1bc10d4806a606a781aa41aac06ca06df837180df0070206af01b240da00def070701ab00da806b0037e036d8152c3c3045d70f221096c3c9203b821344792c0bfe45ef831bd792e04c0421c8673414ac99984308818840c3004fc4c7d226dc0cd08c9f0673833bc09b2ed2212fe11060be20a1e02530c494c7d4313979188bf605f781305142e31be189c8bfe4266a2f7cc3cc3b7d09a43c6c0f2fa2ff9378a063802f50788878de07795e3b81dc1254404cd43b8a1484270c189933eabc53433422f98193eaafa185c09ee0c490b3602af214f042fc31390be20bf61e2526f603c7627cc1e2a22fb83ea68c6f45930143018fe8c1e03b8a5ef10cd0866a464f832981a76067a1429bb3283bca67d5143c04a603342327c0ce204ca421f0a11c220c1899189c877045f7831bd0c7019f54334219a919ac8c9f065301950197e0d3b033d01a704f98063242880309c50a6061d451fa3038140eec9a189c860045ffa17a80be23c015e0981dc117de0c6f431f018f017be0edf42690f0540ee28504024c84a895c588d1e43482327c194c066e033692988270a148426643139152e04c402688f020358e1e2202f823b7d18cc35dd77d13bf81716063e90cd08c9f0336019c5deac31396b9c3bf245ef831bd17de07704f0fab8b11a3e86904328832980ce4066d77ab0c4e454b86b1c3c4405f0476fa319809a43be442620d3440bf48771577f1f538f2e2b8b10bb00d1e43482a0bd193e0ca60453811480cdc066d17820a0f0096825da189c84b605ef8259c18de8bef1dbe077083002c8c05ffc10011ffe3b8e4221011100e800748074b83a981d5e075803ad21d701d740e574327015a009b0369f4fb60eecd084c074e5cd42ee803a8416a10ea0acc81dd0040740e9cba64074fa2cd80b4c86ed46efa1a900d5207021c9721bf016cc05c43ebd06f146f321a901a9e06ed0703ac0a9ae70cbc8731008c653b2a6cfd193e08360334012c112be851e72c50fff1d54039580e5a07320733839bc0e740e76073ba1cf01cf4064e02100ecb5175c3b2f1dbbbb2e826882878094c263e341c854274fd05661b2b2db78133e052202920149809a804d603982397d5c588bb6068f2347d0d208691464f81944194c0654065d019a00cf20699069b019e00cc20d3e033a09f3050a60e6e58ec21bb50ddc86a4035301b300da2070203680ecc80e6284d91da3230dc143c04a609d305a8462722319118e845004478ece00c3c8611180aa3078183e0c6f48ca3ad78607030595e4885ec050781261a61c18990a08eb722326275a160e2a2f0e6b3af4192986b94764a85660e13ae99039ac164863fcdb78762e07355d32016047598899f026a013580e608e5f4dec079f90802b5e614fe39a844cf8135009ac0730472fa78cc37b01e3b13e602878094c18fa4f0fa19a10cd2866a59a72327c0ca20ca6024d021b819ce0cef069d833780cf404d91429813a165f28452050710359d6d01cd50acc062645838db787350899f026a013580e608e5f428205ef137b006684335278ec193e0ca613e6034ec0cf428531a68a5ff051fc29fc75943a6475990c4e43810383cd31431390de28de643520353c0dda0e0709d705a48e1381605ba1c267c09a804d603982397d0a0817bc424c86f600cd0866a4f1d8327c194c27cc033201a340cf40626450f0129837368a3f5b5b22bfc089408bb1d4da20595d86843c0cf1019040b30121a1ffe3a624d55a7074384e8568021301ff80eb20f0607c381f541feee99211762ec642543a97825209878234a11247510239a096a130a0e0487054352035580dda0d770f7e05a482621e808244a267908b4255e197e8660464f819440cd0067802582257d0a3204dc09d13a7642350114860b2844a08eb8205910f4107608d2abec4543034790d208692464f832980cac0cae03308195411cc84491890a229c102c8436649905dc02c0ac7287ff8e8d92024864e03812381d0e0a87fe07ff01d641e0c0f8703ea83f981fee07fc03520353c1aac06ed06a7035dc74848afe02d102c1c1ffe07de42130177058e41c950fcb0fff0ac901f79084c05dc02c08b5f011ecac7203f2a2cd826ec2d1e729639e91cf1a2bf874508fbf43f6a56491a8e8d4e43520353c0dda06ba6dc70fff1cf701f791f7604d81cefa1f69080085a85b6f0e75463b0acc81c0b81bb50ddc8dde46efa1a900d4c0d4f035481ae00dca06ea038101b701bde0e0e037b01ac00df839fc0220a209d27c036cc047b2ae0408fc057245c38788844e0178a189c8b2602c9031bd207c19cd38ab05a846272174416f49b9205c3031bd190e2ffa1ffe39ea43fe21361b75ce754ac943ffc0f000f0643c283bb909b0e5a20840e77a169e86264c3732e5826c39cc87ff8e715175c39d9426c396587ff8e724509639d372cb0d475b6e0d4e9ce621f181f5e07f507fd011a55124b8b26d3e8fbb5cd7959287ff83ab80eb28eb76d3f3966426c0e6fd0e9a8eae075bb9689cdda3e981f5e39680f9139b7430083fec72d03efa730c39b003dc83ed81f741b3f59b839a79cccb96d86a3a1aa90d480d56037d0379c20d6101d6d3f04694f0e8e57537ee08c64463a798c08a409cf020b0239909628cbf428f1bdd82d4231390c0a0606021401001104e8d4746a721a901a9e06ed035d02c1c6df40b4e4f7e07ed82250cbc8463c106072f239805cbf21f181ff4e5da0f720fba72ed397c43e0b96882002e5d9178ce5a60fe007f51cb40fb682540e5ad0cd08cd6464f81950197e065e13e62cd69cb422c1db75c12c11476b3f22462da7e6d3e974e203b0fff07ff01ff072a01f7a65e427654463a327c13764606169e9e1d0dfb812c112be88c7428f01058102c8c9e48f42327c0b804606160e0fff1ca60c7607ebca0a0376c3ffc14fe04261c962267c09aa09a7026c01ff81ffc0759078303e1c0faa0fe607fb81ff00f408f5642c0817703c661eb50dec078ec4f982e97168c255c8f3f416a125fe67ae169e8fff1c7521028124c0927073f01dc81dee0eff03c003c190f0807850202816b86d3e8bae04afa19a119ac8cd7464f819500cac0cbf067b834ec0cbc069c067f89f300b0208c744632223c08a00455142987f655cf4862043088303871dc8536053ba1588151e853203bd21608599031d842b921bb5164c0592035201b940dd4103e34d7368742b101de170f01dea169eb6d55c5fa14b00a5a074a03db01f340fa40fa607d703ebc100e0b571b4222eb80b020546467d233ed19fc8cff464f819440ca80656065f834ec199c065e034e0335c4f9808c744632b9dd096c28530feca1881718009cf12bf09bb09430b4f43132e2bd0c02060206030301c0c5a062e062f03ad81ff6369f45d701604702eb812169e86265c1f22f18178e05e5062f818c00eac0ffa02d5016b00c52369f45d702b98702e05811c46ae23c70f495fe166fa3f1d5d0a865e459b0a7b80ca829c4066b05fe83d5433e9372e33fa70e8387a467d233ed19fc8c9f032881950193c0cbf06830345c0cbc081653e60299c3cc608c742c8ac6f854721589c29c1608166c29ee1583b1d89c230e14d0aaa05621392a69cc096c07ea42c10c7610dda86ee435201a980d700d7a1c2a82059193c8652464f832980ccc0668034c819844f9808c75b5301284182cb1ba14ce1e6370990fc75742a2cd853dc2b0702d3216083f546c9519f6865106830345c0b2215421974865e464f81950193c0cf7067f0671cd2f411a5702c888604438237811be0eae075b820180808369f45d70e09115fe0462465d232f9193e0656069d834e821302d0d5429814e05da01882169e8581147fa11890aaa0cba465f2b435193e0656067b834ec1a747f6e0b08db820bb8046943132ddb508e404fe04ff01f040f8c08d70236831580c5805811bcd2df2c6fe28a671bffa327c19de0455030b04ea865d019a019f40d3602a32dfd409628416119d22b9c231428ec0a3c08c645738c3f840b232790ca08652432aa327c0ca20ca6032b0196819740cfa0341034581a6c068e033081a040d2436bd02a5016686fae8a660884214e081542d3d0a8c9f81029c010e02060b7ce42df01644553c30f90c408ae7574b0401022a014e46f548a661bd98dee1193e0cb7065d019a01a6c10fa4231228f8147608974310226ec258c34380d12068d02b4816682bac158835b215fe4815233e90c280c9f068701a24d00c2d3d229c917c08bb033e919fc8c9f032a0197821f48a3e051d81881096084b142e032f898fc010016d6e0f7642b108a1836409c36067d233f919fe8c9f032a019580d08068d068f0197819ae05990daf83d196eec8401134eadddd0dda86a406a3835ec104eab8142ce011680a2a122663b01ef2102c8a6f0da702d3d32fa8abb425502e5c48ae12c208d286265bab21628162c0b1703f801fd408d8046e03150315c6d3e858114f1a12d86eb207e156be82b99bac41588e0d41f85166ca81e6e7c8afe1698816a1189cad7c1ba1a2f380bd2106b437d237d90d4806a6035c01b2411ecad32450b1a579b86ab7d514ce05621b8f0a8f8200216a1189cb6f25b8d8dc910b3805a64376a1bb90d4806a606a381b940dd406f1038103838104e845a041f82bed15ee860502b52db31b4fcdadc6e3a8fce42b101604364a9857366505810e022dc18835a1be90df88dfa435201aa41aac06b806ef81ac4169c85a64220a23fc925cdbb56fac1ae50d4c0dd6020024451083c083f4e550a970376a1bb90d4806a6035c01b700dd208f64593014d456f4239c0b3805a64376a1a900dd4057c44871c5582c08dbb46dd62df55b5b8fce82b10adb8ce8441ad1fac86fa437e21a900d5206b806ef82d390b4c8b262497369f485021bc51bcc86a406a781bb40d740e0702d328988925c3ffc0ffc075907c381f541fcc0ff703fe06a09b5e410010b508c4e44738167008b41c55441f81480339a1a6b4637a17440b241b9216f5056230af058102ee03ffc6d6e1c040fcb0b365583046944afa19a119ac8c9f032a03278197e065e13e60c16508c2846a045391cd85330299c8ebc223c5d8c8482047b22c98142c0439090336841b2b21c381c3e07400396a1244500c0eee44f38da4915fc05816d15368b48b783aed084c2e7a58eb0c7f43bd4da2464463aee08b804266d0b095f48b40a8e9b222e7a85a7a14b00a5a052e038c838d80e940e9703db01f341cce8491140301f2113ce05dc1b388d95d0b02d9ba15fc366e02c28ec68234a1170084c30ae02a321f2919f48cfb467f21588193e0651032a032fc0d080d06032f09f30416408c74473211f011f4154629563b1a08d2b6404203010c408e00709470b039181c9e0491140301c716c8409e71b21a16040bb8364158eb31f78a55870c82c1071e96bd0e2685a7a18996c38860206030301c0c5a062e062f01ca41d6c075c039e21244500c0fbe5b13a2bf8509609e71b150161476bc1170084c05845c09361d422e02798084c058114258c2b85c08b1b518ec07ec99118ed79a30839581cae0732073781ce80e1409e71b058397d5e9831d61b06a1234123c23da35cad74a0b0a1cb2096c04d21ae3a12286ba28afe0a560d7740e588e6e454b8d27c0e6aaa2f18ec2b3200dda86ee46efa1a900d4c06a9035c035781af406dc06f781bf00c0085ea0f110d6dc084035e01af2811a10ae488af3df9044e022681cc511ec848260ad05a8454b82e3829ac9f3108c0045e045f032fd62420c9f1716019a00962849a44a331d81cdd35c61ae2ad2814f9886614653019480d2027f3171633709ade0e6e858381cd56b7ed702171c0c4642bd05499517b46f839aab87920e0683e696e8afe1a7d852b00840d6ce148e2f204593011351344d6000e6a858103962d64c63b086ed43772377d0d4806a6035481b300de20702036081b401bde06fc030022ffd0bd42e0f0f11057b00e60b4d10398a1138138c8468422c89b683132291c5e4084f8151782c980e6299f545a724eb50cd0ae6803200327c0e6c8d3b0f40218c90bd8d34614fe3561030022ffd0bd434a05aa6a1484148e31d84376a1bb90d4806a6035c01b300de20702036081b401bde15ec1707878880e60b4d10398abc91113c08f642ce1c5a837d21bf10d4806a906efae9b868f21a410d248c9f0653019580cd0066e033681954095c84a60254012d05066205a500a327618ec21bb50ddc8dde46efa1bc10d4806a606a781aa41aac06b806bd81b300da206ea037881be00e0406c10368037bc1b7c06fc06db0180117fe85ea0f110b83c2bd807304d720d3440e62b50f468f21a41193e0ca60663019b80cc2066d069f0d4585e4889c6429001424136c88f6445b1b1482002223c113c0827447b210600904c1b60800ae2c0dec088ec36be9e3b0334acd390ca2049a043703378104e897a420f020fc140e0afa42a4a15b5780c1001148c0525052701234123c08f6435c21ae50d748d77435201a981a9e0d5603600367c1bdc06fa036901be41a9c06ce06f301c140c008bff48ab057b00bd41e22039826b9008402e0f1a6881cc509c289b64413a1078107cbc26093205041a618b8b00962b0564334219a90a220c9f0653034ec0cf42853147f0d1e43482327c194c06680337019e41a7c04ae425d2a14c098a28fe6900aa2f1716217600e6a8d1e434922c38193e0656065d019b80caa04201a50a29380920347f039621cc5118cb2ce118f349c039624929272088e7271d04004463a223c608e073158ec21bb50ddc8ddf435201a980d520d47036601b040da00def037e018010bd41e220af9020595e08086e04bd2b83c140ebc92084079720a4a04900246824780e5888f64463a1ae1111e06a403600367c1bdc06fa03002788977fc1cd540c09ee342468247811ec86b8435d235dd0d480d4f06ab01be81bccbc860800849119238c8b508840444022281118111c0748075303abc08e8324b422e027983ed8340a53f9a1084193c8652432aa327c194c06560663019a00cdc0679034c834d80cc2066d069f01a484f982853171606c9908d2b2e3045f81d411d0eacc802690d06812bcb424051fad0a811cca1ba426284b48313228980a220632425a017b025d41899189c8504050781d190c64b2fb0320031bd5ea21c0a0c4c84991782224d868228a0f060b018c90c24187608d28a3f5990ad030143e239a10de059011f70626596501d196780ae2c468f2347d0d20869143492327c0ca20ca6032a01958195c0cb7065d033180cdc06790350019e00cc2066d069f019d00caa27cc1429813646786b2e3030e030dc0ea08e8756640134865f633d2040b2cc75141c086f051facf640c64859050470c4e43200144818de84b403812cb344bbc11a50934086e19e50c485089008e6450f84ea845d820bd0a640adf582ca2c7c141c23ee08d2a82f5436279685a7acd80615c0e9f59b80cde4671a875059c30cea119748cbb465f2327c0ca20656068f034ec199c0d3a142987f650c4085c058d908c64463ace71193e0c9e040b2adb8106c074e42582cb8009a43a1e08d28cb7044ba11a837fa074e59c802059106c32e0167126858743cad09342c32e01d0f075059c3012c509a40e874e020cb803a7419a119ac8c9f032a032780cbc081655b7055c80e9cb2e00743a1349822c70100e9cb3720f0e812c509a432e11d0f04160dfb88c785a7a28f8147627cc575ba32fd0cc28c9f0653019a01a6c06900258a12c1187e85c03da10581197181d411d0eacc80269088ec65f6335153e6232fd44a28c9f024d019a0258ccc6444a2327545a7a19a10cd2866a466b2327c0ca20ca6032a032780cd80680068f01a541a76065c066f033d81a0c069a0350819e80d0c069c040b2a14c663a8a0e0437828fd65f28936197c016c90a68332142c8017b05046a82644bba30d814ec04b442630b9f8313218c9182c06420c3b046944732225c08a211860c4c8c4e424d021b8096286684334a19a9193e06510653034ec19bc067a14298cbe5140e0a0f03192190018de8702435201b001b3e0dee037d018013c442e0f138f0592060f0570997a8a3f85a7a32781a3c88ce0c4c91d34bfe097a85a7a189919748cbe464f819581a3c0d3b069d0a14c30dc1fd94310218c90c2442d20b02074e43a8216a163ac2c0a4381238191c0e86a403530353c0df40dd606f30180117fe8bde05bd229e8174e9c9a1176c11e0d4805ea037d06008234aca9d5c588bb6068f2347d0d208692464f81944194c0656065d019d40cf00661032a89f450c380c3719578c4850894044908eb82399143e275a08d284520453822ec11cc88164282824dc4dfcca0c650e328d44538ca843c3aca1208bc075056640c9d50cd08669464f81944193c0cbf06578331c102cb059421b01414649888fb429902c7c56fc11854f988cbf43a82327c0cd0c9d60cbc8654066b0c9d43a84112808920750593aa19a13c3a8c9f02c0822f81176326503a723a7d5cd0ba260b5099f50c7d03a1d0e88b1d6160521c091c0e86a406a781be81bcc060045ffa2f7890c411a5193c0658065f81990102c88e64254021e8143e041d4243214d8165e05a6457ba1bb50d481baa0b000455174a8b8b061349bf7369706510ccb0937105f073e4fbcb248825a89869911146b9712a357d0d6086b1572c0a1080d4806a906ab0389d0e040ddf06fd013480c008bff591822c1c1c74b23202c2870d822e02799807c3139169c90570b4d28061910a2bf8644e89e602c0b1f49912ac88c73dcc88c13cec87613ce52ae09e252ae6430321a04f3879880ec20769076731b0873da279cf31411a5169e845c04f30c7d1084c30ae1901a2218110e0756074f211890ac40cba432f2327c0ca80d1e067f0afb0c284c7f163fe0f3e4269300f98eb01fa90b04c7de63e0b1f558eb0c7dd0b041ef20b4c859c61772e7c1e5f07b903a683ed81f74c6c208d2862658d821628162c0b170236011b80c540c5718ee03b3929568588057f03ed90bb831dd58de106098b70f3a822e0c7450b0228061f6d05a642ce30ec8376a377d0d4806a9037e2f9987ff8c6e9096c31bc0ac903ed9615c07e142b10706957d88bb7068f2327c0cb40682034b017b40aa08aa64533843886a3ab7258b043ce909a4280607db217710d44377d0d5206fc03002c3fc5ffcc5c50df486fc46fd21a900d520d5606a381ae00e040ddf03588c62d08b830ae18cf3179854b8239cc17c2bf80840159218cc2aded618ec11a08d2b046586387bed57d888f643482a0bd11ee0ca603308239908a29b7e084010600ac901d9162f4b17f457f0c60911ceb89e56f60ebf42693133862722d390b4c8b3b059d102598bb816990b38b60215fc317355bda239d8b143afd09a4c5520c008bff4f31316d8269202598968c54511ce315302100c3f115fc315a58b0056480ec885dc0ef09df886a721aa91a9e0d5607038379d79bc3afd09a431544ac92351d0d48c4ae62661d92554aaa115ea331465738817e0542230db4ac901d811d7e8afe03b221345899cc4c8613eb14249c71592985d8c4d90ddc8ddf435301aa40db806e906f781ac03c4430f00ecd0b4e447f859f56c041771012c2bf80840280603b22c2ed7de41080500cc4aa11cebcce61b48afe02c08c46911cec3f20cd08c9f0336019c4d00434790d208c9f0653032e80cc227cc08c330bb188521bb50ddc8ddf435201a980d5206b8036e01ba41bde06b0047b2788861e01f6a189c8b4e42d3231ec0c8a0c6f43812c3b00d4830c346af94ad8376ac3a50d48be66152e059c02d321bb50ddc8ddf435201a980d522f9906af01ac0c17c2c9827c00441423f057285a72b029164c645a0dda86ee46ef21a900d4c0d4f037881be00e040def0380857b03c441ae4188d2e68204d30c658638c2b808d2b0bb0f7daafb11a3c869043492327c194c0656065d019840caa30a60473255c9392cbd056be4c118613230b961470c4e454b82d390b4c8c7b0597240f90d481bb250842f4c56f72e2c468f21a410d24a82f464f832980cac0cba033081955855cb9605cd02e715d0f0469585421208dff411a546ce88f70f318c1b8c85cc2781e6ca23b0d05304597a988f694210bd305f32a7f656f72c3c611f05a846272134809a20f3643d2a2f7c17bc0bef02fb2a0985a7ac1f04f982e97465d21979197c8c9f032a019581a760cd6069d0a14c09609fd9484c018810b9cbb42169e8cbf43312327c0cac0668069b034fc09609fd9484f2a14c0b9c10a40c410418102d046943132a0f011cc8a0e04bba25e911f684b4578222c7c0b2004c405cb02d390c6486ed432001a900df017ea08d2a7cc0ade88e68234a12640a0817bc4951219a10cd29bd80f1d8327c0ca208e643360337810de68665282bad20b041f6a08d2a23b112b212683cc611c609630fff07f781fe00ff287fa039081c880ea8075503bf03df80fa007ee039cac035123e048c024701da111ec86b8435d235dd5e9806a406a7835580f3c86fa06a7037980e0a04f405ffa45582bd807a94268055c00f22b00f0ac907dc827221389093009b6425721294277417700b02bc8a5ee288f718032c02009e81da210ae09e70f232fde03b42215c60021e462adc1ec60840084e0830210b02f7a0d4746a721aa10fb886a406a781aa41abe06c006cf837b80df40e0706cf018015e6e05ea03cf278885c1e04d20220a10d411fc047e179201ec52c0e96065708066e822e010805f2e8a7f17e101e450b02157046a3a35390d54ae7103520353c1aac0fc6437d0381c1bce0562179b89acd08022d2c549d099615270851c2cad04ac02c08be750a122fbb17cd01770f7dc10010b508c4e454b8b9605f4086fa46fb21a900d4c0dbf06e301bc40e040e0e054b0bc5d107e0441455fa23fc17dc05f50637a2de90bdc060e18ff2a1103cf21770f2e41ec533ec976957d9284256f506f103812f3783ee2bd740f22959246a3a35390d5086aa43520353c0d520d5606af81b001b3e0dee037d0381c1b3c0de703002bcdc0bd41e22170781e7909a40441421a823f808fc2f2403d8a585d2c0e866e464f834797164bd705ed01e462bdc8c9e432aa327c0cac0d360349272b8ab82351d1a9c86aa43520353c1aac06fa07038379c5e6ebcce5dfa1f7209582f324427010a013ce076843ee2bd4c5ea023da0d70af4c03522f3382410bd345e863f1a167eb7220d7086ba46bba1a901a9e0d56037d037980e0abcde0b021bfd55f6234790d208692464f832980cac0cba033081954d07418015d662ffe09f2060c0c4b0a9744b10400579386b805ffc34ed1a7c8c9f0653019a00ca4069015f61b5f820026b805e3c1802138eaf0709c9042641e5070522ad052105239dd7854b8bc680ed0af1520c1045c054b8bc58515e10022b248d4746a721aa90d480d4f06ab01ab81abe0e0706f38baccc17c70fc830413d4277415e02b8c13d44db412640a0826fe169e8936024d1072836081b405c1e1392113c271e0b5084ac02f08bbd90b74075814338e7697798bbc9085a399a085a1ce25dde042d0e732e7b17ff2eed4216872e9775a10b472bcbb91091a091e047b21ae91a9e0d4e5d630c4e454b8bac51a8e8d4e43520353c0dd806ed037d01ae81c0e0600576902c1c44c40b4e463d8b2e85870bb28f7ec2d3d0c4c8d1e069d816c9181e18ca189c8b0e05a7251182d3411a50892044a20330c9e06778461c40b411a5086408660433838990e2a871442820287941b428f84f989bfb0c41044a102d05a848cb8c4e820022158413c3139152e0dbf06e301c08152c0c6f45f7055e839aab0615beaa65844f7834790d208731464f83298197406614fa30b0e05a721699164c462e118cac4d36b30d1e434821a49505e8c9f06530195808a80cba033081954589a205a166c0b070b4d2e6017352e749741aa78c78fc2d3d0c4cae08430103018180e062d5c0922800f15121c0df50eee43b6a8a0076f43c5d0f90a2800f3304004413a2cd96e44351d1a9c86aa43520353c1aac06fa4fd10474172dae638376a377d0d4806a9037e2aa5972f02a5c5c44aa965422ae51037e21aa41bbeb02e152e07505711ae3c86afa1ac50d480d5606fd2aa5970e0996163842a5c50842a11437d237dd0df886a406a781aa41a8e06b806df837180e0406ac06ef8b894152c2e374ab821d41189c859202c1031bd1674169a189cae320637a2fb81674158208008b271713a103010be8b365c530b4f42ec02ed82d9416990a902afa11ec8b3b396b0400421a0441838121a900d5c60be16f485d612cd07355708a025868f21a410d24ae0d464f832980cac0917065d019840caab2765096afb222d8afb20b508b8f128f046943482a0bd194c08a622d52df5479f21e4909a4885e597aa762061f234d91a748c9f032b03278197e0cbe16fb01ed113de1a0e0f2927544ecb0a9716be0b7040e6c8b3616be8b2390a422dce072f2a8b95bb086fa437e21a900d5206b806df837180e040e0f06ef823d9152c226256eba2fb8191e8aee0abd2b0954230c4e437d21bf10d4806a903810377c18de8b270b4b04ac37c5227002fc02de9096a48aa0d481bea0800883f0e5aa7254397806a4037d1156854b82b985b50858413e587e740f1c9efb55c18ae040b4c8b4e56c022cdc0d48105e46af81bb00df40d4f06f3042800c008bdf15bd0b2e95f82b68c0fc0ab8316ce2725859b0b6200b4c858216ca03c795b3684015a592c1f45338b0c9193e0c9e065f86fdcd074189913de0f5e4dfb89f45197e8662464f819581a6c0d3f0c371e148376a377d0d4806a9037881c080df82ade22ad06b803810898847b41610fcec120811ce76e209a481821ffe099f0294843455a822d6216b28adb85ada0fff03fca136039ccb5a41ffc07d607f3ad5f826c01cd00e700e7a5aab0fff03e22136073343ffc1e0e84d80e5d0fff16aa81d680ff80e77426a81e8144a2223b0ab92d188234a136009a804d6072b81cd91cdc8730472fa2cd80b041e331128816992ae408e64376a23dc0d4806b83ea90fff038521360727410010b508a5f029803e593ef40b3602d321bb50d480dc6157d05820fd1227f1e7f05820fdb046955e78b4f859b0aeb02d342d3d59f4853a041b8a0bc0b648a660dfbad2187ff81d24597a1f12118c8462448b89f31197e8c9f065b8aead0c12225e1ffe1067447b87d511fae86b846bba1a901aac06ed0382ac0a865d21979197c8c9f032a019581a3c0d3b067f034e850a605464310230fd14cc0ccf066bac6c845386fdc4634b3b459aca7cc465fa19850cc48c9f06530195819f40d360348034fd671c32e90cbc8cbe464f819500cac0d1e069d833f81a742cd93fb306680df2a1348258420dc083808c6451d89f31238a12c2169e8546453318c1845388c6932c234790d2086925417a327c194c0656065d019840caa27cc0453acc2837421ba50d4806a6038101bb9605420593cc621db20710b360ded05a685a7a1899591c86020603018b80e520f8e05ab016b40e78a7621657a2eb9411430f91a6c8d37434e234e9193e0651032a01958193c0cbf067b8333819ac0cfe065f023195936ac4d087d0816964b09615102c85620533ab6f8200820d84e7a07ec55ed81e5112be9b2c09610c4e560c21400140c071803df011d408ec0e664a28236bd0db086da435201a980d520d47035c01bc40d9206fc0ab803c590bb82c7149150aad43cc2ab6e5745227f0f312c6958bd0414154f0620428f04b185a7a1899566216ca169e8539022a043e1505e28310533016c90ad20614086c057685a7ab0f0102c8a67087c214e058988c9f065f834781a7605b254298b135197c8656069d2c3d8f3284698234a2d3d19740d360f31878d411cc86614331232980cac0690069f816c950a61aaf213d0c9e4e972700c8a6468390cbc8cbe432a0195819fc0d3a55870b4f465d033e81a6c05465612868390cc086624328819580cf80d3f3fb70b4f4328246e50ca205cd033e0a77840b2ade514ccad0a0d24aace432b0299c821c100115cc2bf0421a01c2908828d5f435821a900d52070206ef8b02871f42cd82d2c31390b040b4e42d3216489d742eb84cb0aaa5142102ffd1a3ea82f471da46dc4e4a85f10af60194408a00562041b8106435c80685055da2cbcd35ca8b056ce2bd655eeabe985a7a1764176e16ca08d2a658468f21a410d24a82f464f832980cac0cba033081955436c9961114ea0be5758058205a721699164caf4e57102ba44200abd28a3d15708234a2d3d576485620c2b870d838760a6f0d5fa33e919fc8c9f032a032fc1a3c0d3b032f09f303fb288c74ab90231911cc8836020c811f011f41ac44533016c90c240b97356b078e439b27b00575807e042c11ebe8d1a06ed865d033e81a6c05464310220dc147c231a4dbeab8643132158830ae1c360e1d86afd102c8cfa467da33f914ce0c9f032881950197e0d3b06830345c0cbc27cc14298231d3cc60620420a07f382aa47bed380807364f6001f810b041ebe4376a377d0d4806a9035c01ac011ec843908830b4f440b232790ca0ab42464f819440b520cfa033e029dc2a34158830ae05620d9026ff519fc9a4a2ae50b4f42aa82cd855708bae1570212b0546c2b2b45330299c568408165584aab0855c8a9c407a725fe90cd08c9f068f016c955bc2ac202d32ab9153880f4e4f1981344224616a14f1d819a53efa86510d350b4f4313232790ca4865548dca327c194c06560333019a01a6c0d3e03490a14c0b6486204309017380c6484b044afa1820d964aca5557aab3a08d2aaf51584aab78558405a5458f8ab91096c29c407a7278cc09a22a8d553f817a83c7608164dafa2ff94f981e630334217c4118c88e6464f81210120e066c03388259c264ca8b937bc85a8462721bb50ddc86a4035301b140de2070203648aad5170c0bfe42fc02fb8096a0c6f450b922a82d42100455ce2aea0398217e017fc8b860cf5a1a900dda6f7a55842ae454e20f4e82688ab8d54fe78ee44fe1e7209a2211f08918546955b8ab0878f416a1189c86ed437721a900d4c06b8037881c08556a8e0e05c302ff917dc0c6f51352ac085a7a34791a3e8690464f81944194c0cfa069b019f01a7c1fdb0a8d05820e8105a6847b21208faa434ec31943479505e8c9f041b833e82a34aacd37b4299637bd05a851338b7a951b0180117feaa1102f5017c40bf00bee15338aa90554a86a40376870002d341bc552e489fc0f2c84d10f198a9c855322a7f1546a78ec4f982a65118f0d1e468fa1a49193e0651032b019a019f4067c032a85a8414ee6f2e54fe1b5f4f1d820590cd0866953e60299c193e06510463a1a001a0c04143a5f0b4f464f21949193e0ca60334034d81a7c16a10258aa14c0b6485c00c4117fa44a7019a1193e0cbf0336019c44f9809670463210642644a8bd0bb8a96e08d28b1f047d0169511cc86ed424101a9020f8070222ad0f0f43c421340175e2658468f2347d0d2086925417a327c0ca20ca6032b032e80cdc0682068b019c80cda0681032a81528547a08164f31821b845282a3852359a1994a0820d808322938428c04ca8533821b8553c2a5c0df486a406a3836fc1b8c0a96545b05dc1cbd227f1cbf1bc7080104004234a1899152e058a058b02c5c08d8046e03150315c1cdea98e42aa82cd853282996078faa78d096c2a071508a1be90d480d4706df83718de4416a1189c860045ffa2f7c17bc0bee02fa831bd37782dea53dc29e254e203d3d3c6617fa4268825380cd08c9f0336019c412ce29f442f88263d0990851a020c88c682d422ff9170c19eb435206eb87e7c2a5c0df48df743520353c1b7e0dc6035602a58157c853e10bf227f1e7504b614d70a7101e9e84d114e8217c453a68c9f065b019b00ce2087f04b381298264419680cd00682536d05a8454b82ff9170c0bdf0cf5a1a900dd806ed02d3216950b04a6de0b508a9702fc02ff937e20b8605ef816990b4a99eb42c101a900dd81e2a165d0b4f4b50813440b6484b142e082df81274678e169e8fff068f2347d0d249a7b464f819440cac0668067d01a080d2c067c032a86f2d102c8a7742a0016a4173c05ed04afa1054553c946834aca642175c05dc078fa94684a36a94917ff07e142b108a1852d426df440b212d814ce297c45d7017704cb08f1f468f2946d193e05ea0341055085a7a3ffc386c1abf467da33f90ca206540683034b80cbc055142a8210500bda88c742df028f831042d3d14de29530e1b06afd38340cfa467f23c7d193e0654128d01a101a3c065e082aa2ad9156e8a66020c816c9118c8b97230d0bae02ee099611e3e8d1f528d0194417fe868502f88ab6862722cd837b40bee0ab8216951a9c8c7b31f90d1e43482327c194c0cba033089f3139ec1fb83428996250ce0420144e8a3d9109e1570528da94681a8e86a546a721aa917fe86a403530353c1aac05f106af836bc0dd806ed06d701ae81c0e0de708ab057b052060fef039081d500fdc07b143d4a996109e805da02c089e101a3ea6fc5417a1e790ca204010228820d8083204d00d23219c80a24132a189c8a97147f2239ce15c13d13344313911ec8441447f0a14114ac864502728a2f8234a1d080f240791478f81c440f12a8c4425b013d00bb40baf02c0899611a3c86905417a327c194c06660337019840cda285414670a36811ec88f746cf06b8435d235dd0d480d4f06ab01be81bcc070508ab09b7d0830445208d284820473221bc34328f1e42f5018010df8859c375b0f0f5421013d00b022658468f21a410d24a82f464f832980cac0cba0673019e40cc20d3e032a89f3050a628ac08830827442fa75546a3c11a508721b2b4234a3ffc090404840483823d9147e86b844d321a90510686fa509909df144d03c7d443c11a513de07b207af81d140e2a0581132c2a0bd1a3c8690434921148193e0ca6032b032e80cc2065537fd046943a101e480e22a18e08d284f402c0899611a3c8d1f434821a49193e0651065301958197406720330819b40caa27cc04b3857b8118ca86b040b2798d1b3c1060106c1baa4287099682d423139179c251b1e4d265842c0834790d208692464f832980cac0cba0330819544f9815ee046326da51b3c8a502504462031343c7d10ae3b3a080088ff0413a48682d2c17c45ffc2d3d0c4c8b5f0316a8228234a2a5c197e08e6447b887782d4231391abe86b143520355941cc11a510dc086f203306f10381037e88ccc134020da908412ef049a043704b986872a0b4687c34790d208c9f0653032e80cc227cc118d06a406a3959287ff82b180a9415420bd831de169e862647ff816c00c02060206030301c0c5c0c5e072781ca40eb8078607c701f600fec0ffb05ab01ff90ff4873c43270124409b0056813f883ef9160e9fe61a8e8d4e49c721a901a9e0daf037681be81c0e05a64300244c05ffc56491a8e938e4352016700dda169a108e0421102d27ed076ba215c0bb81e5208b804f413e4a15884fce1f9a1c0e73b60bb807944ded02cd837561fb20832132a4faa86614653019480bb8276203ca2231913de07b4445389d5040b417700f2889ef03da211a54f9808c74463211251b3c7cec234c27d8387e55c20bb8079453b109e000f6889ef128d0946d17fe85ea02f889ec9080204240ab8235390d548d4f06ab0381c1bce278408ab2725821009e6119748c9f064f01a10102c957046a3a35390d5486a406a7835580dda0e0706f3845582bd807e647aba9cd014de087b02d322cbc55dc23194f2a08a7102d04694329232980cc2157046a721aa91a9e0d5607038379c22ac278403d0a9c954e72957223150c4e4d1ba2f7c0c8c31be4ea8275f13b7a57b9193c8650464f819440cea0d3613a1219e00c3c8504051b026f9117413aa118c87ec53b2a327c4e8484b6045389c9537b40582204d0c9e065f89cf440b411a5122c09174e8b0cba465f2327c0cac0c9e0677834e8102c861e4453828d82754109008942749465da32f90ca20656033b034e8137c8a3a0c3d04694463a798c122c0a3e047326fed226419980cea0d36049f8967c30f411a52ae408c7422488e6864f29ccd193e0a3a069b244c82c107ec864f21949193e0ca60333019b80cda04a034332658364d05a84627218184a641fb64a6a1d56169e862647ff899a04df885e402f28317c0c60072407fba3fe81fde873a47e3a3cf90c9c0568026c015884e1c268b114007928234a21bc10dc0816464f219410ca48c9f03288329819740685033082399122c08c642428241c55d411a50c4c8fff136fa18b818bc07fe439e21f990f4284d802b1096150bb8266952fda21bc10dc0816464f21949193e0ca6065d034d80cc2244c4473228f90edc3ffc4d66856102b1038ec1f9c0fc647bb01f841e6e873643f2a13600c9c26b9136689a2c44fe99a6169e8a9e02a7021b8102c8c9e43282194923728c9f03288329819f40d360350019f01a7c05464fc48173453bc17704cb0a66952fda1a4910dc410208d2a69d42ee0996121a22669468f21a410d24a657464f832980cac2676065d019840caa0816421b021b808280f2f45110fff0d3d89a291c5e0f7e47c3a1f180e648f2f47bb215a00c9c04d811430205910dc268b113f878a825626578234a99c9095810d1132ba99d84cf28cfa467f2327c0ca80c9e065f81978102c9e63020a228885a7a2a3d464449520fc28f3a5143021b840b411a50c4ca6694f7da2c58162e046e062b870683f0c434517a411a5169e8886044381d581d6c0e9e4231215881974865e464f819501a3c0cfe0c28242585a7c2d3d1ffe25fb03cd03b7c1c4e0f3b03cf21e600f4087a2074383cfc3d9607a1079783cf81e740e5f479ba19380ac42286040b2299c4c0422a61319a27bc3cb68f2e42ed02ebc089405b24ce0082f8234a94684c3a0a8f4d39870ec19f48cfb464f81944197e0caf06830345c11cc882f42aa2120808940b1f03ce298182c8c11a5169e8bae02ed02ebc0c0085b242f5034790d208c9f0653032b80d0406610417a155111cc844a058f812080f389a8c4797216080c701f0f169d046945a7a10584ba21b2542ed02ebd14842d3d0c4ca50e45e3817a80bd80bd712daa3ffc4bca872903ae01e180fb007fe43fd21cf10fcc864e02b4015884a3896161ffe25b612ec238bc0e900ee707b703df90f820f8743e301cc90ad0969e4b728a6712e886c95175e25c50737a2948234a189919f68cfe4328819501a0c065e0f3188c310b140b170aa30fff05d702ebc45288720075303be81f3c07ee47f3270740c9c946e169e881652cd907187ffa5b287ff894c44b4a856102b1038ec1f9c0fc6474f81f900e6c877907cb01f950c9c1a564a372581040b219550cac069212cf2592851d04de85a7a96680b648baf4b110fff039481d700f0c07d803ff21fe90c9c96420e7822860e6d0b4f47ff89621175c0baf02d921ff90ad0946e4b0a228603f09aef85a7a18990c040c0641e70a671153011a5169e862652b7895810b140b1702a8a1a091a0c8c9f03288347819f605b245d79b2585a7a18991ffe0602060301ca40eb8078603ec01ff90ff4873c5079a19380ad09472169e862652ab2327c1a3c0d3b02d9218c9175e061234c1046945a7a189919f40682068b06c950a888baf02c8816c90aa28d1f434821944194c0d46033081a041a7c08e642a5218c90ab00aaf051311d987ff81c290ad0393a080085a8424a812584b341001111c075042c10afa8234a18991ffe09fb04ff838bc0e900ee707b703df91f0e87c5039923dd90ad0064e02b108a18102c8a67128ca2eb80c009a340df50a8f4d39833ed0ca20caf066f01a68105e84b9422501478d66411a5169e86265219093f513f609ff03e001f141eec84bc42b1019b935368c9f02ed02ebce32c2d3d0c4ca4481271a17940bcc0c5f07e3a158849ca866e466f2337d0ce08c9f0328819500cac0c9e065f832ec0d180d0711218816825e228dc4bb411a5169e8626522b2299c490624d642c502c5c0fe822724553a17691c4c1899496e24b9431401f990ac424c3125f232e919768cbe464f819440cac066c066f034e834328a3a48990916051f028ec489890b544fd0469446326a31193e0cbf46cf0b4f484aa4a78234a34790d208c9f0653019b80d040d160330819b40d0208e64d0ca245848ea0a0f35152491464f832e80cdc0cfa069b01519151e8562124e21470d194231943b610204330219890ca20656033e034fc14ee8ae73fb30469464f032fc0cd8068004732245848ea1a5e5152033ed0a940651068305528234a2d3d0b5a0baf113909175193e0cbf033601a001a7608e6448b091a90ac4054a10eda32ed0ca20cde06830345c34328aa745078591831328c8934e60cfb4feca19440c240cde03192283cd0cc1ae91a9e0d4e2ae10b4f467d034d80a8c85cd0d542147861fc2059193c8652464f83298196e0cba0337019b441ae6866169e862643010301830f42d3d0c4c8a0e121c825e9097884d002f3012d10cd8866d464f83298197406524867066e466f2327c0ca20c9e065d8798c40b411a5169e8626424c08f0111ae046c05070245c47b0241c42f2816a81f8ea3c542b10327c193c081645338798d472c154a169e862647ff88f890c040c0605ab01ff90ff4873c43f328f150c9c056802b10327c41e68c9e0336019c4175c081645338105812761e6343da232ed0cbc8cbe44f7819440ca806560663833781a0c0cfe069d023ed0aa48544430f22c7c0ab0055903f6228d80a3c097742c1012d1169c84ca46ef212941a9e06c412cd2294040b232790caa8c9f032b034d8478a869202ed1b2685a7a16b00b5a05a905d788f15193e0c9e069d8205914ce1e63432f232f90ca80656067f034e83fb4151a197406660f318231d0892128246a80469431328eb513f609ff03e001f141eec8562114302059082c093e081523479193e0cba0337230d85a7a1899472a85e5062f818a41f8e856211d02327c0d040d1602c88aa68234a3278197e081644732299c082c091602a92231d3b56341a08d28b4f431328e1d0b140b1703fa01f8544e4856202ed02a990b64916c0d05046945a7a189946cc86020603018a00fcc856211b9a327c193c0cbf040b2239914ce0416048b0231d453632ee08d28cba069b01879147c08c7446321058102c865246530198408a4239a08d28b4f514a02059193c8652432aa327c194c0656065b832e80cc206920473216c9122c049e40610b4f42d6016b40b52231e07bb01f8446180baf119128cdc102c8a67020b015190b9a233a464f832fc1a7610204feca24581a7488c7432b0cbe865d034d8230c231e169e8626464f2194923728c9f0653018480b9a0cb7065d019980d400d3e02a3218c914ce054c106b81928364631de169e9a5e4547217348dcc11a50c4c85621180a27ec13fe0baf114306979102c8cfb467f210580ca20654066f0197836a225de08d28cfa467f2327c0ca80c9e065f81978102c88e6420b15df8234a2ebc450c22720d2f2205919f48cfe420b0327c0ca80cbf032f2288831323ffc0f22871203ca83a181e4c0f27478b01e403840078e478f83c3d0f14074203c901e500c9c056211430205910dc0a67116722ebc14dc1c360d2f270c421648cfa464f834ec3fb286120319218e4f41411a5169e8626462728a50454c22a442f5017b017ae1c3142d922eb81a3c869043002327c194c06fa46fb232b80cc20d3e035201a98105e88e6431921ae00e040e0e0225012080c800c6f43c4a3c7911ec8b2702861a7e822406f70f31c2d3d453005b242ed070d834bc9a7d467da303c0ca20d06068b9a8a868f2689d193e0a0f3519046945a7a1058127c05b2468f21a41193e0ca6065d019843cc608c7448b08e685a7a195530ae865605d7817688924177009a488ca08d2862643280198019bc0d06040b225d914ce09ff02aa2162847341f850ac46a923c7e16a20b508a970f2f217400be01802164e050c3c59087609030b3602fa99eb82d422e980baa2ffe189c85a645a722cdc82dc16a10d800d9f0270213890b92251e0d5c0d5f305f046951238894411cc95723e910b4f465fa1985193e0ca60334019480d2004b04d0b22338cfaa19a1193e0c9e36d30469447322458118e882e02a9215450bd81646169e8cba432f2327c0ca80c9e068f03358f55c41b02d9411a5169ea11442aa8885d0810040904430221c11bc08df03ab03ad808c48cba432f232f9193e0654032b0347819ac0d3a0258268580b6485ce405f046945a7a87690a58052d0297016c40f6c07cd03e903eb8100e0b5702a3233e919f6867e467f233fd193e06510653019500cac0cbf0336034ec0cb80cde068301a680cf4065e034e0335c096084b14bde0878d12de04b804b7012d1154e84c510f382399122e82ce0c4c8916051fa18e48d3411a543be214b44379a0b8313217b00c648c1627230452118d046945a7a84b043708926024a01dc81dee040502d7012c50cd08669466b2335d193e0651032a01958197e0cf7066f0197819fe21ba0473278d414ee0a8e42a3215340a9c25da10de0a0e0973046945a7a1899429421a810d2a21b8093404b14334a194419bc0976425ca2f1c13f680960c4c863107efa0258234a1899430889fb03e00235c08da1f470f97286380a8c8a6602a68153842a4a051064f812c1193c0cbf068f02059095440c2431604b04d0b21458334219a5193e06510de7a337817ae412a169e86265012a2f1c0b54062910bb2851409608668464f83278197e211f102d2152464f83278197e081650af232ed0cbc8cbe4328819500cac0cde034d0335819fc0d3a0bde02a390a8c854e04bba30581474188208d295720473221bc141c091704bba231919bc88360328819a4258432dc1974066e067d02a390a8c854e106b89778234a2d3d0c4c89ff02f320258234a2d3d0c4c8b9e020e07cdc102c85b24815032790ca0865245e381798193e06510653032e80cdc067c0330829dd3c6a08e644379f3885a7a18990b60060206030845c42468c9f069b0c3e864f02059422a04a809610469441b8107009608cd6432a019782ae483da093404b1485b8cd685a7a189941e48b5f02d801808180c062e062f03ad80fcc85621082246bd35be91d419f50469507a02a3919f48cfe467fa327c0ca80656064f032fc0cbc0cd70f9f081684732245c463429bc34e630fa169ea07510660834d0cd08669466b2335d193e0651032a01958193c065c066f0197819fe20d442b107a99151e91af04930125041ae04ba454f84b9828e01410141c80c20ef0821a169e84b04258a5ef0342c0927024d20ad8234a2d3d0a58052d029701ed80f9a07ca42a32158819f48cfb467f2327c0ca20654065f81a101a0c065e10590239910de091702a8a23e8463c11a5122c08c644838121455bc2d3d0c4ca08642b107ad535b20bc702f2017940bcc0c5f03148823508380816464f21949193e0ca6065b832e80cdc0cfa068b01984151ea090443787ce88194820d12ee8a0e0b230a8e467d2327c193c0684040b210682ae43dd81f8e07e13dc70b4f431322e78083808164f9b832790b648c9f05e3817941f8e868202b10aa68234a2d3d0810040904430221c0eac0e9e4231215881974865e464f819501a3c0cd6067f012c1342c0a8e45cf05b28234a3ffc404a84320433811c40e128e1e038d01c99080408d61013210984054811e0cd28cd64328819500cb80cde032f025dd0a38050440612039468f21a41193e0ca6065b832e80cd00d36069f012c12f781fd944e7a03185a7a16c9406a0615405f069c432a03358095212c2112e118a112e231e3fb28c3f469da1928193e7e4e17ae09360d0b2453c4bb4798838642d3d3e461f470fe687ec908020a670212821b8093405464258a19a10cd28cd6464f819440ca80cbf0338833dc0d000d3b0351032bc1a0c0d17069381a680cbc069c0417a80043fbe9fdd42c28ece8234a2d3d0c4c8448022507fcd0b140b17031502a9d17ae05b2460b0173461f411a5169e862642a507f5c11cc8a77448b02e780b9805cd04632241c090a048402650474d14740a0f0643063285a7a7ed40a941fd7053ba17340c4c9188187f046945a7a18990a7005b245eb81709154e88fa063b0591868f21a413e6e8c9f0653021180cd0066e034c834d80cda17bc0d0b012c12ff4041c025a01519151c854d02a7025dd14740a0f35990fff077d03e78f89410010c4c8fff0fc1a3a981df40f9e07f3218a81cde87e14f3103b39084c1f940fc9a327c193c0816420c02cd88c6c2cd80b4c86ed46efa1a900d5206f1038101bf0fa4c16087e7c2d3d0cd00699069b05ef0342c04b042d921738182c30fa3a5c909e45eb8283c181e064a18ef1e5c4d949a0f85a7a151922ec053837a10ef607bd01fa0fbc416083e64161439f411a52ae408e6447b8245c118c88c7441b811240a8c8a660fb5a16083a842a5c3b7008f6435c21a900dd806ed059b016080b4a8b2e431c030589e9410010b508fff044701d600eb4875042b8a2de9170e455a3b7023da0e5c8b3602d321bb91bbe86a60354835780d600a97305f10a022ad1eda102d0b4f467d233fd193e0656064f0347819ae1a0f3d5704b0441b02319122c7ce6112e577e122e239a141c25de1a3c8692464f819580cd006550d0782059093412c6169e84260547a2a3914cc1bcf464f819a009608b9e020e1acb8f5aa1098341e8c9e432aa327c0cac0d36034907c610b0a6ffe3e2a1f14477d1b2687cf1b2687ff86c991fcc8e6f4a558ece862721bb50ddc8ddf437821a900d4c06a906ab01ae00e040def037e036d811ec8c6f4f2fa1424850c2d39164c23da1ffe1ecf0f7181e681dbe0e2703cf2397d0f4087a2079ba124409b0064e02b10615c3d4c8cfa467f2327c0ca80cbf032f06838f40c3ffc09a41eb507e321cd90fca8491026c01938f63c2d3d193c865548dca327c0cac0668034906858096085ce0b651ecb426907ad4384e3f1a1ffe079e472fa15a03d0411a50c4c8fff0f2e01e681dbe0e273d4b048204739e2382d322d39166e0c4e4593016483cc2981618df1b9933eb0b4f42b10615c3d4c8cfa467fa327c0cac0d1e066b86858096084b142d921268836457f88d841e791cbe87a043d103cdd0ac418570f40a6ff536409c360e1d811a8122c0cfb467f233fd0ca20654032b034181a2e065e066b82319118e8451040b2299c082c04140258a15510a3c0591463b06208f310ebf895122f5cc7c42d3d102c8a67043701268096286684334a335919ae8c9f0328819500cac0cf7065781a7019fe082f4de5a112008940a774f2d21734861c78d411cc891721f70585295707e207bb88f68835816a1152e41d63c3a67d63c803afe08d29e330dec078ec11cc8916046321144102c8a67043701268096286684334a4f49193e06510340034181a2e069a02a501644182c8bd7154f1c041e6f0bfe42e806008330a65f8197e8661464f832980cd0069036bf0916045308c6865d21979193e0654064f0347819ac6d7e0bdc1b920c010a9706af837b80df4044145ff210e42f8476e0f06416a1189c8a9721291e1d31f51dfa08010626433423359193e0654068f034ec0d3819f003192309c8cdc3ffc2024864e0703a39dd308e3b5a3bf09dfb428a812203c0c9dfe20c10400439b21cc10ac41dc7072f210a4104e858506a3a46402d341670efcc10a4413c6e308c043ffc0ed40ed6439621d950ac40c4e42ce077a90a2a0a2e03b02771c398c3afa0c4c859c0ef1a1a901a8e15700ee10ebe862722a5cdddc277c0a4c0a4f02908291c3b8085620eeb81da83baa1cb209f004fa26eb0fff0ee883b5910ae67223b901dcd427c0233ca1e43af9109e157046a3a1a90eb8c12b0ee241344094c1b19363906264ce406ce1372849861ffe0765439b21f9510ae04f802330233c9a7c3ffc08b81c490e9f874e513be052602908756c0fc8073643f2a1670ed54194465dc100138aa9d72420c0213c107c041e041f871690f1c8489435201af91afc8d7f46af81be80d4c0d4f0354811050d9a06e60379038181b4c0dd706ff8365c086a1d840dcd01e99133c95ec42fb02fbc0c446b9a08d284f503d72136813bc861108dc82059089418c04657232bd193e0651065f832ec11cc8917118f1d29020022a5c1aae06ae06af81b200daa06fa0220a21dd104e885f46a721aa9096409ef06a78355817fe860047038379cc1543ffc16761d574e6607fc8eaa07524e2ac1a906abc1001152e041e041f812250d7c8d7f435301aa40dc006e4227d0400454b8209d0d4a8d4e43530353c0d7c0dc703709c6e87ff840490c9c07fc03f2a2cece4ac72090b381d314868a136009a809e60dcd87308e7287330e96c1528553c6e105a7c74300e6c84f40e9421a90e2d41001189c8a9706ab81ab81abe0daf037681be808828a5642d2a21dd12fe0c7e04bd82ff90c009a5603c726e6810be87a6441f02fbc09988c6f4d368d968e78074141cbc89e60ddc21a901aae10c238aa9d0002d2a1bb50d4872d6152e1c72062722a5c0d5c0d5f06d781be808828a56443ba25fc18fc1c9505ff22fb8637c6f680b4c9cec0b4b0de722ad0c4e454b872d50d480daf037606b0052b41454145c1ccc0e6681cd90e6084f00dcd8397937b405a54e5aa1a901aae06fa020023139392a042e4637a20fc18f61cbc08570600827a1ccb8e5987e48627272ac0f4c9b9b03c7255c134ac0d4746a721a901a9e06ed037d0381c241a1696152e06f246f321a981a9e0dc70370913e820022a5ce53c16a1189c8bcf02f4041ad0ac086fa43520dc6820022a5c394886a406a3836fc1b8c722a189c8a9703570357c0dd806ed037d011050b4a88774e4a831bd0b241c874dcd8f4e820022a5c1c0c8e07438221a981a9e06a906e3835380dc40827454b020fc55f42a5c165c8bdf03002695878f416a11ffe0a9703fe039dd0fca8b3b027a071a038ea85150517071907ab42a5c38aa9c6d4352035ec1b7e0dc60dcf048986af81bb4088285a542c11c5087ff84345134e6e721a3c16ca37360f274ab821a951a9c86a606a78371c0df206e13745040046a3835ec104e841e0913040042d324d290dda841e22810a970357036bc0dd80877452b2285c597411a50ac418570d5fa33e919fc8c9f032a032fc0cbc6ffa1a8e86a4037d041acab6c189938621b124325018e831041a7134e686540200833f8d9142d3d0c4c8bd702f606c0d35e8468e226005a642d2a31ecd5ec3ffc38460e774563873687ff815a00ac81f961ffe0e5e42b40f2787ff83f990ad039be1ffe04260c2b86c8119f48cfe467fa327c0ca80656065b01a101a3c0d2f032f0335c36be1b50043f02add15748a6e17cf056236950c9f06079aca8dc7862682c10f1e82c107668db488e682b11b80854b9bfa88a30cbf86df83718152c6eca197c9a52432b01924184e0d3a187f0a970376a37791bbe86a406a781aa41b7e0dc6037b01bf0152c444a0ccc06680250895f87ff839dd1cbc9bda0d7285a688a30c3f8417a46e865dc1bb53782377e169e8c9e432aa327c0cac0668034905a84342c16ca169e8c9e068f0478c40b4683c102c8a670a8d0a96055f214f8413c16a117fe8bfe45c31ac7835201aa40de20702037e118588cd0e0786d781bb00dda6b3e152e0dbf06e302a5837641b9a0e6105f80ac10c9f0325018208c0c1bb4dd5c1aa41bbe05820b4d0400454b8209d1a8e86a40357036bc365421de152c0560455f217502fcc2a5815de2afa1eac84260c7d219a119ac8c9f032a03278d974313cd2c4161476b416a1170e0b8618ff1b8a462786960d5fc22bc903c6db4627469a114de1a5e4d3d869ccda0c12885bd4195523728656030a11248234a109813cc18570d90233e919f68cfe467fa327c0ca20654032b032fc199c0d06032f0335c36d0239a0db20dde052b231f82d2413c0d04c245c118c88c742240112411f4047c040b220d8dac42d3d2ff416a1026886cd040b437782d34115040b42d3d0960895f42690128514cc0b7e0aa90a3b118f0a6f055ba1068083204b0451d88c68da386c94367c6c8a19f48cfe464f819501a3c069c0d2c267c0d3342059193c8655464f819581a6c0692364d11a508d786b643652205a0962893a0b650cfa467f2327c0ca80cbf032f1a0e826904a18d0488e682840a56864f2327c1a6c19f0363f0a6702120a8f830404a08af70469040b44694d2f418990ca49a65237318570547a299cd6dc33fd2246865602128335c258413b52218136a169e862647ff86c0d19f48cfb467f2327c0ca20654069d834b80d3806324d7a85ed8d80229bc08442a3a169e86264d39869790ca498574653010901a7c1aef4319216f89c8c33e9193e0d1e069d85fe42d942d3d0c4c88164d3d869810ca485b2465301848d31c1864d35c1608737416a1189c8c8705d385fa88a006fa82008126834bc91680963112308d28816868f21a49193e0656067d01954102c91a5053786ad875f429590b4a9ac00b4d0c160c411a7b0b65064a23030fde42b41abc862722a5c0c7c17c221648554453786294341431f8d5ec57b82348697a0b042cba1ffe0fe74d43219380de29190355d15ee151d0684034681a5415768b9f430a0599860786208627216300b1a16961ffe0568056707de8337034d812f48a3a187f0469431321628162e0751076722a990d049a911a0d04694313227ec13fe0e8e0797a1d850978866e466f2327c0ca20c9e067d9a5e824308e68341034580b2215521ffe07f8085707f987ff81fc8215c3f9e0b38169a1ffe05821faf06a6035f0489860f0c7f831021928d3ac34790d248c9f032b033e80caa697a0c4c90e527250d36434e2327c0ca80c9e067f1a5e83530e0686a78dd7857da15f90b0415aa34b89a58461391a38613832981a7c18ca18de8b37191f11b908d1820592bdc60ba151c8a874af7229988f4467f8313410e44c3442b91bce8d56035515708313232e9197c8c9f032b034781a760d3a33ef06540cbd1a09202b05a8454b9a318313234790d208c9f0653019980cdc06610336834f8094010154319221bc0bd868660a100a5646d7a1a901a8e55c2147625ea1a8e86aa4352035581bdc06fa06f3817c016f485f40bfd0d1e434821a49193e0ca6032b019b819f4066d032a8151114de08164437025e9097884d0096904d2049b04b1868f26811193e32ea0f6284f133ff042520ed046942130682411cc84522ae3091704632231d114e0448102d1769448b81124463c15a42bb4259c4c7c61dc3d8c33e919fc8c9f032a034781a76069c0cf806328bfc07b18269012c509608936024d11d785a7a1928187e8620430a90a482d422a5c1b7e0dc6037882a580abc8a7b16f50438154f087a022b199185f782fb80f528fc6426881298143c04b043342327c197e066c03388405512ce043e131d1857102d0d4f0d7519c809f90c4e45170323811ec93440b4d04f826eb056214ef0b4f4cdf212a423ae85b24c6023479193e32ba169e862648df82059193c8652432aa327c194c06560334034d81a7c06920258218c90b64851e03040185430ec1344094c04b048df862943344667020c08d4746a721a901a9e06c8037d03638cbb416a120c08d474352186c835c0383c311423da169e92770cc6a629090f432780cb008164537909f85a7a189924ee18a402d9265f5193e06680ab0a257d17ac04a80319220591a7c8ca60ca50fff064f01a101a5e081645f3829bc55dc65844c34650d329e8439050b0657c0b50858103b4264802be2898648302351d1a9c995a43520353c0b8a06fa06c7017f917de12d617bc058103b42648020c08d4746a721a901a9e06c006d78363809480a5642602145825ac620920c086a546a721a981a9e06be035d023d9145c08af30f104c431650c4e42c081da10fd2992f09bba1a900d8004a40c8da2f7cc4c431391a8e8d4e43520353c0d780e070240a1650637c16a1189c8b6605bd82f78323e8439050b0113426ee86a4035e0120520c08594317713780d9105a84c852171426f006c806d781be8322a8520317d11160e0b0a5644c3a130520c0844006a722ff91a9e099706c704b5888a08f689bba1a901b5e06f4037d017f90c0085f102b0815941f8c98e902fd2630c37cc353c1c0e31be09a204a609610b4f428201348093217bc49512474d19ae886e054f8195831480cff02d9229b880d463990cd08c9f259d18e3047b2611c35d42d3d0c4c8c4e428a822bc317c8a4709baa17f0259c8c9f067d0612018de86380306862e00b648d1f434821944194c0d46069f018c9184e0649028803219165e0489435f21a980d4a41820c2a16ca126e0a67105f0c4e452b2285cc4c431bd1a9c8d4f1c0f0a6e02548151512be8532024c05ca82f504a880f3c8bde05ef862a11bce8d56035504180c41416a116f485f6313911d4102d0d1e43492327c0cac0cfa032a8406914de205a189c858103b42625c309031be0b508516083021a951a9c86a606a7836580e1006ba047b226790bac05a0191f06684334a327c0ca20d1e069d8349cc33c16043b4431390d728d774353035581b2c0705026721458637c1680244c5fe00ed0891f0c2621594159e0fc649b287dc886d08f683250182031041b000d90098742e284a486a786d985a7a16a10c4c8c4e42f502f7817be0b7a4637a2e580c8005b243192127014cc060a0b850b4f464f21955193e0656067d01a48151e8a8e4533029b82d94611111ee156e48092381d1a9e0d4e20c10b060fd30a970c0a2418108580d4746a721aa90fb886a406a7835580d5c0d5f036401b540df40d8e07038379c2024182d043b844185338a8f8220a60a40c0084be303905a846272174017ec0b7a42e284d941f8c8bee02fc031bd096a0a17098305a84627244f40c00922a05ef91958382a35586bbc2a5c20c0842c06a3a1a951a9c86aa43ee21a900d4c0d4f06ab01bd40df40dc703708381c1bce0a96080902ffd2140111209b28fc682f6014483194134488dc184831942d3d08b8172b0bdd21414089209170463a32e91976865e464f819440ca80c9e068f032bc0cec0cd6067f05ef00f3c97cc0be3a5f4c102c84180bde85b180b648b960b5081ea50bf0174b07e3257f83ee42d3d126e1702021b026fd0b648b7f105f056102b282b3c1f8c92640fb90b4f4be105e1c102c97020b650b4f420c05ef42f5617ad0b65111a080104d2024c84b1820022d3d2c42168b0b8001e792ed217790bd0210602f5a05b2488d17ab824e012a04afc10010b508b9605bd22f7822800400437d02ff9202490dc1c0f0b4f42d425e1c0b648b960b81020590ca48ca6033084055090408f6435c21ae91aee86a406a7835580df40de6038282de920240bde17fd049c0258a1478146e06090310234d91a6e8c9f0328832780cec0816422509bf820022d3d2eb2176602d921270096284d103d4a17e01f8c959203ee2209d0ac404182c690469434825b94b7d411a5169e8d4e43552353c1aac06ba06f3823d92d8c048202d92483847342e582d42170203d4a17e01f8c973e420c05d3c2d8e1f722e968de746ab01aa8ac9410010b508b7a480e82f78104e8d4746a721a901a9e06fa07038404830045ae8102c87dc4329232980cc210154241023d90d7086ba46bba1a901a9e0d56037d037980e0a101d2da50b4f42d42239c11ee048e0b1081e790872168b0b42259f82da207dc480e85bb42df417000b63016c9172c0b7a45ef05c08102c8c9e43292327c194c0cba069b01984202a89160463a5c110c90170304afa173861fc5778300426ec310424dc0952257e0cd08cd64adba327c0ca8044a2bc50d1e434821a49193e0ca6032b032e80cc20655080aa2059122c044a118f046945a7a10042b6e16c60b71016c90d2096564653024588b5416a1172c04aa0b5082de912be87a945ef012602be286c84364a1a900d4c070206fb04048af645afd080215b70b63058ac096084d103d4a17e01f8c85622ced05a845bd8127016f484b142fb013443d4c16a12d1e16ba05bd22decb4fc5aa5193e0c9e065f82059202a844a0af4a24580ac408c747e3219790bf0065403d4a3358b50c19a019f416a103d4a17e01f8c856205370a8e82688253c25842d3d2c6885b242b1034790d248fc6464f819580bf00668032a81ea5102c84d1049b84b185cb017d42c6885621f8d056102b282b3c1f8c87dc4b3b057a4b3dc5a052024967d0e05167e0b39859bc5ffc1bc50d480d5f08831634440b229b8193c9045151d11a5467d2586c67f440740fb8966c05ff237e91aac06b108830b4f42d4217a8170c0b7a45cb017482c8084010adb859391476051e0b2b016c90c12049c0533018810b848d3743288d27868f21a41193e0ca6065d01984118c8451202b0b4f4afea12c10938083602d9234790d208c9f0653032e80cc208c6448b10158b1a215882c763f1a126e049c20e50a970220a357d0d480dbf06e302a5855fc2d3d2bd20816464f21955193e0656067d01a4892ac2d3d0954094e02d921ea51a3c85f8064f83f1919f457fa09a404990af8212c50cd08cd6464f81950197e065e2ae70400421c858190f3c85ea0af8218010830082746a3a1aa90d480d5606ab8379c203a217e0a0857fe086a043903cf2141009a4049908a804b1824c897a82b111a58258a2d3d0cd08669464f819441a3c0d2702d92182414cc170a0830209e142c261e09a404992b9304220212081686272471017de31be08940a670547a33e919fc8c9f032a032fc0cbc1015448b08c7854b81be91bee86fc46fd21a901a9e06a906ab0351c0d9806d1036b036fc1b8c06ac036a01b680d6204da054b15bc8258a19a119ac8c9f032a03278197e065e040b2405508940916022904618210055c00f2295920ad807dc833423359193e0654064f032fc0cbc55d20800861a0aba816042b348521027e2209d08008418020f020f813bc84414308810d4087211b903cf2205909a404992b2f0a56428705620aca412c514ce044a237704e50ac80a2f8200210a0413c100114fe058109b283f190bf00abf441f885f8313219000a2c07a94268812980960866843352327c194c0cbf069d819e8202a8632448b019280a0c28fe11fc1106102c901542288245846341001109e209e08b855921a8e8d4e435521a901a9e0d5603800381c1bce450e2a7e84800aa01558832d01a08087015520b508bff45ff2323d170c0c2f16f50c4e42100215c0858106043c8a1f711a8e8d4e43520353c1abe06bc036001b201b5e0dee06c70381c29ba0a564a81831bd0b281fa626f01bea26f00d5f035e01b000d900daf06f701be80e0c0469431323139084008570216041810f2287dc46a721aa91a9e0d5606c70381c1bce14f60a6e829592a06050e0637a18e0260a079e428201348093204b14334219a919ac8c9f065301950197e0cef068f034ec0cf4069c080aa18c90c920a3f448302d3d184e09d6430ea12a485a416a1189c8a970633019180a2c0bff45ff212d4170c04a402f8210e426041899189c8a0702860285818de879e432001348093204b14334219a5193e0651069d8197019bc06760319218200bd809bf44bd2105044b411a50c4c8a47046701770295a0481421a810e40f3c8504026901264096286684334a474d193e0651026202878094c0cbf0677834ec19bc1166480aa25e9120e05ec04eb2309c31942d3d19f48cfb467f233fd193e0651032a019581a3c0d3b069381a7019ae11f10b6508ff0883142b189d14510a358525c0f600f6603d60215c0858106046a3a35390d480d4f037681ae81c0e05a645a72512111ce4dfe189c84f809bc816990b1a14904a0714508627251f926f2050902d322d39164e106046a3a35390d480d4f06d781be81c0e0a56483583238637c4de40b4c8b4e4830231391a8e8d4e43520353c1b5e06fa035d0381c20d608f642cf0122018de8c7e14ad0400462721110088a04460477023bc0eb00746427c011a10d6a86b646b721a900d4c0d4f038101b401bbc05a645a724eb9189c8c7e063d04e284db944d8627214000a02295a189c861a0a22a16301d4e4f3a189c9063279b0592207514300a188510510ae3c5a2878937905a722c9810ae3c7a189c937902d322d3910ae042c083024f351e4c0d4e42c91418842b8e86825604ef4282c14234216074e835aa35b90d480d4f0381037781bee105a0b4d0c4e4a0b84de40b4c8b4e492503eec27a285920830235391a9e410a24941eea189c8a7f0a06a14000a02074909ba8295926f036be189c93d349fe84de40b4c8b4e42c9041811a8e8d4e43520353c0df406ba0703841ac81dc10010b508c4e4222022380eb013dd42c904f9d0d4807020637a2cdc0b4c86ee46efa1a980d5206dc037481bf80df84f8a0b508db7037401be81bf613e009cd857182d422a5c210614d60b508a9705a721bb90d4c06dc0374815c115be85c80a6b075027a313980c4d13cf09bc85a689e684de45a743139152e04200427041811a8e8d4e43520353c0dd806ba0597223d918fc090f02441343823a011d426f205a645a722c9c189c906046a3a35390d480d4f037d0381c20d60b3718df0c4e45a721bb50ddc8ddf435201a980d5206f10381035781af40e0e037e031bd1cdc844d09cd048189160610854b84c1443b419a119ac8c9f032a034ec0d380632432486208200210a8413c31391a8e8d4e435521a901a9e0d56037681be81bce05a645a72407420bc864517ff0b3720bd10d90b650458104f0c2705eb063285878fd78376a1a901a8e4182164c3f5e1ffe0420046781198119c136403e201fe51cee906046a3a35390d480d4f037681ae899241588937416a1189c8a97092504d3d0c08060605b38319c1fec8e7a48302351d0d480db7037401bb00dda053505a7215c459744d0d109c0e66039ca39d8906416990dda86a4035c035ec091223da20c21bb624a6906046a3a1a951a9c86aa435201a981a9e0d5603570357c0d8006c8037601bb40df40706035f036580d740d8e07038379c20d6132703c8a3c5899244c8c0f6287ac092585a6862722a5c25900fef03fd01c840ea8077e07bf03dfc0fa007ee03ee223d90bb804820220a122510ee930e458f9307862722a5c08828435043ba12d825fc130502d00c6f82d422f7c18fe8bfe430022e1c0ba02dea169e85a84313231391ffe0a9702cb218e018f60bfe4300217c40ba00b7a45bd848a9096a85f807e321588259c8c9f0663019a00d040696069b017b40aa88a6708eb812c112be8a3b028f01464146e12d6461381854874c1875137609ba047d813a5202a86784328866085a7a34780d2a05b2430a829b8907c31390b4c8b4e458f84af1175c0bff43002191418f60c6f42ee07ba895b84ae50f84492e25648ee624970c4e47b7823d90b3c11c01f2f0c4e4925a28181f1c07ba481383ddd0ac44a5e0b508bff4300217d80bd40b7a491501e610a0804d2024c812c50cd08669464f819440cd80cde025a04ba82d422a5c0882922f021a821dd24540b7a425202e58098285ea0943012c109a20f4742fb04ce85a7a19a10cd28c9f0328834781a0c05b2453305548269012640bd804b1463ba4424334c2d3d1ffe0a6602a0816c91a3e8651034281a60825c49850c9406080310234d90d388c9f032a0327819fc0a8f48d28299c40b42d3d0c4c91b34613818540c648d3b469f2327c194c0cfa034802a3d14cc16ca08008e66039ca39d8228006ed02d3248140b3823da08008c4e4216010a81ccc0739473b039e8104e8d4746a721aa90d480d4f06ab01bb40df406ba07038379c0b4c8b4e447b240740b3c48362234407608b04866094a04a602660f4782e302e1c300416a117bc060042e284c185a7a32790caa8c9f032b019a00d24095e424e05b28376a1a901a8e48662320351e104e10020bec2dea0c4c8d1f434821944194c0d46069f04648319412a45cfc4058348441103004481411ec859c02d321bb50d480d7b09130c4e435c235dd0d480d56037681c140b4c8b4e459b831bd0b2439ba0c4c861505cfa27590be40a3603192182030ec18990c12049c02e1212c517ac051e03192309c30ec2d3d0caa91b9432b01854892414e82d9418990ca086524328832981a8c0d3e0319214400c920c27190d0b4f4254012a48394327c64f419a10cd28c9f0328819b019bc41ba102c8469449b846fd084a043604afa239922d219a20b508bff4300217d885141648637c24dc14ce042504afa4638417c1944657c3279230846b60b50912608c48a7e824c896788d184694235a0816453381094547c1899193c8652464f832981a6c0d3e233906490c65084605378a8e8313233e919fc8c9f032a034ec0d38063243248c3f86a78de685ffa180117be0bde0637a17d05bd442cc677c1440643417c82d941a90376c12c5228832be0b4c91400ddb0592207d086f11cd05d417ff06492227095613ad0a3e187f10ae22ad0c9f0325034d861fc34d8310436bc0dd806ed089c8a56869b21a71193e0654064f033f88b8419a119ae8c9f032b0327819fe114e102d05850efd058502c307dc864f8d1e8653019844734327c65fc335d0cac33fe0f3c87a942820134809320a1e0253025790cd08669464f819440ce20cde0265241344bd416a1189c860045ffa17d417dc428e12f491450cd30846029c8546864f21949193e0ca6069b034f884f4327c69b4194466f41944334c42800c0090ab17ff06a406a38827854b0abe82d4231390c00913517ff0c4e454b81699222e16960c7c0c6f4286a17d017bc2dea189c84880322829590c7c31be189c85200517031bd17be31fe0b5085d214fd06920b650cfa467fa327c0cac0c9e066b82059108c094e09610de74413a3558355431f883ec35581aee23da210010020c9418ca0b508bff455fa2ff9170c05d20bc50a564244a142881f41944350c2d3d0ca08ca7432aa19440ca80656034501a200d24056902d9218502ba41120463c108808a8231a169e90c202a32108808480816464f219490caa8c9f0653019581a6c0d3e034910a98319216c91a7c8ca60d210b4f469da34f9193e0ca6069301a400b648bd70b850d4f06a70827828a8a5685eb0c7785a7a1a292194865102ed02ebc1a3e16ca1ffe10cd44d701360793c3ffc1cee89af1cbd068943452327c0ca20d36034f042790c9430fe169e8626467d233f9193e0654068f034ec0d38109e431410a8861f2195034e4194469bc18242d94327c33441551150e8d0643288cfb82d4217780bc02dea0b509092189d109e4325030fd0c408614060785b28637a17b85bd4191852b442182d4412a020ec2d3d0c4c9098031921808180c30fa0c920c26187f0baf02ed05b2831e017182f84423016f48ba702fa0311d0c7831be0b508c4e42e3017b8188e8c8718df0bbe05dd0b7a8824866e85c701710300423d9104e86ba46a78d4e85878b2e8378a37990d480d4f0376841782d2c211840b42ff917fe8b860be1081642d9219550cac1a4a096812e609a013260954205a0b508c4e45e702f3c5ff411a51ffe0f8707f308e682c9103b85930b4e835206b8820022138413c31390d740e07204b0b2718df0b4e430022ffd18f6064518df0cfa467da327c0ca20684068302ad90aa085f120730c8e14ad0be71577093609750c9f0ce30469477383be84734327c67d431ec637c195440b41ae81c0e40ee102c86560cab0c4e435c01c0811ec859e18df05ea17fd046943a403a98473411a50e640e6f11cd0a660537011a5169e902a047323f7c0fe816ca169e87c003e285b282c282cd82d3431bd164e23da08d289fa03df08e68234a3dd80fc2239a0b508bbf05dd8b7a82b10545840b223990ca48ca60cc3046947bf01fb8473431391ffe100803fc01fe51fec0f7f07ef032580c9831be189c8fff064b819340c9c0ffe03e203f9c0ff831be

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16255 20350 == neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16255 20350 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 1 (by decide)), (m.upC 0 0 [1, 2] (by decide))⟩, ⟨(m.upC 0 0 [1, 4] (by decide)), ⟨(m.upC 0 0 [1, 8] (by decide)), (m.upC 0 0 [1, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [2, 8] (by decide)), (m.upC 0 0 [2, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 8] (by decide)), ⟨(m.upC 0 0 [4, 16] (by decide)), (m.upC 0 0 [4, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩, ⟨(m.upC 0 0 [16, 32] (by decide)), ⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [2, 4] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 8] (by decide)), (m.upC 0 1 [2, 16] (by decide))⟩, ⟨(m.upC 0 1 [2, 32] (by decide)), ⟨(m.upC 0 1 [4, 8] (by decide)), (m.upC 0 1 [4, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [8, 16] (by decide))⟩, ⟨(m.upC 0 1 [8, 32] (by decide)), ⟨(m.upC 0 1 [16, 32] (by decide)), (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 1 0 [0, 5, 9] (by decide)), (m.upC 1 0 [0, 5, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 17] (by decide)), ⟨(m.upC 1 0 [0, 9, 33] (by decide)), (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 2 (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [0, 18, 34] (by decide)), (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))⟩, ⟨(m.upC 2 1 [3, 0, 10] (by decide)), ⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 0 [2, 11, 35] (by decide)), ⟨(m.upC 3 0 [2, 19, 35] (by decide)), (m.upC 3 0 [1, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [11, 19, 35] (by decide)), ⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 35] (by decide)), ⟨(m.upC 3 1 [2, 19, 35] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 1 [1, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 1 [5, 0, 12] (by decide)), (m.sepC 5 (by decide))⟩, ⟨(m.upC 5 0 [1, 13, 37] (by decide)), ⟨(m.upC 5 0 [1, 21, 37] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), (m.upC 5 1 [7, 13, 21] (by decide))⟩, ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)), (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 0 [2, 14, 22] (by decide)), ⟨(m.upC 6 0 [2, 14, 38] (by decide)), (m.upC 6 0 [2, 22, 38] (by decide))⟩⟩, ⟨(m.upC 6 0 [14, 22, 38] (by decide)), ⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 24] (by decide)), ⟨(m.upC 8 1 [12, 0, 40] (by decide)), (m.sepC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 1] (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 25, 41] (by decide)), (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 26] (by decide)), (m.upC 10 1 [11, 14, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 2, 42] (by decide)), (m.upC 10 1 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 1 [14, 2, 42] (by decide)), ⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 11 (by decide)), ⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.upC 11 0 [10, 9, 43] (by decide))⟩⟩, ⟨(m.upC 11 0 [10, 15, 43] (by decide)), ⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 0 [15, 3, 43] (by decide)), (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 3] (by decide)), (m.upC 11 1 [10, 9, 27] (by decide))⟩, ⟨(m.upC 11 1 [10, 3, 27] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), (m.pinC 12 0 (by decide))⟩, ⟨(m.upC 12 0 [13, 14] (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 28] (by decide)), ⟨(m.upC 12 1 [8, 28] (by decide)), (m.upC 12 1 [8, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [4, 28] (by decide)), (m.upC 12 1 [4, 44] (by decide))⟩, ⟨(m.upC 12 1 [28, 44] (by decide)), ⟨(m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)), (m.sepC 13 (by decide))⟩⟩⟩, ⟨⟨(m.upC 13 0 [12, 9, 5] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩, ⟨(m.upC 13 1 [12, 9, 5] (by decide)), ⟨(m.upC 13 1 [12, 5, 29] (by decide)), (m.upC 13 1 [12, 5, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [15, 12, 10] (by decide)), (m.upC 14 0 [12, 10, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 10, 46] (by decide))⟩, ⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.sepC 15 (by decide)), ⟨(m.upC 15 0 [14, 11, 31] (by decide)), (m.upC 15 0 [13, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [13, 7, 31] (by decide)), ⟨(m.upC 15 1 [13, 31, 47] (by decide)), (m.upC 15 1 [11, 7, 31] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩, ⟨(m.sepC 16 (by decide)), ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), ⟨(m.upC 17 0 [19, 1, 49] (by decide)), (m.upC 17 0 [21, 25, 1] (by decide))⟩⟩, ⟨(m.upC 17 0 [21, 25, 49] (by decide)), ⟨(m.upC 17 0 [21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 26] (by decide)), ⟨(m.upC 18 0 [19, 22, 2] (by decide)), (m.upC 18 0 [19, 22, 50] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 0 [19, 2, 50] (by decide)), ⟨(m.upC 18 0 [22, 26, 2] (by decide)), (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 19 (by decide)), (m.upC 19 0 [17, 23, 3] (by decide))⟩, ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))⟩, ⟨(m.upC 19 1 [27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)), (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.sepC 21 (by decide)), ⟨(m.upC 21 0 [20, 17, 29] (by decide)), (m.upC 21 0 [20, 17, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 21 0 [20, 17, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)), (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), (m.upC 21 1 [20, 29, 5] (by decide))⟩⟩, ⟨(m.upC 21 1 [20, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 22 (by decide)), (m.upC 22 0 [20, 18, 30] (by decide))⟩, ⟨(m.upC 22 0 [20, 30, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 1 [22, 31, 55] (by decide)), (m.upC 23 1 [21, 31, 7] (by decide))⟩, ⟨(m.upC 23 1 [21, 31, 55] (by decide)), ⟨(m.upC 23 1 [19, 31, 7] (by decide)), (m.upC 23 1 [19, 31, 55] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 23 1 [31, 7, 55] (by decide)), (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩, ⟨⟨(m.upC 25 0 [24, 17, 9] (by decide)), ⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)), ⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩, ⟨(m.upC 26 0 [24, 18, 10] (by decide)), ⟨(m.upC 26 0 [24, 18, 58] (by decide)), (m.upC 26 0 [18, 10, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 11] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 11] (by decide)), ⟨(m.upC 27 1 [26, 31, 59] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 59] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 11] (by decide)), ⟨(m.upC 27 1 [31, 19, 59] (by decide)), (m.upC 27 1 [31, 11, 59] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), ⟨(m.sepC 28 (by decide)), (m.upC 28 0 [29, 12, 60] (by decide))⟩⟩, ⟨(m.upC 28 0 [30, 12, 60] (by decide)), ⟨(m.upC 28 0 [24, 12, 60] (by decide)), (m.upC 28 0 [20, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 1 [24, 12, 60] (by decide)), ⟨(m.upC 28 1 [20, 12, 60] (by decide)), (m.sepC 29 (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 61] (by decide)), ⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 25, 61] (by decide)), ⟨(m.upC 29 1 [31, 21, 13] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩, ⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 26, 62] (by decide)), (m.upC 30 0 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 22, 62] (by decide)), ⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 62] (by decide)), ⟨(m.upC 30 1 [31, 14, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [30, 29] (by decide)), (m.upC 31 0 [30, 23] (by decide))⟩, ⟨(m.upC 31 0 [30, 15] (by decide)), ⟨(m.upC 31 0 [30, 63] (by decide)), (m.upC 31 0 [29, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [29, 15] (by decide)), ⟨(m.upC 31 0 [29, 63] (by decide)), (m.upC 31 0 [23, 15] (by decide))⟩⟩, ⟨(m.upC 31 0 [23, 63] (by decide)), ⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 31 1 [30, 29] (by decide)), (m.upC 31 1 [30, 27] (by decide))⟩, ⟨(m.upC 31 1 [30, 23] (by decide)), ⟨(m.upC 31 1 [30, 15] (by decide)), (m.upC 31 1 [29, 27] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 23] (by decide)), ⟨(m.upC 31 1 [27, 15] (by decide)), (m.upC 31 1 [27, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 1 [23, 15] (by decide)), (m.upC 31 1 [23, 63] (by decide))⟩, ⟨(m.upC 31 1 [15, 63] (by decide)), ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), (m.sepC 32 (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 0 [33, 48, 0] (by decide)), (m.upC 32 0 [34, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [36, 48, 0] (by decide)), ⟨(m.upC 32 1 [33, 48, 0] (by decide)), (m.upC 32 1 [34, 48, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 32 1 [36, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩, ⟨(m.sepC 33 (by decide)), ⟨(m.upC 33 0 [35, 37, 49] (by decide)), (m.upC 33 0 [35, 37, 1] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.sepC 34 (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 50, 2] (by decide)), (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 1 [35, 38, 42] (by decide)), ⟨(m.upC 34 1 [35, 42, 50] (by decide)), (m.upC 34 1 [38, 42, 50] (by decide))⟩⟩, ⟨(m.upC 34 1 [38, 42, 2] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 35 0 [34, 33, 39] (by decide)), (m.upC 35 0 [34, 33, 43] (by decide))⟩, ⟨(m.upC 35 0 [34, 43, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), ⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩, ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), ⟨(m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)), (m.sepC 37 (by decide))⟩⟩⟩, ⟨⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.upC 37 0 [33, 53, 5] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)), (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩, ⟨(m.upC 38 0 [39, 36, 54] (by decide)), ⟨(m.upC 38 0 [39, 36, 6] (by decide)), (m.upC 38 0 [36, 34, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)), (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))⟩⟩, ⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), ⟨(m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)), (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), (m.upC 39 1 [38, 47, 55] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 7] (by decide)), (m.upC 39 1 [38, 55, 7] (by decide))⟩, ⟨(m.upC 39 1 [35, 47, 55] (by decide)), ⟨(m.upC 39 1 [35, 47, 7] (by decide)), (m.upC 39 1 [35, 55, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩, ⟨(m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)), ⟨(m.upC 41 1 [40, 45, 33] (by decide)), (m.upC 41 1 [40, 45, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 1 [40, 45, 9] (by decide)), (m.upC 41 1 [40, 33, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 57, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), ⟨(m.sepC 42 (by decide)), (m.upC 42 0 [34, 58, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.upC 42 1 [43, 34, 58] (by decide)), (m.upC 42 1 [43, 34, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 42 1 [40, 46, 34] (by decide)), (m.upC 42 1 [40, 46, 10] (by decide))⟩, ⟨(m.upC 42 1 [46, 34, 58] (by decide)), ⟨(m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))⟩⟩, ⟨(m.lowC 42 1 [40, 46, 34, 58, 10] (by decide)), ⟨(m.sepC 43 (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 47] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [42, 47, 59] (by decide)), (m.upC 43 1 [42, 47, 11] (by decide))⟩, ⟨(m.upC 43 1 [42, 35, 11] (by decide)), ⟨(m.upC 43 1 [41, 47, 35] (by decide)), (m.upC 43 1 [41, 47, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [47, 35, 11] (by decide)), (m.sepC 44 (by decide))⟩, ⟨(m.upC 44 0 [45, 60, 12] (by decide)), ⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [36, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩, ⟨(m.upC 44 1 [40, 60, 12] (by decide)), ⟨(m.upC 44 1 [36, 60, 12] (by decide)), (m.sepC 45 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [47, 61, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))⟩, ⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), ⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩, ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), ⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩, ⟨(m.upC 46 1 [47, 62, 14] (by decide)), ⟨(m.upC 46 1 [42, 38, 62] (by decide)), (m.upC 46 1 [42, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 46 1 [42, 62, 14] (by decide)), (m.upC 47 1 [46, 45, 39] (by decide))⟩, ⟨(m.upC 47 1 [46, 43, 63] (by decide)), ⟨(m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)), (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)), (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)), ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), (m.pinC 48 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pinC 48 1 (by decide)), (m.upC 48 0 [49, 50] (by decide))⟩, ⟨(m.upC 48 0 [49, 52] (by decide)), ⟨(m.upC 48 0 [49, 56] (by decide)), (m.upC 48 0 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 52] (by decide)), (m.upC 48 0 [50, 56] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [52, 56] (by decide)), (m.upC 48 0 [56, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [56, 16] (by decide)), (m.upC 48 0 [32, 16] (by decide))⟩, ⟨(m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.upC 48 1 [49, 50] (by decide)), (m.upC 48 1 [49, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 32] (by decide)), (m.upC 48 1 [49, 16] (by decide))⟩, ⟨(m.upC 48 1 [50, 56] (by decide)), ⟨(m.upC 48 1 [50, 32] (by decide)), (m.upC 48 1 [50, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 56] (by decide)), (m.upC 48 1 [52, 32] (by decide))⟩, ⟨(m.upC 48 1 [52, 16] (by decide)), ⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [32, 16] (by decide)), ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩⟩, ⟨(m.upC 49 0 [48, 53, 57] (by decide)), ⟨(m.upC 49 0 [48, 53, 17] (by decide)), (m.upC 49 0 [48, 57, 33] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩, ⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), ⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 57] (by decide)), ⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩, ⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 0 [48, 54, 34] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 18] (by decide)), ⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [50, 59, 19] (by decide)), (m.upC 51 0 [50, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [49, 59, 35] (by decide)), ⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 59] (by decide)), (m.upC 51 1 [50, 55, 35] (by decide))⟩⟩, ⟨(m.upC 51 1 [50, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 55, 59] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 35, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩, ⟨⟨(m.upC 52 0 [54, 48, 60] (by decide)), (m.upC 52 0 [48, 60, 36] (by decide))⟩, ⟨(m.upC 52 0 [48, 60, 20] (by decide)), ⟨(m.upC 52 1 [53, 48, 60] (by decide)), (m.upC 52 1 [54, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 1 [48, 60, 36] (by decide)), (m.upC 52 1 [48, 60, 20] (by decide))⟩, ⟨(m.sepC 53 (by decide)), ⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))⟩, ⟨(m.upC 53 1 [55, 49, 61] (by decide)), ⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩, ⟨(m.upC 54 0 [50, 62, 38] (by decide)), ⟨(m.upC 54 0 [62, 38, 22] (by decide)), (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 62] (by decide)), (m.upC 54 1 [55, 50, 38] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 22] (by decide)), ⟨(m.upC 54 1 [55, 62, 38] (by decide)), (m.upC 54 1 [55, 62, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 54 1 [55, 38, 22] (by decide)), (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.upC 55 1 [54, 53, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [54, 51, 39] (by decide)), ⟨(m.upC 55 1 [54, 39, 23] (by decide)), (m.upC 55 1 [53, 39, 23] (by decide))⟩⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), ⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩, ⟨(m.upC 56 1 [60, 48, 40] (by decide)), ⟨(m.sepC 57 (by decide)), (m.upC 57 0 [59, 61, 49] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩, ⟨(m.upC 57 0 [61, 49, 25] (by decide)), ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), (m.upC 57 1 [59, 61, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [59, 41, 25] (by decide)), (m.upC 57 1 [61, 49, 41] (by decide))⟩, ⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.upC 57 1 [61, 41, 25] (by decide)), (m.upC 57 1 [49, 41, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.upC 58 1 [59, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))⟩, ⟨(m.sepC 59 (by decide)), ⟨(m.upC 59 0 [58, 57, 43] (by decide)), (m.upC 59 0 [58, 51, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [57, 51, 43] (by decide)), (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)), (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)), (m.upC 59 1 [58, 51, 27] (by decide))⟩, ⟨(m.upC 59 1 [51, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.pinC 60 0 (by decide)), ⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩, ⟨(m.upC 60 0 [61, 44] (by decide)), ⟨(m.upC 60 0 [61, 28] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩, ⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 60 0 [52, 28] (by decide)), (m.upC 60 0 [44, 28] (by decide))⟩, ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), ⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩, ⟨(m.upC 60 1 [56, 44] (by decide)), ⟨(m.upC 60 1 [56, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 63, 45] (by decide))⟩, ⟨(m.upC 61 0 [60, 57, 53] (by decide)), ⟨(m.upC 61 0 [60, 57, 45] (by decide)), (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 53] (by decide)), ⟨(m.upC 61 1 [60, 57, 45] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)), (m.upC 62 1 [60, 58, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 30] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), ⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 63 (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 1 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩, ⟨(m.bitC 11 0 3 (by decide)), ⟨(m.bitC 11 0 4 (by decide)), (m.bitC 12 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 14 0 1 (by decide))⟩, ⟨(m.bitC 17 0 0 (by decide)), ⟨(m.bitC 17 0 1 (by decide)), (m.bitC 17 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 4 (by decide)), (m.bitC 22 0 0 (by decide))⟩, ⟨(m.bitC 22 0 1 (by decide)), ⟨(m.bitC 23 0 0 (by decide)), (m.bitC 24 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩, ⟨(m.bitC 25 0 1 (by decide)), ⟨(m.bitC 25 0 3 (by decide)), (m.bitC 26 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 26 0 1 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 34 0 1 (by decide)), ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩, ⟨(m.bitC 35 0 2 (by decide)), ⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 36 0 0 (by decide)), (m.bitC 36 0 2 (by decide))⟩, ⟨(m.bitC 37 0 0 (by decide)), ⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 0 0 (by decide)), (m.bitC 38 0 1 (by decide))⟩, ⟨(m.bitC 39 0 2 (by decide)), ⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 3 (by decide)), (m.bitC 42 0 0 (by decide))⟩, ⟨(m.bitC 42 0 1 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 3 (by decide)), (m.bitC 50 0 0 (by decide))⟩, ⟨(m.bitC 53 0 0 (by decide)), ⟨(m.bitC 53 0 1 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 0 1 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), ⟨(m.bitC 59 0 0 (by decide)), (m.bitC 59 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 3 (by decide)), ⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 62 0 1 (by decide)), (m.bitC 0 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩, ⟨(m.conC 7 (by decide)), ⟨(m.bitC 0 1 2 (by decide)), (m.conC 8 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩, ⟨(m.bitC 0 1 4 (by decide)), ⟨(m.conC 10 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 2 (by decide)), (m.bitC 3 1 3 (by decide))⟩, ⟨(m.bitC 5 1 0 (by decide)), ⟨(m.bitC 5 1 1 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩, ⟨(m.bitC 9 1 0 (by decide)), ⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 10 1 1 (by decide)), (m.bitC 11 1 0 (by decide))⟩, ⟨(m.bitC 11 1 1 (by decide)), ⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩, ⟨(m.bitC 12 1 2 (by decide)), ⟨(m.bitC 12 1 3 (by decide)), (m.bitC 12 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 13 1 0 (by decide)), ⟨(m.bitC 13 1 1 (by decide)), (m.bitC 14 1 0 (by decide))⟩⟩, ⟨(m.bitC 14 1 1 (by decide)), ⟨(m.bitC 14 1 2 (by decide)), (m.bitC 14 1 3 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 17 1 0 (by decide)), (m.bitC 17 1 1 (by decide))⟩, ⟨(m.bitC 18 1 0 (by decide)), ⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 1 2 (by decide)), (m.bitC 20 1 0 (by decide))⟩, ⟨(m.bitC 20 1 1 (by decide)), ⟨(m.bitC 20 1 2 (by decide)), (m.bitC 20 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩, ⟨(m.bitC 22 1 0 (by decide)), ⟨(m.bitC 22 1 1 (by decide)), (m.bitC 22 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 24 1 0 (by decide)), (m.bitC 24 1 1 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 27 1 2 (by decide)), (m.bitC 29 1 0 (by decide))⟩, ⟨(m.bitC 30 1 0 (by decide)), ⟨(m.bitC 30 1 1 (by decide)), (m.bitC 31 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩, ⟨(m.bitC 31 1 3 (by decide)), ⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩, ⟨(m.bitC 35 1 0 (by decide)), ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 36 1 1 (by decide)), (m.bitC 36 1 2 (by decide))⟩, ⟨(m.bitC 36 1 3 (by decide)), ⟨(m.bitC 38 1 0 (by decide)), (m.bitC 38 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 38 1 3 (by decide)), (m.bitC 40 1 0 (by decide))⟩, ⟨(m.bitC 40 1 1 (by decide)), ⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 41 1 0 (by decide)), (m.bitC 41 1 1 (by decide))⟩, ⟨(m.bitC 42 1 0 (by decide)), ⟨(m.bitC 42 1 1 (by decide)), (m.bitC 42 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 1 0 (by decide)), (m.bitC 47 1 0 (by decide))⟩, ⟨(m.bitC 47 1 1 (by decide)), ⟨(m.bitC 47 1 2 (by decide)), (m.bitC 47 1 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 47 1 4 (by decide)), (m.bitC 48 1 0 (by decide))⟩, ⟨(m.bitC 48 1 1 (by decide)), ⟨(m.bitC 48 1 2 (by decide)), (m.bitC 48 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩, ⟨(m.bitC 51 1 2 (by decide)), ⟨(m.bitC 53 1 0 (by decide)), (m.bitC 53 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 55 1 0 (by decide)), ⟨(m.bitC 55 1 1 (by decide)), (m.bitC 55 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 55 1 3 (by decide)), ⟨(m.bitC 55 1 4 (by decide)), (m.bitC 57 1 0 (by decide))⟩⟩, ⟨(m.bitC 57 1 1 (by decide)), ⟨(m.bitC 58 1 0 (by decide)), (m.bitC 58 1 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 59 1 0 (by decide)), (m.bitC 59 1 2 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 60 1 4 (by decide))⟩, ⟨(m.bitC 61 1 0 (by decide)), ⟨(m.bitC 61 1 1 (by decide)), (m.bitC 62 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩, ⟨(m.pairC 4 1 7 0 (by decide)), ⟨(m.pairC 4 0 8 1 (by decide)), (m.pairC 4 1 8 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 22 0 (by decide)), (m.pairC 4 0 25 0 (by decide))⟩, ⟨(m.pairC 4 1 25 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 28 1 (by decide)), (m.pairC 4 0 32 0 (by decide))⟩, ⟨(m.pairC 4 0 32 1 (by decide)), ⟨(m.pairC 4 1 32 0 (by decide)), (m.pairC 4 1 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 35 0 (by decide)), ⟨(m.pairC 4 1 35 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 1 41 0 (by decide)), (m.pairC 4 0 44 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩, ⟨(m.pairC 4 1 47 0 (by decide)), ⟨(m.pairC 4 0 52 0 (by decide)), (m.pairC 4 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩, ⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 56 1 (by decide)), (m.pairC 4 1 56 0 (by decide))⟩, ⟨(m.pairC 4 1 56 1 (by decide)), ⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 11 0 (by decide)), (m.pairC 7 0 16 0 (by decide))⟩, ⟨(m.pairC 7 0 16 1 (by decide)), ⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩, ⟨(m.pairC 7 0 28 0 (by decide)), ⟨(m.pairC 7 0 28 1 (by decide)), (m.pairC 7 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩, ⟨(m.pairC 7 0 38 0 (by decide)), ⟨(m.pairC 7 0 41 0 (by decide)), (m.pairC 7 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩, ⟨(m.pairC 7 0 52 0 (by decide)), ⟨(m.pairC 7 0 52 1 (by decide)), (m.pairC 7 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 56 0 (by decide)), ⟨(m.pairC 7 0 56 1 (by decide)), (m.pairC 8 0 11 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 11 0 (by decide)), ⟨(m.pairC 8 0 16 0 (by decide)), (m.pairC 8 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩, ⟨(m.pairC 8 0 19 0 (by decide)), ⟨(m.pairC 8 1 19 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 22 0 (by decide)), (m.pairC 8 0 25 0 (by decide))⟩, ⟨(m.pairC 8 1 25 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 41 0 (by decide)), (m.pairC 8 0 44 0 (by decide))⟩, ⟨(m.pairC 8 0 44 1 (by decide)), ⟨(m.pairC 8 1 44 0 (by decide)), (m.pairC 8 1 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 47 0 (by decide)), (m.pairC 8 1 47 0 (by decide))⟩, ⟨(m.pairC 8 0 52 0 (by decide)), ⟨(m.pairC 8 0 52 1 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), ⟨(m.pairC 8 1 56 1 (by decide)), (m.pairC 11 0 16 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 16 1 (by decide)), ⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 22 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩, ⟨(m.pairC 11 0 28 1 (by decide)), ⟨(m.pairC 11 0 32 0 (by decide)), (m.pairC 11 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩, ⟨(m.pairC 11 0 41 0 (by decide)), ⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 47 0 (by decide)), (m.pairC 11 0 52 0 (by decide))⟩, ⟨(m.pairC 11 0 52 1 (by decide)), ⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 1 (by decide)), (m.pairC 16 0 19 0 (by decide))⟩, ⟨(m.pairC 16 1 19 0 (by decide)), ⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 1 41 0 (by decide)), (m.pairC 16 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 44 1 (by decide)), ⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 52 1 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩, ⟨(m.pairC 16 1 52 1 (by decide)), ⟨(m.pairC 16 0 55 0 (by decide)), (m.pairC 16 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 56 0 (by decide)), (m.pairC 16 0 56 1 (by decide))⟩, ⟨(m.pairC 16 1 56 0 (by decide)), ⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 22 0 (by decide)), (m.pairC 19 0 25 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 22 0 (by decide)), ⟨(m.pairC 21 0 25 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 28 1 (by decide)), (m.pairC 21 0 32 0 (by decide))⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 41 0 (by decide)), ⟨(m.pairC 21 0 44 0 (by decide)), (m.pairC 21 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 21 0 47 0 (by decide)), ⟨(m.pairC 21 0 52 0 (by decide)), (m.pairC 21 0 52 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 35 0 (by decide))⟩, ⟨(m.pairC 22 0 38 0 (by decide)), ⟨(m.pairC 22 0 41 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 22 0 44 1 (by decide)), (m.pairC 22 0 47 0 (by decide))⟩, ⟨(m.pairC 22 0 52 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 1 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 41 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 44 1 (by decide)), (m.pairC 25 0 47 0 (by decide))⟩, ⟨(m.pairC 25 0 52 0 (by decide)), ⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 0 (by decide)), (m.pairC 25 0 56 1 (by decide))⟩, ⟨(m.pairC 28 0 32 0 (by decide)), ⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 32 1 (by decide)), (m.pairC 28 0 35 0 (by decide))⟩, ⟨(m.pairC 28 1 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 41 0 (by decide)), ⟨(m.pairC 28 1 41 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩, ⟨(m.pairC 28 1 44 0 (by decide)), ⟨(m.pairC 28 0 47 0 (by decide)), (m.pairC 28 1 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩, ⟨(m.pairC 28 1 52 0 (by decide)), ⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 55 0 (by decide)), (m.pairC 28 0 56 0 (by decide))⟩, ⟨(m.pairC 28 0 56 1 (by decide)), ⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 35 0 (by decide)), (m.pairC 32 1 35 0 (by decide))⟩, ⟨(m.pairC 32 0 38 0 (by decide)), ⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 41 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 41 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 0 52 1 (by decide)), (m.pairC 32 1 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 1 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 41 0 (by decide)), ⟨(m.pairC 35 0 44 0 (by decide)), (m.pairC 35 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 47 0 (by decide)), ⟨(m.pairC 35 0 52 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩, ⟨(m.pairC 35 0 55 0 (by decide)), ⟨(m.pairC 35 0 56 0 (by decide)), (m.pairC 35 0 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 38 0 41 0 (by decide)), (m.pairC 38 0 44 0 (by decide))⟩, ⟨(m.pairC 38 0 44 1 (by decide)), ⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 1 (by decide)), (m.pairC 38 0 55 0 (by decide))⟩, ⟨(m.pairC 38 0 56 0 (by decide)), ⟨(m.pairC 38 0 56 1 (by decide)), (m.pairC 41 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 1 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 52 1 (by decide)), (m.pairC 41 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 0 (by decide)), (m.pairC 41 0 56 1 (by decide))⟩, ⟨(m.pairC 44 0 47 0 (by decide)), ⟨(m.pairC 44 1 47 0 (by decide)), (m.pairC 44 0 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩, ⟨(m.pairC 44 1 52 1 (by decide)), ⟨(m.pairC 44 0 55 0 (by decide)), (m.pairC 44 1 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩, ⟨(m.pairC 44 1 56 0 (by decide)), ⟨(m.pairC 44 1 56 1 (by decide)), (m.pairC 47 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩, ⟨(m.pairC 47 0 56 0 (by decide)), ⟨(m.pairC 47 0 56 1 (by decide)), (m.pairC 52 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 55 0 (by decide)), ⟨(m.pairC 52 0 56 1 (by decide)), (m.pairC 52 1 56 0 (by decide))⟩⟩, ⟨(m.pairC 55 0 56 0 (by decide)), ⟨(m.pairC 55 0 56 1 (by decide)), extraU0⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107)) (b1 : f 1 = true) (b8 : f 8 = false) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b48 : f 48 = false) (b60 : f 60 = true) (b66 : f 66 = false) (b68 : f 68 = true) (b71 : f 71 = false) (b77 : f 77 = true) (b96 : f 96 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 16, 55, 65, 77, 84, 96, 121, 132, 137, 142, 155, 193, 215] := by
    by_contra hno
    have : (neg 1 ||| pos 8 ||| neg 27 ||| neg 32 ||| neg 38 ||| pos 42 ||| pos 48 ||| neg 60 ||| pos 66 ||| neg 68 ||| pos 71 ||| neg 77 ||| neg 96 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b27 : assign p 27 = true := by
    rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
