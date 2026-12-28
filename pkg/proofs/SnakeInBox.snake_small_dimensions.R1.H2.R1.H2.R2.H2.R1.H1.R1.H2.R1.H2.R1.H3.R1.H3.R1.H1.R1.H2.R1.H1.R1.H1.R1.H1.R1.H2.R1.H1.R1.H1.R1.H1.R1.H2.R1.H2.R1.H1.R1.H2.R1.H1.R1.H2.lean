import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 469803011)) (.fork (leaf 738238467) (leaf 2348851203))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 2348965891))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (.fork (leaf 13087334531) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 11545744547843) (leaf 20341837570051))))) (.fork (.fork (.fork (leaf 37934023614467) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 77524764762243) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 1105927)) (.fork (leaf 12645390409731) (leaf 21441483431939))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 91818415939715)) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 117877573070759544562450567) (leaf 110510650499207)))))) (.fork (.fork (.fork (.fork (leaf 110510650499205) (leaf 118480929112868742923075716)) (.fork (leaf 118482109776551452418818180) (leaf 118482109776551452888604806))) (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 111610833232003) (leaf 1155085)))) (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42334217707533) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676))) (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))))) (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119690002524450360552145028) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (leaf 25840603766799))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81605370651179753903570950))))) (.fork (.fork (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140))) (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 97316511015053) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))))) (.fork (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (.fork (leaf 29138736029701) (leaf 46730922074117)) (.fork (leaf 46732801155093) (.fork (leaf 83418980840616371454885892) (leaf 117108525670533))))) (.fork (.fork (.fork (leaf 117110136348821) (leaf 117110136283269)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551)))) (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100615985488007) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412722577554))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (leaf 2080612379))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955)))))) (.fork (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (.fork (leaf 10671595675) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467))))) (.fork (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (leaf 51129237069845)) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (leaf 121506572230797))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935))))) (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (leaf 87421577519247))) (.fork (.fork (leaf 122606218076311) (leaf 105014032031887)) (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)))))) (.fork (.fork (.fork (.fork (leaf 123708011454623) (leaf 123708011454621)) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (leaf 55528357437477)) (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 1368103)) (.fork (leaf 25841275035655) (leaf 56628003282983))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628003266567) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))) (.fork (.fork (leaf 1417261) (leaf 33538124898341)) (.fork (leaf 59926403964965) (.fork (leaf 33538124898317) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)))) (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585067) (leaf 61027123585063))) (.fork (.fork (leaf 61026049777679) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (leaf 129966536164050399005032590))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996532878)) (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959)))))) (.fork (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (leaf 106114751783085))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 64325524299827) (.fork (leaf 64324987412501) (leaf 64325524299813)))) (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 134702322573461) (leaf 134702591025301)) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 30239992635415))))) (.fork (.fork (.fork (leaf 65424633258007) (leaf 65425170161687)) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 135801968320663)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558569) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 1548349))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 8657575993)))) (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (leaf 12953559217))) (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))))) (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))))) (.fork (.fork (.fork (leaf 55530236715013) (leaf 55531042086981)) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))) (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (leaf 113812943986823))) (.fork (.fork (leaf 127008023060679) (leaf 118210990497927)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 127008023044231)))))) (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 128106595147913))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 51132727140421) (leaf 59929625501773))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))) (.fork (.fork (leaf 100344827939107644646129676) (leaf 100344827939109294114897932)) (.fork (leaf 130305886871749) (.fork (leaf 121509793849485) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 61029271330887) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))))) (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 122609439694991)) (.fork (leaf 122609439662223) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 1712209) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 123709085573321) (leaf 114912858284177))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 123709085556881) (leaf 123709085524113))) (.fork (.fork (leaf 102158438020455122562727954) (leaf 140848787191138354948751506)) (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 51133264076869))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 119311307415701) (leaf 134704738771093)) (.fork (leaf 134704470204565) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))) (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940))) (.fork (.fork (leaf 1761367) (leaf 52232775721031)) (.fork (leaf 65426915254343) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174))))) (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 103367511432038389123694614) (leaf 122610110882003)))) (.fork (.fork (leaf 135804250415303) (leaf 119311441649815)) (.fork (leaf 122609976631495) (.fork (leaf 135804116164759) (leaf 122609976533143)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882121)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 123709622509769) (leaf 123709622493385))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749)))))) (.fork (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 121510330736797) (leaf 1826911)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862863)) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 123710025212121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141302345490653) (leaf 141302345490649)) (.fork (leaf 141302345474265) (leaf 145080544100153216969933008))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328477483107) (.fork (leaf 64328745918563) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))))) (.fork (.fork (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))) (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 147498100659037338362216616))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627280851043)) (.fork (leaf 67627415068771) (leaf 67627146567723))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 148706731317236538923385004) (leaf 1957999)))))) (.fork (.fork (.fork (.fork (leaf 69826572574823) (leaf 62129856897103)) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (.fork (leaf 69826572574767) (leaf 62129856700463)) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463))))) (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 70926084202577) (leaf 70926084186193)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (leaf 2007157))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980)) (.fork (leaf 139104664461493) (leaf 139104664330421))) (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 151729341059218685667492022) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 122)) (.fork (leaf 250) (leaf 8523849851))) (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))) (.fork (.fork (leaf 17114833147) (leaf 16980599003)) (.fork (leaf 17114816731) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (leaf 140204578889919))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (leaf 4366867))) (.fork (.fork (leaf 4243717) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4292879) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (leaf 4210971))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (leaf 4260135))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))))) (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4292909))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))) (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389)))) (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (leaf 4243781))) (.fork (.fork (leaf 4276549) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))))) (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (leaf 4227405))) (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4227409) (leaf 4292945)))))) (.fork (.fork (.fork (.fork (leaf 4342097) (leaf 4211027)) (.fork (leaf 4325715) (leaf 4227413))) (.fork (.fork (leaf 4243797) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805))))) (.fork (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579)))) (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (leaf 4260207))) (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (leaf 4276601)) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067)))))) (.fork (.fork (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4358523) (leaf 4227453))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4465183))))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (.fork (leaf 4563499) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4424081) (leaf 4456849)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4424085) (leaf 4473237))) (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4407707) (leaf 4440475))))) (.fork (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (leaf 4424093))) (.fork (.fork (leaf 4440477) (leaf 4489629)) (.fork (leaf 4522397) (.fork (leaf 4538781) (leaf 4407711)))))) (.fork (.fork (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4407719) (leaf 4407723))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4555183)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (leaf 4555201))) (.fork (.fork (leaf 4407751) (leaf 4473287)) (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))))) (.fork (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (leaf 4424141))) (.fork (.fork (leaf 4440525) (leaf 4489677)) (.fork (leaf 4506061) (.fork (leaf 4407759) (leaf 4456911)))))) (.fork (.fork (.fork (.fork (leaf 4489679) (leaf 4538831)) (.fork (leaf 4407763) (leaf 4473299))) (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))) (.fork (.fork (.fork (leaf 4473303) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4473315) (.fork (leaf 4424169) (leaf 4473321)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4407791) (leaf 4424181))) (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 9663807499) (leaf 9664815120)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 1794059) (leaf 15033171979))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))))) (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (.fork (leaf 16644137080) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496)))))) (.fork (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 100065222246416) (leaf 9664159760))) (.fork (.fork (leaf 12550537232) (leaf 9664225296)) (.fork (leaf 13087408144) (.fork (leaf 109960827043856) (leaf 112159850332176))))) (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543928876)) (.fork (leaf 11677319187) (leaf 11678146606))) (.fork (.fork (leaf 12080021523) (leaf 12214255635)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (leaf 1204291))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))) (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616)))) (.fork (.fork (leaf 11543085091) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168))))) (.fork (.fork (.fork (leaf 13690830883) (leaf 1794083)) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 942115) (leaf 1990691)))))) (.fork (.fork (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (leaf 16644333688))) (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 14698250284) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 136350985551916) (leaf 11677425710)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))) (.fork (.fork (leaf 112161863598126) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 11677884462)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308879406) (leaf 136351119769646)) (.fork (leaf 12080078900) (leaf 12080144436))) (.fork (.fork (leaf 136351522422836) (leaf 12214362166)) (.fork (leaf 109963377180726) (.fork (leaf 16308944950) (leaf 136351656640566))))) (.fork (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (leaf 1597627))) (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (leaf 1925179))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 876611) (leaf 1925187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (leaf 1990723))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284)))))) (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 136353133035596)) (.fork (leaf 15034179680) (leaf 1794155))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 1990763) (leaf 1925235)))) (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39f117144aca6117a0c330715834ac16560d8b04258392c1a761ebb0f6d829ec79e12e298644822f43e1208891be487aec13760dbb06c585e2c10960e2b056d87eec12f6081b182485df26f9308bd061987f4c1066244906c582b6c3f7638490bbe49726117a0abd05318fa243e1208891bc483224117a30c906c58286c16361ebb1d2487f4c1c920d830f788fe2261930c890435825ac571209bb06dd82eec2f16084b06258386c1036173b044d87f8c74920e490fd285ca41bca3649845c899263eb208589d24c31c41ce20b810b6a82c8412e92c4994448298c6711244986f88c422709309931424c7d4c1d6530499984881261be20e489fc4c2e04158209749bc4c262c1b161ebb15c4c334c3fa53389861985f2c10560a2b06c58212c1c961fbb0b9d85eec79113e898619838ac16560d8b0725834ec3d760a7b1e44c7f8c59131fd3041985d4c71130a7307594a226117a17cb1098822f414562171072585ff42f7608329984c3224186609c906e48379410ca0eb304c988a42621308bd0be585fac14360b1b0f5d87f4c10663809042587b6c5813177d060185db412e938098644830cc1a560c7b07248222413920c7107388379417020865059083acc12ea09930b6a4e7c6117a0c3304c587e2c14960d8b04258392c1a761ebb063d8376c79e308330bbe8d3c62ffa09930ff18a3c612c60eb29878c2a2414660ea704d385dec3ef617070fc385c5c15ce2f81160082cf42eba0b5d05648c08410e52171845e830cc2f96082b05158362c10960e4b056d87eec2e7617bb0bbe87f8c106609631038c264c1d653fb184158212c103537b1865e8a4842ec6343095d8c32f4110631b091d8c5f0c17860dbe96d8c7b343e120b751cd8c30ac53630c4b044d4c6c619061ef290d8c32f411c60b4d0ba182ee24d630801067182d3416160ba1040e821d259630e4b04e54d2c63f160bab1c58cef04170128b187388392261631ecd14188af4416e92f318425836ea6e631ecd159849cc615b6177c9d98c34b42f592b319aa08e30459823d3186658272c1b160e4b056d87eec117628209098c5df47c630d8b056d4b8c63fc636319e28836ea4c630cd30bbe4e8c63f16082b05c085fc42e113c319418880c41111343185a182c2a48630b091c18c212c105528318f66824c2606309311018ccf4410553fd1844e8bf463fa637d18fcc85eac18960bba95e8c7c6c67a3084b0b6548f461b161eba9ee8c362c15d52dd1851985b8c724125d186d187bca73a3084b14e8c2eac2f3131d186038f24415f60b5d1b68c7b9c3e7926d1875485cc275a31f3d05ae8b64265a30cbd06218210c16152cd18450822c269a30a330b8382a1c2ef616fb0fe38339c152e0e950f9e85cf416ba36e099a8c2a242f5226e1074a82d741c4e1f3d0b7d8279a62a30d7510a8c5cec10961f1a9728c22846ca30bdd0fd4499462efa0b2307094a9463f320e131128c2eac78a3084b0b9d4b1465c221717054b85dec2df617fb0543889827f23328105644be4615921707054385dec2df60ce7054b85cf45b230ddd04394d64615120a3304438309c2dce08971f3082b242e7a17a90bee83a54652316f3043948a461a461f729e48c2a24146617fb060385dec15f617070b8b87b9c159208730bee85cf276230d751588c5e6419360e4b0fd54f44610020cbd042a829543dbe175d0f9e8ca8419193e118fbd8269a5c230801068a8b00418fe173f0b8b8225c2eba177b067d85fec1d0e08fb065887cc41a521f211bf0c37041a8127e18544828cc49c21f3d0b9e82d744dc20ac90b8382a1c2ef616fb0fe382a5c1d2a36e18685821ca4dc30a89051985f742f520873074a85c5c2ef61fc69270ced84151138e1987082a2251c317dd04394c386100e08870b7387cc415920ba90b9e4ed8619ce1ee704f385dec15f616fb0b838301c1c4e0ac90f98836a41d293e618b738225c6cc32c010f9e499862ef61f469d30c2a24100e08871130c98043e613c61868285b1c138e177b067d8391c2e8e2061872c82f627f4308bd1ed08ae841cea0e030fcc4ae8616da0d6d060548e861aaa0a0c9ed0c22f43ffe177d0bc1839d4123a0a5d070685b527d430c8905b085d84146126a186198fa046d820e129950caf04134d22a18fdd8362c13560b989a50c322418660eb30fdd829ec1b160e4b0fed82cac15463b218ff08392256431edb0425831ea46430a951600824f46a4317170bbd8339a724308f305d14a4861bba176305a6484861b163e2184d585e625c4308bd06198262c584238c09510c22f418660e2b1aa08b0861b160c23051189402704308650b9c4a0867d0223c09810c5d943f5120219a00832227f830cc10fcc4bf0619021f3711e049f0616b208589de0c28642f312bc18fbd82b9a67830b7b06a048f06117a0c3314e08288c4d82318107594a706117a0c3304098284c184636c1844583aca4d8308bd06198288c688132c1845e835a416d20b389660c8d0417020c5104984e306117a0c3304c587e2c14960d8b04258392c1a760c7b06ed8a90246830c891ec08b50647020e489aa0c22f418660e2b069582cac1b16084b0725834ec3db60a7b1520cfa041d66088b18c08284c68830a630bbe491061cb21fd89c20c2f7415912841869887d043f31204185ee85d7415912f818544821a418d20ac89dc0c5c1c15912b8186448d604186523818728824c27b0309e106984b6065802173c9ac0c32cc1c9125818644830cc18920eb298c0c222c1a460e129f40c7c2c12c60a129b40c3974179a1f3c9d40c235416e92a818bc582cea6503177b0b8348a062efa0b8106ed8392c1495248186c587aec3fa528818591820326103089716008fc06100e08870b7389c06196208b1054485cf43e7a0ba9071482b226a03177b05bd494061a7608129c80c331417861f989880c7ee4167121018451824941bb12e018443822c44c0309d105644e80615920cd106a04c8061b4a08e50bbc837e25803300105194d00617020e490fc58212c1a553001854583a2c10e5) (ReplayFast.packedGroup 6 0xcb094bac7f2c1be20b0890bac30cc1956087b075982494144a0818953ac322412c629a90ff185ca44862173a923ac3224186608711b5a85e2c10f623b505b7824941d6629a90b94896e2476b0a8906bc83a44196217fb0ffd85dec3ef6170704c389c54159136b58b8d825d24d6b0c891b9a827241c9132b58619838ac16560d8b0725834ec3d760a7b0ff1820cc7e6b096304b983aca6e6b2b350bc587f2c11112b358644830cc1256095b055d821ec1c920c25069287f241d660aad04b18314c3fc6363104194a8d66baa323586f28206c786b084b0f8d825d2686b09f10724490d610020a8916ea85dec2ff60cb104588224413a216d105648cf561a8208871eeac33ec11f52dd5944a82a226bab09750f8d8326c10960e4b0b9d87eac5dab1fe31b6ac38e42f3126d5960083a5275ab0975156ac326c1c961fab0fcc4f35615ba08ec966ac22f418661fff1072825a41ad20b69052b8255c17ee1ff706e7838bc1a5e0caf0757826bc2f5e1faf070085c041b7a0a69137287f4c10660e931e4a8fa546b2a1fe3069d82cec2e760d8b0bc58212c2e96096b070d87c6c2e7224e50432823341d660d93071a85b5414e935958619829cc1d6608650b9c8925412d53e958fdd821ec1b16178b069d87d2c1ad63ca912724f2561ac609631d8a892561b16389584d583662512b17070fc382b2417ba09d10fd44dc56152227158bae834a2762b0c89061985d2c1c56096b0fdd83acc14e60d9304b98397453ca1f090444821c4642a31010b9487d42642b0c890fd2839242d92096d0bb68cf942db209cf06bc83a4474c20cfb13f2c399c16ce0d2d05364cf9614d60e6b0bc58212c2e36091b1cf2c5b5412e929e59d72830aa63cb0b4b0f95829ac105216d9048849b9617763ae5862585eac1b3132e5864487e943eca0e4906e487dca49cb0c890f9c85ce419521f509072c32246e0a37a50bb087d842eae1f371a6c88d9614c629650f5d8362c12d60e190f9c4a596117a0c330fe9820cc170617530f9c825ac1ad60d8b0bc58d61410f638889a32c30cc13161f8b06c58212c3d763585063d8b2226f4b08bd06198ea945b4a200506898fa9410652da5845e85ef4734925a5962485c22734b08bd135282a0c434b1fd31f52c5eec1c960a2b0f8449a9667121f089d52c3224117a09b11de288014598a0abd1e928362c2f960a1b058d87aec3fa6083306c1825d411120ac1045685b527a4b0c3304c5838ac3f760d7b19228ce2411122c890644830cc13760dbb05dd85e2c10960c4b070d8206c11363a49072487ca411520de505b983acc2ea60c0a9de2c22f418660d130f5e820cc3d7609bb05dd85eec1b16178b06258392c13160e2b070d8226c145608891d24837c457012cc58644822f418662005055e886146b0a0d8b04c5838ac648a1fe319c482cec2e761f3b044485e2c10960c4b070d87c6c1b760c1b1d24820cc1c9209731522c7ca41bc932458644822f41d060a830fe9826ec177617bb0bc58312c1c960e1b044d828ac12ea088905608e9247b0b0b810f78839226b0b08bd069d87aec3fc63185854187f4a430b08bd06198b2143fc60a83043187f4c1d661ebb1e42c362c3f752c858619834ec2e760d8b042587eec1b760eb30ba987f4a6e0b0c89045e830cc18460a230711824dc129e16bd05f787f8c1a760b3b0b9d8362c2f16084b04c5838ac12d60e1b041587c6c3e1208891d24839243e5230058b94822e2400b0c331a6c85d5c141e383912bc820cc3d760dbb05dd85eec1b16084b06258392c13160e2b051d87eec1036173b044d828ac3e120889147c8cde41d660b6304668c60251f30c89045e87f8c3ffa0975059089de617020df106388392266f30c89061987fcc1bca09c9161c495e6117a0c3304c985ff418060a031fdc896e471720b810590825d416361f1b044d8362c10960c4b0fdd85cec17763db89fdcc30cc13161f8b06c58212c1a761ebb063d8f6e63fc62db98fe9837cc1d6525b986198b2e41b161fbb075987c2410560a2b04258392c2e7617bb0ff1837cc3fa52cb98be587c2269730eb30725829ea71732539131c830cc18e208890be5820ac1b16084b0fdd8206c2e760eb306f287fcc3fc525398644898e413920bc9044487b043f96178b04a5498e658720d8b058d87aec447309750bb687f4a58730c89071588122487329b105dd4e0e6191208bd061985df415b61edb06ed8362c10960e4b0be585fac14360b1b065d87aec1a560a4b041987c2411123a49072487ca43de20de505c0825cc13f20d7106294d3663ffe2c491cf88fd641c6e0a4f17144fd66191208bd0619829a4583222991d548358416c217610fb08395c2dae0d37050089a641d6630590bbe82b6c1b1608ab063587aec10660b930539825cc563209d9040c4c16672d2083305dd8312c2f561f990bf4837a42dd208d706ab85c941af20e91065885fec3ff6177b0fbd8391c168e2060934cc219412c623e8954cc22f469e20c32914cc3224117a1fbb063d8362c10960c6b0f5d87b6c1066177d0bfe8280c55522b19864482d843ec216d7051b834dc116e1ed9072e8355c1af20e91065885fec180e177b057d85c5c3dce2c01059e4b06615120a3306ce8337475520d61042b85b5c1a6e08b7050089ba43e112be98bc987e4c2ee123e9845e822e412d60d6b06c585e2c1a761ebb0b6d87f8c5dd308331b74c5ff42ef926e98619828cc50d22e6906c5835ec17ba0ddd1074821cc18e635a90759483a615121717054b85dec2df617fb075382a1c15920a910bae85cc4189a0c8c9cb4c22f4186617fd04c98a6a41d652e6986198286c16361ebb0fe9820cc3ea6176d0759825d413260d930b6a4a1a6117a1fbb063d8362c10960b1b0f5d87b6c3fa62c09041948ea62ff608f11fc84b6a615220ac89ad4c219412c61f5306054a6a610ca09630ff1822e41a7636a986c5825aa4d53177105844eaa619122aa9971483ac4136217089e54c358c119a0a129a54c5e5c2f6e0e7706bb82bdc3dee0db7063b8b1244b92)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa7304b98c8541671351386198a44c156637049489c22f447c60ac118618362c1316096b056d82e044d82177d0b8c89f8c4d4a25631e92820cc3fc608ad059d85b542f160e1a93f1c322418660dc50be285ce247c70c8906198c38c138a0dc505e285f141b121f890599897b454ba0d8b0be582c6c1a761ebb0b848f2a43fa62fed0f7185db41ae930e39c1c8298c6ac53f63864483a041d6209b106248253c3e9e25a491b1c300c1c062d639be8820ca6ac7338904444958e3d760dbb06c58212c1c563d250b9d8c9143fc52663845e87b3468860d951ee18e68c2eae0dcf05f787fbc19de0a0f1c1c8d1945b4a3da305c08adf414420d7515e88a0c27b470ac104608222440620d309cd1c3224594627230bb087d84149209370f9b8fa84538616cb05318bcc452c92ca386008314450623c31056585b2c2f16084b070d836ec7e852723845e830cc70461fd3041982c4c584608890be5820ac1b16084b056d87eec2e760a1307098fa04144626c10539828bc1d652c23864483ac4158238c29c11c32241b7617bb04258392c2d960a2b069887c24111208c104d88e30a7b8708bd060187ff44b8708331b188384a53870c89064085d843ec20a49049b8fa844d320ccb04e58362c1c960adb0fdd822ec5f8138c39ba18362c61870a1b0f5d8fd0e2daa08ad04194dd0e1912098b071582e04145e2e430419822b42daa0e1b0bc582b2c47020d310f64839225c870c8904dd836ec2f16084b070d85b2c2daa238114584d10e19120c3316d88c2c416ea17290bb082c6c2e361f1b044d8362c2f16084b0625837ac169616cb040d85cec18560bbb06988284c1c2608890fe987b241be61741058882b641bca0dc50642834e414c930839a548d9f45d593f038fe987e0c3d760d8b0bed4ec0e10023e61067d823ec1a820891065885fec180e177b057d85c5c3dce36609701c30ac189617ab0fcc4e80e3ef60d069501c22c4196209d116d44f00e7cc20e6d1a01c33ec16cd24038b6883502700708fb06a04a00e2fe21f089801c39741d1920038ff487e627ffb1ed90ba0822226ffb08bd197e8e5f42f1616db0bbe89b044dfa097506c185e0c126a1fd30f5d8362c2e96096b127249bf611360c4b05dd8ae2265fb08bd15be825d41636089b06c58312c12d60adb061585df44d821f090b8c828843e712b7d845e87cd41642177d0f8482b6c4afb0d8b0be54e5f63f96171b04dd888e43e113e7d8bb68ff042e11367d8644822f418661fff0f62827141b8a0bc50be282b5c3dae0b0f0f87828bc125e089f064f87e7c10be0a5f072f8357c16be0d890fc482ccc19de0a69198e8a9747a7a25ed06c585f2c16360cbb0f5d8d6143fa608330bbe85b6c1bb6178b0725835ac14960975100e85db417021709199ec35c412e20c529e9ec9d74447a1ebb04dd8362c2f16098b05ed82e044c7a1fe90481498f6117a0e930501839744fb9223d845e820cc1d260a03072e8a3741b16098b05c089f745fbb178b1beec36ac3f3127dd84a582d2c14d616d906b7834441af20e910f60832c410e217fb0ffd8301c2ef61f7b057d8299c2e2e0d670f738b00414da0e6d059e87bb41a5928dd84d587e6261bb0d8b04d587aec5ebb0833050187e624ebb0c0116ae825ac1b160b1b0b9a825d25abb201d04ba85c6c1136178b062582f2c18560bbb041987e4c2f262d9c952ec22f46b3a0c030baa8380c11aa08330f5d826ec2f760d8b0bc58392c1316096b05e5833ac14560b8105fc8b6762ee2209c9acec22f44bda0d8b0be5823ac14360cbb0f5d8d6141066177d0b6d8376c2f160e4b06b58292c6e3a0b810b6a822b4413b17090510834841671371d856085b043eaa0df906294cc761246336d1e76897b41b1617cb058d834ec3d763ca90fe98bfb44d821ee30b6d8376c2f160e4b06b58292c1aea201d05c082b042eda1708900ec24842e420b3897f6c22f419a6177d11f485b6c2f161f4b06b587d441c42173892f6c22f42e96096b056d85df44d8208b90b9c85c6417061f510fe98d8c479513ced845e881b41b16096b056d891b42efa26c104ba85ce411360b83062582eec3fa5336d845e85ff42e4608030419835bc13760d79074885e2c19620ceb0bfd87fec17f2177b0fbd8287c1c8e0b470b928910248db08bd0bbe89b042f0617389036c22f416360d3b0f5d8f2a43fa608330bfe825d41b06177d0b6d85e2c3e960b750f7188fa412421f509756c22f43ffe2cd506ca82e543f2a0b7d06eb85f5c191e0e8f054f8277c17be17df0fef828fc1c7e09010f80826f415de0a6912a68bb34585a2a3504918e0347dea0c330fdd83acc10ca32349316c219412c61fe30f9d888b618960c1b06f24b0b6191220cd1ce68cad41c920e250612827243f920859159a821ac2f160d8b04dd8396c1976083305568314a739b1f59042c82a8c10d60d8b0fed4bb3616521fa5191a88334499a09230fac82dbc1af20e91198649336669a09630ff18f0d42e7520cd8619825cc124a374d8419821643d760d8b04354cd36549a0c3291a6c34a43ff61f7b04c34d53617260eb292a6cdbd412463e0d059487e94646a0c330fe282dcc789a2a4d87598fbd43f75224d8bbd85fea789b09f304b18b63410e2378d0bc5820ec1546082519c68387a6f1b0c890fe5835ac600a0b0899c6c2a24146608f11f464b63615120a3311da82dbc104a0e1f19468fa3615920a871c4685bec152e0e5304394ca361522175d069483a34170e0afb05d34e23614661707054385dec2df60e97054b8b00410e60b5d0f794cc3615120cb10bfd87fec2ef61f7b0b838269c1592175d07464f83619120c331b5a85e2c1256083b043d83924701a0eb305518389477e9380d845182dbc1af20e91072e832c41d1a3e110ffd4efd610ca096306f285fac18360d8b062585d2c12d61f3b045c8f2a43ea13ef586c582c6c12e936f5864482a2418662a350fe28cad44d6a0b290744891d454ea29750bc582d2c14d6087b10ba838441d661ed9051282dbc1c3e0d79074888ed44752) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175104e687e6419461ef905924c31e6e8e0d8b0f5d8bd1e3ea61fd29ba3c32241c56086b04b5839246c8e262d0ff1896e42e7617290425822e41756085906ac87e626c8f0c891423837941036084b041582eac3e121729045c89f043f312847864487ffc13f22649045c85ca41ca217510f8487f2c1056178b0425827ac3f360b25065182732630f0c890619820cc3d7609bb06dd85eec60a60d8b0bc58212c1c9608710715821ac12d61fbb05e58256c12f6081b0b9d828ac3e122607072487e942e520de5108383acc12c636490ff14841e186617730512832b42ee126078644830cc13920dc906f283a7410ca0eb30fb9825b43e4616df0f6a8397468d52ffb86198ebec10661ebb06dd82eec1b16084b062587eec1036173b0bd58384c14263e81075982dcc4df736d506f24ebee19120c3307498eaec40f6277b06c585f2c1a761f091f4083acc14f60e4b0595881224ef70c890619838ac12d61fbb072483acc3f4a09631f4082cec2e761f3b0bc58212c189609eb041582eac18361f090444837942e5209f9045c87e641ab20b24903dc3224186621bb06c587eec1d6608651f4085cec3e76084b0625820ac1836088904e483792437717cb065d8baee11120e7105388314a75770c330739829cc1c260e9d059d85cec2f16084b04cd820ac101a08890b6f821c44e771ed5072e88eaa56770c33151d8e4ec1c263e8105398d3ac6bb5393b864485cec1176084b0725820ac139608890f64834c254770c89181d8fa041a7608bb06c58392c1c5609cb16a04c0ee19120c331aed8362c1c561fbb072483acc3f4a238104b9888b43d9535db86198332c2fd60d3b049888e041a620e130509834e414e60de5056c8d28245b71fff0ba68856c41b628db186d82f7a51b72e2105c04c36e2f9a0cde906dc22f418660b751cf982c6c3e36089b06118362c10960c4b0fdd85cec17763e811c44820ca42b71fff0540838dc5386082d0bcb4e96e117a0abd0b5e87af4137a0dbd1fb18a22473e21f0904448e46c2fe20c8905c08c32c52d60b610bb087d8411c20989041889a644d361f930bc98e5a42ee21fbb06c58372a4d370c330fff820cc3d7609bb06dd8362c2f16084b056d87eec1796099b0fcd85cec47820eb306918eaac3fc60d6304e6824343f3a17e90bb84e46e191208bd061987ffc18061ffd1ee1820cc3d7609bb06dd8362c2f16084b0fdd82f2c3eb6097b0b658206c3f36173b198487f8c1ac6096307598dbac17020b610bb0830c443d609cd0baa8874a43d70cd50bfa8db4c2ee136eb868087bc46fe53aeb85bd823ec2ef60cfb06738225c5b0134eb9e4283aca49d70801065e8f98419f608fb0f938399c16ce0be706a085eb413fa1fa1069687ed419e9356b845e85ff410062d6294b5c972c4b55316b84cd85e2c15953e6b8b838221c2ef60cfb04b38399c7661326b84198eaac2f760cc110294d1ae7f562f811f30833ec1cce0b6719d54feae2e0e08870bbd833ec12ce0e6719d5c34b43f5923ab87368f00c12ce328117c0496ae46560e7714448e7c43e12088905c0831c41be237f29d55c20cc120609bb0bc582f6a79570cbd0f6a8397446420e3d067385b9c2ef60cfb0bb38379c3e4e0a1d04fe8310c11e9232b8644830cc645609c506e2837942fd6081b06c58212c1316082b05d582e0454573fc104444c8ae191228891cf887c2411120b810ba0831c46fe6172906188332c2d9609cb06c58212c1c961fbb06dd822ec5532083292e5c322416c217610fb0829242f2e0c31066585b2c1b16084b0fdd836ec72d208329665c22ec59620d309265c7ffc3fae0e2d071b4c32e191238f31ef98998c76960a491d194ed2e6be63bf31aa582e041716178b1cbe4d52e168217410660825c418e20d7116254f92e15120887043382b2413a2094c9525ce1041679324b845e85ff42e46374c9625c322418661fff1bf987b14138a0dc50be287b5c3e1e092f064f87e7c10be0e5f0f99839dc173e0a1f0416829a466e60e5d140589a2c6d170d8b146e49a2e117a1fff0ba5825ac18b60d5b046d87d44125a0add045c87e8c761617fd0f71820cc48720b749d85c23b410020a351bee85e2c14d609d906b7835e41d2217251079835042da21f310bfd87fec2ef61f7b072385e9c168e0e5904a682c343fb1280b86f28206c10960dbb169987f4a6fe70c8915948392277e70c890fc48e7c451122e289ef9c2b34164639f29af9cc7cc75e60b809cf9c2dd453e7215107094c7ce13160d8b0be582c6c3d7622390b844ebce117a353311794cbce2f16099a9179c7f4c10660a0316998b80c2e1138f384668f2a442a20b749079c2dec11f6177b067d83a1c74c208f11b594cdce19120c330fff8e8cc3d8a09c506e285f1415ae1ed70f878327c3f3e085f072f82d7c1b120a6913ae89acc10e220731c39c36ec1096081b06f2481ce15120833074987e4c143e0e5d1e01832744fca0cfb04438361c2dce0897160082cf417ba0ac905488dace3e4a0d289359c22f461ba08bd04c582e046a661fd3041985ff414062d330b8487f2c2f16094b05a5829ac3d8216d906884ccce1672173906b187d425a67176d1d6a4d4ce177617bb06258392c2f56089b0515825d47cfa1fe91fe84e8ce191239f114448b8a42ec21f610500826244d32088913e98362c1b961ebb15f4820ca4fa70c330fdd8e5a41d6608330691826ec2f160bcb0fad825ec165a21d38fff85dc418ba36d3851287dca4da70c3304b189b0465a72b21075948b4e117a0c330fff8d44c12d20d6905b48255c3fee0a2f0717834bc195e0eaf04d787ebc1c02170105348be4c60a60833044485f2c3f96082b06c585e2c1096174b04b587eec1c36173b0b6a8f2a41b2628f112724a14e1b160d3a9829c5eec40a70e4b0515822225f270c8904388c30c1b16174b0715825ac3f76329304dd85eec2f160e4b070d828ac2daa1f090738839243f4a172919604ca4e18661fd3041983a4c115a16d5070d839742f161fcb059d87c2479521f5306f883acc3ea2) (ReplayFast.packedGroup 6 0x1f1716c04cefe100217c11edfc350416f6177b04fd82982737f0afb0f734a6fe3ffe173b045d8212c1c961f1b042d8cafa757f175d18e84aafe667a0b80995fc25d4139922bf840085c5c112e177b067d85fec11f60cb1105fc22441a813f3f872e8903a5e7f0d2105108c4024e7f1f3d1a90821ca567f0ddd0b9e4ccfe2ef61716919fc22f4527e0e010b80836f410fa2dae949fc22f4186632df12ef8bf7c71be0a23071185af4177a1fe31777834ec2e760d8b0425820ac3e1208890638895ba5fbf0c890bb087d84126e0a0106808e96c5b5e0a6317188a5924bbf0c89045e830cc184638df0bb087d8414020d011d2d88d945b5d32df845e8365412021f0104de87ef46d2d38df962487c241112385f06388e96c5dde0a631a3282e041a420b2105108fc0c2ea62c5f1f2f8362c12d63a5f0f9c4f97e18661ebb0419829cc43753a5f8619821ac3f7608591e2fc228c1d652c5f8ff185cec109634b09c2fc30cc4c3e2e9f1f4f8ce5c4c5a0eb31b378264c532e174106608cdbc10d60adb042c89b041bb21fe310cfcaa0414d53e9f9877832225d3f0c3319258a27c16e61f591324821ac1b161eeb0f5d82c9413f20832944fc3224117a0c3319cb8d07c1b160e2b0435825ac15b60d7b0724821642efa26c10fd285ca4115208a3065c83acc17060c0a930fce3bc7fde33971a0f8362c4ade0d231b774d07e186617eb0f5d83794106608651c444ffbe117a0c3305b98dbbc1b160cbb0f5d820cc13f217fd062989b4c1ae22eef1a328a5947ddf0a2105c04bbbe50de35e69b77c3224117a0c33071587eec4ade0e49075982af42e5226989c77c322441de30ef995a8812241df0c3319cb898b41d66366f04c9895bc66df0d8b0bf58d6141bca1fa51bf9495be19120e2b04b582b6c1c9226c10fd28c0126cdf08330f5d826ec1b760d8b0bc58212c1c56097b040d8cb941bc9286f845e830cc2e021f011ed78308c14461fe30b9d8212c105628029ed7cb12450052daf845e87ffc7f1e0d95072a8e2bc6bce0d6905b48255c3fee0e2f065783abc135e0daf0fd78fcdc596e362e9c57c3224117a0c33064085d843ec2093704c485df458922699056d87b6c11120d8b04258372c3d760c7b041983acc115a35169b17c3224117a0c330fff8d79c12d20d6905b487fdc195e0eaf04d787ebc7e6e0e891ddb82194759e2dcf0419829cc1d663c8510dd4b73e18661ebb04dd8c14c1b16178b073887eec1c360eb30f9185b52759f2a51061985d34569e30530444820cc2f961fcb06c585e2c3f760e1b07598364c1ce633f7056a4ad3e191208710738837244a9e0e931d274953e186608330f5d826ec1b16178b0fdd825ec3ee60eb29d27cb13c115e0acd056a8bf741c352c4f85fa8397447560e9d0b9787b3445a634a89fc7c3224117a1fff1b4b836041cd2096906b482da414ae09570ffb838bc1a5e0caf0757826bc1b5e1faf1f9b83a242d922cb71ddb8269410ca0da504178da2c19120c330ba5825ac15361fbb07598a03c106609bb182985e2c10e20dc904bd87dcc3e4608af04b683974541e20db0b97830b4481d2a0f8ba687b8c481e172f1c7987b3449c9240f874e87b5468d5280f861983a4c14e60e7305c985f3c2d8a3df715fbcb80c111133f78f6682b3463c93df78644821c43d923ef70ff1887dc63ef2e030f84487de2de234f69f7bc5cec5def084b13db4dbde2d8e1ec70bbd87dec2e0e171704138be044da934f786b1834e413ea3d77106d8384c2e5e0b3b074e85f342f16273b04cd82434115d3d77840085d344f6e084b0b65839ac1b360c310b6c824342f6e09cf0457829a41af21725072e890d41d222dd510798f1842ef60bc10bfd835042da21f3093dbc2eac3f313bb786f285fac10360d8b042585d2c12d6082b06dd8cccc11120833159d85b344cc60871074985d34115e172f074e89cea596f0c89061987d9413920d25044488f5c2f953f3786448c4dc10661ebb0bdd8362c1c960e2b04b5828ac1c921f090fd285ca4167131378644830cc1d262037044485f2c10560d8b0425838ac12d61fbb040d839243f4a17391f9a83792406f0c3304388a65c60ae1fc50fb2827e44bae23d786c5825ac3f7628f10b9c4975e19120c33066585f2c3dd60d3b0f8482c9451ae0eb3043d829ec2f160e4b06b582cac167238d78b948392251af0c890544828cc13e609630ff185ce412460ca3056c835ac115e178b1c46824ac5f020e49059485ca415920c310bae85edc15220d29074385e1c2ef616fb0b8b8365c58021ef304394c15e1866339707598219412c60de50b9c8daa42fd53397864487eec14f60d8b072585fac16563e2694cbc30cc1b26097305c98b49c2ee136978644822f4186622db128b82a042ec21f61049b826242efa2c49134c82b6c3db6088906c58212c1b961ebb063d820cc1d660d931a8bc2e4c2ee125178644822f46bce0b951373825d41636171b0f8d8226c1b16178b04258312c1c560abb040d830ac17761f090444820cc40920c890619839c414e209c906298379414e635d49af3c22f418660b8104c58e7c41b160c230511834ec3fc526e78644822f418661fff04ca85e543f2a17d7074782a7c13be0bdf0bef87f7c1c7e0cdf17fd8c61c1d2634a71fd3886ec1b161fbb07598219468ce0de504e4830941c4a08890fe5830ac2f160c4b065585eac10321f989a33c7fac1036178b042582aec10562eba9fd3c30cc14e60d25073983a745d4e0c89043887b244e7616df04868266c2f160dab0ff582cec594d2ea78444820ac1856084b06258206c2e7617ab1653cbb541bc934a78644830cc6c4e0d9304b982e4c5a4e1771044485f2c10560d8b0425838ac10363e269693c32241b960bcb06c585e2c1c561feb1f13c39243f4a0de49b13c322418662827075987eec14f60d8b072585f2c16563827902487c22504f0c890fff8219412c630c7044485f2c3f96082b06158362c2f16084b0625838ac10d6096b04f58206c3f36173b0bd5839241bca1fe31324822e41ca2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebb0709829cc10655c91869d8384ad92308972cc08f982e9230a8905bd823ec2ef60cfb0fe38f98491230929074a5c2461b3250918619826ac175617ab06c58212c18961fbb0b9d82eec14267b118709820cc3fa60df31c445cc46130e0d28a988c92543f756311861982bac3f7609853688c234c1d654d11861985b4c95c21ebb06c582bac3f76786104c252446134a0e6531f0820bac22326e5041950446105e7e11937292b82bc230a8904038221ca88176118fe382ca47f2166118bc5836ac1b317a1185c999044c4220832a508c8f4495c172118439948461bba0b0ab108c26ec2f160ceabe08c2004151208b1065882b443da27380b208c7d1417260a2505fc560461d66681184b18e0829023087306ee839741679601186038e6fc3e797fe18400820b411620cb10b6885c441a8167e1861987d14184a08330fe98379417260bf3075958f8695c216d33d9087aeabbc30a830bbe5b7863d760dbb05dd8362c10960c4b2b705e7861a76173b045d8362c10960e4b04c587c6c13967ae0af70c3acc5642177ca770c3884126176e18fe887ea2adc3098b0b658226cf5c30b812d70c35d412420930a570c35142da61fd2a970c99842ff562e18b9e83a5413ce16fb07135b386144e4ce1857d8301ae9c30cbd0b7a963841a0609fcbc70c26a42e7958e1865e833d4148616f4b870c2eec106550e18f88832c2c1c30a8905bd823ec2ef60cfb0bfd8221c19620c91056451d8615120a33047d8ebac19f61edd04438225c7cc259810564575862f6e0d7904e7535862f2e0d7906ab555861cee0d7906b75158619120c3304e287d7c19160de4b8b0c7fc42da621a4b0b0c322413160e2b2f30d6d0417016e618651827629cc30e313b30c332c2d9609cb06c58212c1c960adb0fdd82eac11766e412130c22f4a4421f9935a08284ce8c317990401991861306177ca230c3794f0c317a507595618613e20ba50742521862f860e74b830c7b3419bd50618715834ac1b16084b04d587b6ca4421f98bbd0c228c2db157a190908262acf4308d10f64830c2f7430c630bbe56e862e820908b5d0c31ecdc814ba1866587b2c1b160c4b0fdd8306cdc820de4b6d0da68419114da186448352c199617eb06188379417920b10b4d0c2f243d920de51fd882422c34308bd04c587e2c14960d8b04258392c13560d3b063d8376c3f326e412550c5df410060e12a950c22f4e1420d3105f082e04d943098b0fc58292c1b16084b0725834ec18f60ddb372089942e14308bd06659ad041b160b23139857c8650820b80b790c27a41bc24d410fcc55c8614720de90b6c51c861c560e48bd90cf74413095b21b990821dc1cf20c76b990c25e41af2096eb190c2fc413e20b8110109e48413154d2186bb825e415dd55219b54826aaca4317cb1f1897882f2430d8b07388e9fad243172105c0524861c560d2b06c58212c13561f8b2310578862f960c2b06c58312c131666218bd5918862f327a21845e8386477824a21be8085df2e44317230bbe54886117a0ac32ca0508861c960ddb0bbe5708618660adb0f6d8362c10960d3b063d8fa0478be26a0b410c27a417014821845e830cc18460a230609500861006177cbfe0c37c43e115fc18bd59b1043e114fc18b9a82e02ef830c8907158356c1c9217290554833b2d78317cb1f1899d02e7830c892f608362c19960dcb0be582c6c50620d3105ba835d4124208c105c088084149617290725834241bb65f410bb857b06191208bd04c5838ac15b61fbb07249b904c98216cb04e59ad0410960e4b0f8d822ec16ea0d7505099d3063ffa0e830bbe59306191228310698821442e520b81046085d0416ea39b106845fd06179a1f3eafa0c22f416ea0d750baa82cd42ef96741845e87b0c1986177cada0c21441c916b4186658272c1b160e4b0fdd822ecd2817d4186c5838aaba83095104985b5062dba0a08a6a0c2eac67a20d30aaa0c5e641d663c8504d55e506c0823e60aca0c270c2ef96941b7208384a92830897043985b9c567d61418400832f43ed20ae907025b90618661f0b1b605d9063f760c7b06c58212c135634b104f487e6294833c5f0ff15c9063de20b80a920c274415122f9105195f1061ce22048ae20c397411196c418625830aa98830d8b165c5d1061a6a0b80aa20c2b243da208b0a220ce6fc180d7841843287d4c70e61fd2a420c2a44191970419840833d4c0830cfb0f9350106467e16eebfc0ceb442e795f8186c58212c3f76173b07598228c1c254781a4c083502f7030801054482dec2e0e738186a085c44159163818b68822c287030a53075187bcabb030a8904438311ceb03365105645560614660d29059e83a945b2159818fae821cad3030dd105775260615120b7b047d85dec19f617fb170057a06117a0c3306118288c3fc55681845e87ffc2efa0adb0b6d8276c1b16178b062585f2c3d760d6b05ad8336c14b60833100e8bcfc2e12488104768ddfc15b948818b96824b2e10308ad056a54206117a0abd06fe8a3fc45fe099f11b1887fc4b56083105348d5acba021ebb05dd8362c1896098b0bd59f40640060b80ae80c22f410660e930bc98280c3f260a1f074e885fc173e5c010b788fbdc3fc61fa311bf8da2c1002098b0ba5825ac1702333305a0830641a821fa1075a85b4454fe17a1067d87beab80328dd06c58262c1a360c5b06ad8236c1702092d1cff8dffc1ac627ff0ff185d042e7638310b844dffe3ffe3cd493ffc7ffc1ac61f4d0ff182cec2f16099b0fad829741a1939ff845a8358c7dee1fe290ffc37942fd6081b06c58212c12d6082b179f87c2245ff3f7f045e87ff47b860d550f668a97251ff174d1ee18bdfc7eff275d18654bdfe2f9a099e9bbfc358c16a223e89dbfc7c24111217f1155f48dfe151208fb1d75833ec17ba08871f308c5fe1aba0ac890bfc7b541cba273b0678893aa4cff315107094e9fe2f960888953fc329c7cc20df506ae8f92a58ff09cd042587e6a48ff0e9d0bea833d250ff0a9d065a828742ece1f670bbd87dec19ce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x58a90bdd99022b3530c3305c982c242f960a2b06c58392c15b61fbb0bdd9bb229d535ca9295491aa41a4231f6a354daaa41b1609ab1c805aaa615561f19061c8a4faa55308bd05c18bf4285530cd70b628235ab9530d19285492844b15208d317e8592a617760c4b0bd58e402b15308bd061982b6c3f767688a854d7a042e76084b05d58e402be5308d338c45bca63fe20d84a794c3224d452098104d8836c4129e5e29063c994a4ac5266c93194c30cc135617ab06c58312c15b61fbb05dd9bb22ca537a112d648366413560bab06c58212c15d60adb0b9d9032417095e29841982eec189617ab3364558a6b5920d993544826ac790a2580b514c30ccfb920a81049b97f2418f20d9904d582eac2f560d8b04258312c15b61fbb0b9d82eec10661fd320649b442c053178d05b1500a614ba0ad5060657f2618665ac9063c83664135617ab06c58312c16d60adb0fdd82eec2ef256893d0883acafb9375c9063c8366444a25e80bae4c30cc8d924ec9063c83664135617ab06c58312c16d61fbb05dd85de4b6121fd2b764d5a241d654ec9858299d24f4224d10b364c31e41b3146c9ad64831e4fc215ac9845e830ccee920c7906cc826ac175617ab06c58212c18960adb0fdd85cec177608330fe9903241d6670c986f985d4c6dd21fe2a064c22f418660a7304c9977843fc57749868f85b141c3d6749864492e24ca920af9067c8309410660e490f5d85eec1b160e4b05b5828ac2ef209f1058459526cc926149046995e242f4a0d8b057587fc42f096149868f85de416d61f6b06c58312c3d7609db2b445992618667c490bbc82dac2ed60d8b042587aec18f6354d04195f12619120c332bc48362c15d61fbb075982e4c106609bb0bc5833ac3ff20a71072482e9413e216d30bc25be261466171705cb9e642af1317cb0f5d820cc3fa616f9044282c2297130c330715834ac16560d8b04258392c3d76176b053d820cc3fa6177905c99b442b313476104ee8ebaa9313177b16ea5c626117a0c33069582cac10960e4b0f6d829eced1320710bbe55a26117a08330fe987e4c2ea6177cb544c5e9411a62481318854a26117a0e6906b482da42ed20a5705fb834bc135e0e0106de997c42d926b090619831e41b3209ab0bd58362c18961fbb36f882eec105e1fd30b6285f3cb6137a1114245ac2619120c3305199602418f20d9904d582eac2f560d8b04258312c1c561fbb22048206c2e760bbb072483acc10661fd304f9831941be60e9306f287f8c3f8a0923074a87f1c104e177b0fbd85c5c132e08733e04c7d743de55c09a204839941b16082f0f5d9902611a61fd2a204d034482a20dceac04c30ccf42250090572926c2a0130c89063c8366413560dab05d585eac1b16178b04258312c1c560bcb040d830ac17760e4906f2820cc3e520d9313545b7c619120e2b0575961841c9165f1863c9b5c4dde25ef10fb28925418661fbb07599c2442e9a52f0af78d4c44ade16ef1bd0885f3c2d8a4110ab78c30cc1d666af105f989b943fa56af186f28206c10964850a978c322415120c331c4a8362c1c56415131888373c105e16c50be783664184a082506d582eac2f560e490bc58212c18960b29041d85cec17760ac90fe985c1c110e0df30bbd833ec3fc617fb047d96cc415456d71bab8935c6467e0dcebab8c30e4c9625db12b38909c43f8a2f47064482a243d76305306c5827241c5640d107249d8441d295671861983acc3f760a7b06c58392c2f961ebb0595978c410654271924a89b94186608330fe982fcc1bca081b1a338212c10562c390f84521c618664a3106c587eec1d66663106f28206c1836084b0625836ec3e765d50bdd8c30cc1c560b2b06c58392c1a761ebb053d8b6e414255db18619838ccf4224ed10be79c244186657910bdb9c6c49363097330885c6c6d56277a104e785c941d3a172f056692444115e0e9506e883a44144e4ce10f985aac619120c6b05358362c2f160deb0fe587fac13761f0906f2964c43fa564b1b098831ccf42217cf27688d64479220cfb047d934c4e1225b31045792d443f8a172504e785b64cc220a6aad98c20042d9a0acd0bdb85cbc1ba21f310458827043f420d40a698c228c3e4609cf045785c9496a17931a948830cab2630c850f948299292630c3305b9825cc4b856131bb1887f149da24e30af18c322443763826a718c9254b1a17631abe893b44f0616631861982fcc3fe65a318fe98d8c414254a318644830cc2f9617eb069d87aec3e120de5050987f4c3e520c8506f99f142f0630c890619963441b1617cb0bf587aec3e120de50fe987ca4190a0bf33e2855f4615120c33051993b44dda2389506c587eec1d6609f334e885f3c114a08730b8b82a5c2ef616fb067382a1cb3a338410b9e5a74619120a893b68825743e7a0ce70bbd85c1cf9a16ed1924a838aa9da3174d38485db4619120a890619828cc1c561fbb0759827cc10e60a970b7d82a1cf9a30ac905948392414e20df9067585e2c3fd609bb33f05634618661fbb0759827ccdea20e952068c26941cca631104175bd4614661fc7071385dec2df6171704f3821ccd6a3095d0f9e52d46151234d105648359466a262e0bea8d394410015d518fe9837cc14254d518644830cc199617eb069d824c41a620de505098384c19521ff31a50505461866096b0fdd96042dca31fbb07595394611620cb10568882facca31fbb2328ca14c14257a5185cb9c842b4a30e1310cf85b6294a30c890f5d8c14c1b160a7123905f14618660eb30fdd821ec1b16178b0bf582fac14ca0de4ac28c362c19960930a428c2eac1b3170518b68882faa0a3080104589438415a20d40afc8c35943da20e953670822c2af231ecd074e85cba8f230c3305b192902b7230de50fe982fcc14c9739186448366413560bab06c58212c2e960e2b0b65823441c9217e106185e64616160872acc8c5c1c150e177b0b7d8339c152e4191bfc0828cafd230c332eb08366413560dab06c585e2c12d61fbb05359a0441d6609253bd054a461a76) (ReplayFast.packedGroup 6 0x9fd0fea92ee28a0b091905c05e4163f424204ac82c262c15561fbb05c09b9041ae2088915fb87f2c10560c2b329085e2c10960c4b04ad820ec1576173b0bd585e641ae27c04a102c21841a817c05845e8300417d220030b60827a43e3209830ff18284c8b720853055187fd41d596005845e87fc43e1217cb06158362c1896098b056d85eacf7f31799048c8346494414bf985c09cfe61632177ca9fcd8384fab163f985e182ffa87f30bc3059f5f7e617860df6aefcc347419bd6df99ce885cea9bf30d1d0f5f5d7e61a3a0abeaafcc22f418660d9505ca8227c2fbe0cdf053a9f2e416361f1b044d8362c10960c4b0fdd85cec17767b10a37cc30cc10661fd32b2c82e4c3ea632d2a97cc7c8ca4f162f986fe827f285f31799048c97c82b9f30c7f0b66837da99f30c8b0faf827fc14de0eb7059f831fca5420df6a47cc2c0c1aa570f9845e90de42f320b190fcc85fa42ef96f7984c8834a29ef30cb5060e5dde618660eb31369999428ef30a5904dc5ede6117a0c33068982c4c17a57379b650822f2a6f3092b31bcc5e2c3e95437985c082fa43f315d79845e85fa417d22280babcc30cc3f166ab904258398c9b71597986518384cfcf20e0cb8bcc2ae41cb15179af5c8384ac2f30e1305069f9e665e60b3aaf3cc364411ba0d28a73cc28cc2e0e0a870bbd85bec19ce0a970b9e87cf41bba3290a93cdace4ff7162798fae85f347cc17c798bcc82d141a620b99049887d04c2c217e1040c5e1e6198a1798ac3cc2dd42d821f98a43cc38b46101707985288314416c5607986c585f2cdf517fb9b1dc830cabf730cbd065a85b7419ea0af50b9e85c0c19ce09fd0bbd8379a97730eb506a05cee6cab26c1920c858ee6db720e332edc5f6e612ba1ef2aedcd2ce411796db9bc9c98ce29b730c7b07595d6e6f3c208c10698596e6d8321f3ca2dcc30cc14e60d7307565a6e63f760c7b06c58212c16360d3b0f6d97ae6ec720a12b75cc262c3f160d8b0425834ecd7420e12bd5cc20b4d832173cb55cc262c3f160d8b0425834ec18f664b8be5cc2c6c3e360d8b042587eec2e7664b9b7208284a89730a89065885fec3ff60c070bbd87dec15f617070b8b8261c134e1ee7074682cf43e7a0bdd04d69560415916b3996429ed629673177d2a8c9194415b56339845e830cc1d66793106c582b6cb152177d04198d8c463017939845e87eec18f60d8b0425834ec3d761edb17748384abc73082d262c9b064d6a17639845e82dd4e9820d74a31cc5df410c60eb2ad1cd4f64e4720d8b3e1c5c8e616360d3b3c988ea04f6b17c39845e830cc15b67fd905ba87c6c1136084b062585cec17760a130fe9820cc1be60a832c545ff66117a3dc3046085df41a6216cb04e58212c1c961f1b045d835d41d060a12a9ecc22f418666de13cf0820cc1c260a13053985ff4aa3165d9845e87eec18f60d8b0425834ec3db62650a8ecc32f414661f130649821b2bdb30a33067987c941aa576d98bbe95b6610c60a12b36cc22f418660e63063183acc6302177cb96cc3974186a1facb16cc89345ba942d986ae87cf2f9b30df50726573662ff60c070bbd82bec2e0e1ee72ce8513662f6a08e304a65636615120c29200c52366100208b128708900ac1b30a3306038f24415f616f31b6853d6616f617071d0055d661b2a0b95053a51d6642620d3abdacd546414255b59864482224f8821f08b9acc339c6a027b98b1acc7d0c2dea23b0beacdee64a0a21f3d26acc5fec65024298aaaccaf04132d65598b8b82a5c2ef616fb0bfd8339c150e2700a8acc362c10960adb0b9d8384c14260b233dd05d9661d3a0cdeab2cc22f487324659845e85b0c1186177cb52cc5c5c112e0a970bbd833ec2df617fb047d82a1cf8214c598400832f414660dd1045885fec180e177b057d87d1c114e17a70b8b82e5c144e1ee716009b662ef3330530f849294412e27240bdccc339c3dce177b057d85c1c180e7c10b1ccc7b54b8814399841987f4c3f262630b6ccc21ccab320a553a4c5566615120a3304398377416ca0ce33a4c82cf4df120e9506dc8dec4d63255e906fa87e1412522434b34cd546489320d8b069d87aec3fc60833049183a4cc93142998544828cc3eba16f32fc882b22e9330ddd067183532c9330ea53e0451266191208bd0619828cc1c560adb0fdd835ec1c92177d07598319413e617530605821cc19ba1f5d059e56c663ee25580b58cc2004197a08e9067482f3c1ba208b12970826e2da3308072f0882a4419615519845e830ccfc320eb30fdd831ec1b16084b0f5d87b6cbbc21fd2bf0cc22f41866086306f985df48fd21fd2b30cc30cc12d61fbb07598258c10ca08b8b90cc7cf42e7a621984ae8b64284330c33056d87eecdd916c198f739106415f616d10603822c288330ce70f7385dec15f60c070458832c413a27b80a00cc28a4c0220cb0aff4c5d4c1d656fe986f385dec2fcd77e984008224415224780a3f4c8f4415b57be9a01087f8ab7d30a890b8b8225c152e177b067d85bec2ff608fb0543937a611627fe11300557a61ba20a333d74822c42dba17fb060385dec15f617a70b8b82e5c3dce0b4d1600821cc2e7a09ed05b282c2af5d30a3306e8822c42ff6177b058b85c5c172e09d31600821cc16ca5210ba74ca914191154e9845e828ac67120e4b054185eec3fa548e9845e830cc2f96082b05158362c10960e4b056d85cec2f7670c90fe951da6117a4f2928348375c191e17df0f8087ef4186674693ba4831e4a8d20b932634929a4acd20eb30fdd821ec18f60d8b0bc58212c11d60eab0bb587c6464020a7119cb559a61866086505f987c643fa623d10555529a618660de50bf58362c15561fbb0f8c9e1041d654c6984fc8afdae8d30c793234551a6c9520832b234d92a495c14469bea887fec63a21f7b0bae82a44e6215069a3d4820cc17760c4b0bd595ea2df530c890758826c4161157a9863c8e402cf5317230f6c51ea619120c79275483ac41362094f2cd48243c2d8a0d0f068c82c249b5317cb05158362c1c96))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xeb30bab8346413e65fd5066b821cc1cca08a5306292d42e56b08bd06198284ccc4a26d30bbe82b6c2db61edb06c585e2c109617eb0755831ec88c21f18b85ac22f413560bab06c58212c15b6173b331285df2ee6b0e91289a97d544fc216e90bae87e643e7a09ab057387b9c13ce0d8b0fbd82bec2df60adb05a38301c1c4e41c50fec87cc41d2a0ab90bab544d610020ca505528e38479220cfb3a6a538d610020e1335a0834ec16763ea106c585e2c2f2e0adb070d8266c14d224cb20e285d5c12f25fd51600980d4106e419106739cd642ef608610fd08cf02c06b0e0d30bc87cb415a95fd584008225cd4b20cfb043087e84700547d58400822f49b8a0d5726aa8384cd6820d3b059d85cec7d420d8b0bc58212c2f2e4d610fdd82f2c13361f5b04bd820ac17560dbb05348932c2f321f990b748380c2fd20a0305068235c106e172507489e354beaa2c010b8b8225c2ef60cfb0bfd9d35611f61f31065887c84840978d5861990aa41d6e0bd3046987c74150a0eb310e982422beab27e10bae87cf419ce0ae70f738279c2ef61f7b057d85bec1c8e0b4706038389c17b21f3138bc83a529aab08bd06198348c2ffa08030fcc826ac175617ab06c58212c18961fbb0b9d82eec1d660a1306f982f4c1d6d6655b62a82c74f4ab08bd312a8384c73e6173b07018bbdac4ab08bd0ffe8200c55aa0b74b62ad5f94c0a94c55845e911541d0609831d8851156117a0a133e5c85cec1aea084b0bc18a742c0ab08bd3f4a9ae5414267cb90b9d8212c175617990bc1835d4113a0eb6b5cac22f418660e8304c18218c2f3209ab06d582eac3f560d8b0bc58212c1c961fbb070d85cec19360eb30709839d43e4677c4bf4ac22f42efa0adb0b6d87b6c13b60d8b0bc58212c189617cb0455826ac11d60a1b058d87f6c1a760eab05ad8336c18f61f6b052d85e643f320e13050982064ca2a4114b04ac37441b721f47046385dec3ef617fb067387c1c3e62173d06488e102d62b0a2d0748820e41a8e0b470bbd87dec2e0e171705739d4563e7a5515af4285cf2ca2b0c330fff85fcc15ba0b8d0759839d41aea1f2334525045618660b1d05ba928541d660aa31369837cc12aa1f19049687fc419d94a15861982dcc14e61f230b6a82dc42ff20d090f8285de2e82b08a70bd3837d41a994415845e830cc13060863054185e64135617ab06c58312c3f760bbb27f2c3acc14e60bd2abf2c25648fc967e586e883ae28fcb08bd061998b94fbca0e13050999894114617f32f705f796117a0c330fff834ec1676173b06c585e2c10960b9b046d82b6c1af60e1b04cd87d6c17561f1b0bbe85e642f06098306ba839d43f1a0add07198202cef8a0ca31fd058b96191208bd06199899411020b610470829243e6e0a01068082624caca0e13050999894114626d30bbe82b6c2db61edb04ed8362c2f16084b0625826ac1d5616eb063d87dac2f321f99075987c643dd20df30ff982de4de516565845e87ffc1a760b3b0b9d8362c2f16084b056d8386c3eb60bab0f8d85df42f321783073a9df1417ea597904aa92b14124a0a5ca932c33ec2f8d6265845e830cca14a62a5058985c4c196617bd0b99986942f321f9904f4976949b4a0a1325d282e0413161f8b06c58212c2f960a1b058d834ac163a0b752dac85b52974b172134d28362c14360b1b3be2839d2bb4b0ca30709936961a760d8b04c58356c17020d210b9085bb2d34b0a9b05cd828ec3dea63c4b0d2c26ac2f561fab06c58312c1c96098b06158326c163a0d7505ba822243e120ac1059082e02c54b08bd22528384c14260b1d2ae285df4ec720983158851296117a0d3b2be2884c2d14b091d0b6a522963e3e16c5048f5429619120c3304d8836c417620c490fa782c04d24a0adb0b6d87b6cb8420d8b0bc58212c13560d3b075585bac18f6179907098284ccc4a08a30f8c896041be66d84b492c22f42efa6625069d85cec1b16084b06ad82eac2f320b830bc185bb2cc4b08bd06198384c142608a304c18218caa815225845e85df4af8a0e1305098228ce8494c258ff983792e84b0c89045e830cc2efa086304c185e6413560bab06c58212c3f76081b0759827141b8a0de4bbe2c2cb42da957c5869d85cec1b16084b04c582eac2f321f99058c9a082c78b0e210b9082864c0515dc585d58800c69614dc58b91837a454a155c5856d8376c1b160e4b04d582c6c1496179928e2c35d4b0f26920a0e2c22f44d82177d050983864dbf176c58544820b4cd8b173d06ee82f74c68a0ac8b562c328c10194ac5864482a0416c21f61049b87cdc1aae083706518276418d60a6b06c585e2c15b60b3b33a08384ae18b0b77071682b7ac18b7745074a82a2414660ea5049489cfaee8b0a330fe38389c2ef616fb0b8b8279c10e61f5d0f9e54d16e0c20d76b1a2db2441465434586c58212c13561f8b0f6d9d516f7f208bcaaa2c5e6440064504a2a2c38acd70a0d8b059197242928b08110651985e2a28b0c8906f285fac3fd60c1b06c585e2c18960e2b041d87b2c3e760d3107248384c3fc217e10551589161002082d0b9e8ebac3dce0d41057d87f04c88b0c070b9851116175670f8bc22c20b4b7d1584584e59c2841c960863045d8284ac08b17b704bc8373aff0b1f1906c582aaadf0b1799277087c62ef0b096906b483662cf0b08bd06b482da482a15b8585e696642d70b08bd0715834ac1b16084b069d87b6cedb15d858be697ee2db0b17a506c253616165a0c52bac2c31e4118a7684b2c2c34249d0a79858be5820ac18560d8b04258312c15b6173b044d945e2bd0b0a892182828ca9d0b1ee536825da16e90a6d05234259a16176a0d40a342c22f42d9e17090be5830ac14560d8b06258392c15b617ab0bdd8bd742ef97485b68285c24a9d216cea242c2a24146608870b738225c7cc2173d04ae83574ba097f0584da836d413fa1fd506a05dc1615120a3306f382f9c2ef60cfb06738221c112e3e610b9e90c162eba0b5d2e82ca38415916d05b720981e43f757505845182762aa0b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x539d870e99674ecb1439da94e835dcfd3a0cdf058e99672eb3b0ac506e1957e2cb3b17c32436516762f8629f3243056676186617c3243082c6cf9720d8b07319b942fd3b0c75071693a72dd3b7905040053a7614667a9d3c229b064ecb27218bd4ec200410c21fa106a09d964b6d9529d841897c72c53b0c890715824ac1b16178b066585f2c3e960931224ede6b43e11789d842e87dcab13b0ca30408834c462d60a0ca84ec5e2c1896099b060d98db2be3b08c5064490fe4167e4cf924a29d074131a661d2f0e87f841c92451d0f919ad041c2609310b9d85ca41096082b0b8e87c228a3b0c3307599bbb43f76087b06c585e2c1a760e3b05b18284abc3b0c330698985e419961f231a755987619120c330719940741c921fe106988b32c15960a130bc587fcc133670ed28a25d0761c560b2b06c58392c115609ab069d87aec14f650eca80ec322418660e8906329d7b412620acb0b6587b2c1396178b04258312c1c960cab05d5836ec183608bb0fcc837941426476d040c5d7b6191217290b8e87d4c3e12257d3be05a7b6196a16dd0b9e8339c2ef608a70bd39f362bddb494105195bbb619120c332ab68332c15961ecb04e58362c2f160c4b0725821ac3f76099b060d822ec1d66096304328304c1bca2649330c839441c921fe13876c7f24181950ed861990fe4167e1f9907098284c10321f230759935448edb0df30f7c82f4ab6db08fb1d75833ec1bba536db1a28d642c6db080d0bb983792fadb0c890498834c417c21fe12f30555b6191223811d90834c2f2db08873ea6565b6ecda1f98b4b6c5e6494da1f98b8b6c2a24183e0dd1045885fecc1b2177b2fc88ee02ecdb08bd069890be4e1f26f850fa082af410314a6d8f84822241a420cc105c0509b6ef0a08bcbe36c28bc113e42acb636c22f412d20d69053799b2418f246acbc36c22f412d252890537521b6117a6dad06ca82e543f2a089f05ba82c6c1b160d5b0fdd9b90418f20c33133f9f2e43e460eb30bf9837cc3ed943ad84a282d143e3262acb6d6c22f4855a096906b4828bcbd5945adbf4898112f35b17290468566b6191209bb182985e2c139209eb0592506b618f246ad05cc57ab6ed5a09e511509b902ed5b0c7905cc829bc8d5b0cc528485eab616f608fb0bbd833ec19ce08873b6258ab610320b98a156c31e4d9597cad8f849953411116cad8644912b41d6209b1062499612895b4a2d3da696d34fe5a784d27c682dd41aea0b5527e05fcb6191208bd0619837142f8a1f33289682dd41aea0b5534968362c1a760e1305099d8e41d0616db06ed85e2c1c960d6b071d8292c16c6201d05c05a4b6117a098b056d9e532a25b08bd058d87c6c19360d8b04258392c15b6173b0fd585df414260983046285e62945b08bd0f858322c3dca7bcd2ae285df4bf9a0b1b044d8326c1b160c4b07258262c18561fab0bcc87e6416320b81066082222bf9b08bd05ba835d416aa1f350bc195e8417017bcd845e82af416460d55316682dd41636171b0f8d8326c1b16178b04258392c13160aab06ad82b6c147616bb05a58266c2e761fab040985e64aa8a1f9910019e8843da61f1906f49253416c60d210b908363415d962cd85ba82c6c3e360d8b04258262c147616cb0b9d834c41262081305f09c1e4170170cd845e82c6c3e36089b06c58212c18960adb0b9d82eec2efa318505095ed361aaa3df2ada6c22f4989a0b1b28ac87c6aa69b0a7932c258d36164652f8a1a6cccfc2ff57d4d8b739db12ba9b1f0904449353619120a7104b88f612ca9b0c890bf889de2f29b177d0f9a82e02d29b092105c05253619120b23144088e842f920a10bf26c322cf4aa4c553fdc53936c51a0930bb26d0934ac9b757906919bae28c9b0b1b0f8d9f2e41b16084b056d87eec2e7666d8a126c2dd41aea08d53a205b136f4aa684ca626c22f416ea0d7506aa82d54fb19784db75c87c8ca099684d845e93154ab8a177ca826c30cc3f167379355c8212c10c64db8a7c6c22f418660b1b0f8d9f2e41b16084b056d87eec2e760e13059187c8c8c717d8d869a97636126a2280b6c6c24d42ef94d8d864487ffc11020c8105408358416c217610fb08238414920857072b85b5c17ae0a37071b834dc116e0a010680826242f120c792d8652a361d22788cb946c7c8cb08a0eb2b146c332c2d9609cb35a08362c10960e4b056d87c6c11765eb8bc46c37443e61588d845e830cc158a7f0d0bbe82a0c10c64fe4bf86c22f418660abd0bfe82d8c1be60bd2b386de1145801470d86c587eecdc815b0d84629cc34961b0c8b075b5cc36ccaa1fd72ffa8fa842f2e0a6912659f834ca1a0e1d23ea59436117a4d55070985cec10960bab06dd87e6414060833075b5f836daea6a0d3b06942441d6d760d8bcc83adccc1b08bd3fdc8260c17065a30b506c38749c6a092335fa8345458021717064b97f542ef60afb0bab8351c128e41c52e108396415b60d5706c585f64135616e90fcc57fd6199616cb04e58362c10960e4b056d82eac11764260b5fac2a24106224cb36ba995d42fca0a153dba8355cddea0d8b04d5834ec2f321f990509830642dd21fa3358a820dc3e4626d3304a85d5addeb08bd061982b6c3f76177d20e285d5cbfaa44f505d58212c2e760a13043183acc1ba21f23041b83a44832244410f98513d6117a1fff0bcc87e64130616e905099ac54167608370bc583adc3e460e1b04cd87d6c3e3a4028bdbac22f4114670b50bcc87e643dd208d921549cad41a324758b6bad358412f217572e1090712caeb08bd061990ed4106e0ca30f918355c8cea09ab05d58362c10960adb0fdd85cec2efa56d90759519d6117a0c33051985e64c0ea0d8b069d8284c130626d332ec85d5c1d665fd504f9821cc154a68752fc894fe2d0eb0801043087e8446fe0d40b03ac22f418660a33056d87eeccc32177d075985d5c1a3209f32fea8335c10e60e6505529bd441d2943b5845e830cc1466773506ab8228ce16a17990fcc87ba411b208d7395a834ec1b160adb0fdd998642efa) (ReplayFast.packedGroup 6 0x568905c983acc84320c7b053d8362c10960e4b0be587e2c16565d4cacd1c2cf415120bdd056482a443e6255810626826b490816ea38f5d85eec1b160e4b04c5828acef317aa3852c83ae2b5474aa305195aa8e1aba3840a551dad74c4327ab8a951c2a1cb32216fb054b8b002b9470d3b0b9d8362c109654a3856d82eac8c4144a3a27e9ba72f14755c32b615628e15120a33044385b9c5f02099d06ce838f2fe4756233dcc9f544fd8660d8bb91c29342f220821067a51c8e10020cbd0b7a9fc1415e94b23ba7098e62e64708bd04c58292c1b160e4b04d5834ec1bb64aa10fcc5548e1cba1f3d067382b9c2ef61f7b05338379c1ace577cb091c5fac10367e2386c58212cdc47098b041582eacd2d95623bea8911a4b1b231d0bd11d288c13be1fdf37e15288ed786622306bf9bf0ac4475c2336118213cdf855c23849b93632d8477423073f9bf0ae8476fc30bbf8322c198a602306f7825e41cf208f7228185dbac04755c3047b835e4d386176eb7e1d13f4f8867705067d87c9c1cce0b672bbe56f0e1456696cb5e1c208c1a6e0d4f0f7f82314cb8616f72ae185fbc1cf26b030fb75570e7a626202b2e1c35e412f21f6f0bf79a70eb8427641372093714838961c384589070e13420d40bf61c5d743e795ec38b6e93de2dd870adb0fdd99b62ed870bdd3b7055b0e19160cc53b30834c4126259833661834ec2e760d8b04258262c17567f42b661c22f414260e13220a98684fe8609ab0bd58362c18960adb051d82eecfe1a177cbfa1ce404f0f26f438fa083884170177438715834ac16560d8b04258392c13560d3b0f6d829ecdc820a130709822f4e8c25060a6a1c7e8c1b717543be21913f419f645438f938399c16ce0be72bbe5250e117a0bbd04ff8322c17860cc52410834ec2e7608bb06c58212c1c96098b055582eac139642f937c25490e2dce0897160090642f88708973fc15710e9bfa44fd160085c5c112e177b067d82c9c17ce437cb421c33d4164e1f270bbd833ec2e2e7f83960099d72bf070e1337c1d360c18654f83902085cf2ef0717a70fd385dec3ef60ce70f8b90642d7073d3129c1824c2e70768833ac154e0e1912238106289e00ca4422a212a015360ed1063c5ebac1c30cc19966b4106c58228cdca15983845e9ac0cecc262030698824c4c106095105289e00ca4425283063199b642efa61a10b9d82e0410960bab100154a0e14266ab90b9d82e0410961f4113db5320e3e8e08c70bbd87dec19ce1f070f8b9d452d10708bd05098384c10c67220b041c7eec10f60c7b06c585e2c109608ab04d583aac3f161edb2910965b2d6074503372087eec18f60a7b06c58212c1c960ccb2681c7e2c16560d312501824c28a075ff50698824c4a206522126e294892a2071edb06ed8212c1c960d2b05259280a9c071fbb063d8362c109609ab0fc587b6ca44270f8a501c32242fc20de12f305880e12620c8911c083144f006522124909500e51b63d8107245100ea0c20e48bc01c32243db60ddb04258392c1a560a4b07248f60417015ffd8b9496e82dffb0adb0f6d8376c1b16084b072585f2c1a560a4b2ea652ff61a6209310bf083784c2c143fdacfe822f2fbfb6dfd2efec2f0c14dd6dfda1fc948829bfb0c2d3b8299d7489fa0cfb0f9390df2b3fb0d9505ca85e543f2a09010f8087ef4e8f97efd872e87b542f596efd874699bf41d4e333f160059bf63e7a32a107465ebf611121f0926a682884b0a20e2aa97ed4884bfea0adb06ed824c41b160e4b0be58292c7dde0908a27ec23ec75d60cfb04438225cbd0a3e60a87ec20043daa08f5065a83ad46fc23f3ea7bec362c14760b62abbed0df4cefb0cbd072e87b5419ea58e1065a827f41a5a0b030bd650df610020cbd0b7a82bd413aa0dd52abed9a1413f9657d8b6f901f4b13a0e4521fc939f292fb0a89047d8ebac19f60bdd044397bb4c4f20ac8a73ec263419120c33059f9d074cc3a451d2f0e87c8c3fc20e1335a08392416761f3b0498832a4a139747dbf5e901f4c0fa0bcd33ae961f619f60dfb243ec200412c217810730581f618ea7fbca03ed2d742dbd7fbd861695ef4ef7a0c8b059f5def687f267bcabdec2b14167d67bd859f82634cb7a0d3b0b9d822ec1b16084b072585d2c105609cb049885c74191226e7224e596f61c26171d284889b9c15de0e7905b78228c720208d924385faf687f27f5d05fa98f7418ea0c2d059f8322c158a098d295e5aaf61c567bb106c59e4c2a57b0c332dc29bcf41a621ee12e9e9b0f41c560b2b06c58392c1a9617eb069d829ec16220e1305098228c15b24c2507595bcf618660ccb0b658272c1b16084b0725828ec1b7608bb050985c744dce1fd306f982d8aba7b0c89054487b84d87a0e49059482b242eba1f3d057387dec130e09a7211e85cec3e7608bb04258312c1c96082b060d8272c126217290654824241bca08710fe2834a2847b0e130491970f63daa0e8cb61ec3224151216c90f6482b2417ba173d067382b9c2ef61f7b0bd38269cafba09310b658212c1056171d044455f763f227bdd0b8e8e4eaf7bb0e1305098248c3f460b4d0bba8c00ac7bb0cdf073a82c6c2e361f1b064d9f2e41b16178b04258392c2e960e2b055587eec16960cab067585b2c1036173b0fd59b9041a620931070994b74118a58dcb56ec2b14113a3442b96ec5f34b6d952dd8644830cc795209512cce839241a4a0a73045187b24875a5f5d0bcc56376191217990fcc824e419b208d1074482c42febb439d0b6f57d761bca1f990f8c85c142ff20818b3aec221c2dce08972a8a8f982d6bb082d32dc52d7619121fff21ce94e74c2ba088b372087eec1b160e9b0bad9ce741af20b6f06519ab14141a17c9059682972c2bb0c8939ce820c41af24d2105b78328c87f20e1330bc834ec1676173b0f9d87b8418220d8b0bc58212c18960e2b04cd87c6c18360e49356287e942f3a082d1f30833ec11f65f9d374e839d419bd5f9d8462916741bca30db049285d643e7a66190f7387e4415f66444b9ced7c741aed))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb3d05ee8377415920873075282a44ab0246730fb8836b413fa0d4112e88238c15325672a4c5c200415120cbd05199118cd83278450bfd87fec167a177b0fbd82f741bba1707072387d1c1bce098704d38265c10e60ac9075282a44ab0244b9233987dc4135a0da304fe8350461060a59047185b44153209b8af85d2c2cb616470b318582cbc153e5d0aa385c5fdc2e1e5d0aad85c39bc11be5d0aa585c353c3fbe0dff3185c322c8617585324315f42e1bda2dd4ae85c3224b0a679732305826041d6209b1058085b3c9d0a3f63068485f2c18560a2b2a748362c18960e4b055585eac2f76680aa305c22f490160d9505ca87c043f7a0b3f04ba8322c86e60b1b044d8326c1b160c4b072582aac17761fab3405d2b84e2e5480bbbf999ecc92e6173f0f6785ffc2efe0b2d072e95fcaefe70b41361955fcee6e64753300298dcc3e3e0c1f0732837449de661f3059a927cc82e6098b05258362c1c9609ab050d82c6c1bb65d531cf2527ce2fe20b192fe085e62c3e708bd0bbe9a3cc15b617f1262053bce10020a89045e82af41bfa5f733479830841a82089106e087cc42ff61ffb060385dec3ef60afb0b8385c5c130e1ee72ac08a92ad1e7417304c582e2ca1e70d8b0bc5826ac1d567172afb9c32f488c66d190bfd833ec2ef60be70fa3827f4193208e306dc5cdce12f25373860f98dce9b265272a1b9c30e4467d7d73845e914cc60a61fd30419895e42efa0a831ab15e5ce2dbe0c7f0bc7925ce19164862b8b9c7c642f3151738bfe87f8ac2e70acd2156505ce17020b413469579ce1c8e1f473d51539ce1bba0ce305a6559ce1c8e1f4723bc519ce57620ea30746569ce119a464d2a31529ce7b7e0800b939c3a64108952738644822f4696265210425834ac1036173b0f84822241be2654d07248262c149609c906c58392c1bca09ab06ed85e643f320e19071c9efa2cf676e410fdd831ec14f60d8b04258392c2f961f8b1d1882cacef455db3858c85e62db6742b306df536ce1d7226613cd9556ce192a2c0121a687cc2f3670a890bfd87f1c19ce1f31074a87cf42e7a0e29273c8e102dd67096f2659827baed670eb50fe182bd2cd676e410fdd831ec1b16084b0be5826ac3f16696cb159d9564b54542b386459f2ce882608332d1987f4a99670ca304f487e6413560dab0bd58362c2f160c4b0435829ac18560c591ffe5fcce15223d10af99c7f0c11e96f33919f87bba9e676e9d3c225dcce10020a890bd887ec4159e5d32ad99c2004197a1f172fea87dec11d20ce9046399f92ba670e5d074e87b543f5a34031f30594ceca420888a299c2b6c1b163a7eac99c3a74ceba44fd067d9ba743e4e5522a099c32f414660e91225c8268c1b4609fd04398342c3ec60db8ad19c334c3ea658a906c585f2c13562a2aa119c7ffc17562c7f28485b0cec0666e410fdd831ec14f60d8b04258392c2f961f8b05959f2b2a0670dd12029580ceb7a6097927e99614c9b2609eea7e9c2fd48fa577d386a6839342f6a0ae2a3e9d218c9b260c1eade9da34c182a0a8b07459e14c17ea5453040082a241466505338e98338415c208c90b9b82adc3e62434d04395c74ebea641d330e9d218c2efd41d3b8a99218cbda708010544828cc1cde17ff3171821cc2e2e1f17044b82a5c2ef61f7b067d85bec2ff60847047d82a1c1a8216d104509e34a89a716dd11905e34e3e620a913ac05a34edea650d32c2987efaa1a70bf52fa95834e15b617ab044d9754abea7486306ff5bd4ef2a6675305fa9218c136d6753ac29830da8ea70b7b047d85dec19f617fb074383a9c19ce0887044b9668abaa708bd100187e642f32177d0b6085e0c12e97953a8a99254cb0a61f8ea4a9c2fd4e2a748630f675454e10020a8905199b14c133a0d9d05ce82abc1bbe0b3d067387b9c2ef60afb05bd85e9c180e0d410b68822c415420e4cb629d114cc8a60bf52a29d218c11bd6453ac2985e7a88a748533c29da14cb0a70acd24365a14e90c60c7ea429c2fd48f265053a43185cfac0a70e9105d15014e97267c433bc19c84c19f60e4d058382f74da814793adc99218c1cdd5b93b1c998c4c2ffd4b93854487cf4b3224f82b1c9d364cb5254393850e82d341416094305715364e191265210f84822241be20cc106389100ad3270a890f9e8ec0c19ce1ee70bbd82bec2e0e0c072749c22c419620cd116d459a4e14b20ac906b283ae2b5270a892c0998c4c183e0e5d06e89bc4c167a0bdd2f8987cc42ff61ffb0bbd87dec2e0e171704c382b24ab02087104788afdc17d2091eaf89c2a448e256f1384008339ce426177b04508cf028e270801054482f741bba431305648328467a96313a20995e8a86270a89065e828cc1d220a91056485c1c3e0e0887064382a1c2ef61f7b067d82bec2df60ea7046382f9c128e0a97052c821cc1372084d0471827f4106a4a13875182232e4270a89067387b9c2ef60afb0b838301c3e620a912a09c2b241aca2dd4a209cc14c198264a8ac09de11410026c192231906442ff61ffb0bbd87dec16f6170707238379c130e099706a085b4493c60a89051983974167a0bdd06ee82b2410e616c90548831cc897266990491895e411aa326aa4f1c2a24197a0a33060f83974167a0bdd06ee82b2410e60a912ac0912e4135a0da307518296413fa0a993a7158b8e14660a8b0745839bc2ffe5be904395d38e1522175d0f9885fec3ff60c070bbd87dec15f61f4704d387b9c13724841042682cf29ec717ab3aa25dd8e19126e63044487c241ce2632138b1964141702202106c58292c3e5209ab0bf5834ec1c960de50fcc8376c11b2092506f49d0943fc571638644834843de2179907249f50413556e63845e85f2c18560d8b06258262c15b617ab05c087e642f320de939fc5898e2eba0b5d0564821cc1aca37b113588b752a8c708cd069a835d288c70cb1045885b44efd1686386a1821d290c757a33831c7aec2f76305306c58392c13160e2b05159de8eca9a1f08abd1c20cc3fa60cd312bc8e0e2b7470c3337519bff41066) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1717054b85dec2df617fb05439e96abaf708010544832f414660855062a829541d3e0c3f069f823f410e617170f8b82a5c2ef61f7b0b7d83a9c102e1fa705439c9ec2eba083d0564827441c99727b8b7183234c0a6088ca13dc2a2414664863046f85ffc1cde0dff2f69821cc11222c50ac3dc200415120a33043985c5c3e2e0a970bbd87dec2df60e87042382a1ce7764a730b6882284ab661fa916d45ceee10020a89044883704ab660d2913005b6ee10020a89051994a8c10e623210b8b82f742ef60ac9074382a44ab660d290b688370494e56ebbaccd820029d770c2b0fd59a5b2ad77443b26ad952ea8d7708bd046691934ec9a0d752ae29b632a5771fbb063d8362c109609ab058d87b6cbaa634b0aa5dc237cec766a9b385d5e2ee2f321f991de083864b23570bbb35998cec3fca0e1504bc8da0419ce0ae70bbd87dec130e0c1f3290994cc10e21f090b788dc545ba9633b86ff82004a2760c6f042083904f88652a325c9833ec3dce0dfb057d8301c14c27a5aa89dd696c2ffe4b9332ad94dcabc770cb11d5f9a64a9c77723b045e5d8ee10020cbd062a82954187e0d3f354d9fcccb875723b846691934b4e6764d2ec6835d2b8770a8929519de0c159209d105ee8393288770801065e8322cf336465b354d92f6c18aa0a550547830fc1a7e09412020825e4a06567dba02d9ae6c3fa608333e2d822f297b753db0bfb9218aa7b74adb04bc835e49ab60e5d0f9e8339c15ce177b0fbd82dec134e0d67060b9f96c10020cbd3bf990dccfae60b810bf7821c418420d410448830d447560e8d0f818b74295b75cdb2d2d5cb6e19ce1ee70bbd82bec180e4a4aae6dc39743e7a0ce7057387b9c2ef61f7b057d82dec2e0e098706b38245c180e4d5b3f2d9156ccab6575b21b985fbaaeb708010544832f482e60c2106a08cefcdcb608910f9899bf413a21f032f6c82b229ab70c890758826c4ed09655b86e89d1aa8ab708010544905ccfae60c2104388350411220d2911305f96ea3b208713eb95b96e82e67d730610821c4677e23aaa32dc5c3c90c57a5b950182a22b4b70a8935ae9118cf572175d0bfd82f747f217c5b866987d4c2efa58a92c2d8362c13d228dca22dd3634159a0836ac2dc2b6c1bb60d8b0725826ac149638b0a02dd77141096173b063d8aa6410661ebb05dd8362c18960adb33105ae6e3d760bbb3ecd8362c189660d305c05f66e117a1ebb05dd8362c18960adb0bd5976cc2ef9799bb0cd9266ab33708b13828832c2933708bd05258d1948441619b845e8262c14960d8b0725834ec3d760ddb0fe9820cc819217fd1fdc5aa6e19120c33388d87b14138a0dc505e285f1415ae0b0f0f87828bc125e089f064f87e7c14be0e5f06af82d7c1b121f89059987ccc133e1f5f06459614c173e5b1b04bc92c6ab6370cef28409e46a96370dd13175822c4d4b26d190bfd833ec2ef60d270b8385e9c172e586b36255e46e522637fcac8dc22f413d20de911405c46e117a521b04b4835a416d21ff70717832bc135e0daf0bd787ebc94360a6f06459e1b2943709793f488373aa43708bd06199dfac18fa0a7d049b8253c2d7a0d33320dc27fc19165e81069d82cec2e760d8b0bc58212c13160abb0415836ec76fe0832bbf5c3224117a6fab044082a0416c217610fb08215c1cae16d705eb828dc1a6e1f37045b936343fae0acd041b94bac12f24d610bab99bac3f32179906f4838642efa1edb0425831ecdc82406ab375c26ac1b560d8b0bc59986414d609253a8254bae961a706ab175c3744e8d658eb0bbd82dec2e0e09270bd385c5c172e586b3a25563ae10020a890bfd83a9c1d2e1f31044882a441d224a7305508328486d61f17064b82a5c3ef60afb0b7d8231c128e0a87334950dae15120cbd0519969ac167a0ddd05ee821cc15921f0704438321c3ef60cfb057d8231c17ce0947052c826e41d72084d047182f9413fa2bb12509569ae14661fdd05ae85c3410e60e4d05b28338c18ce0db90b7d8331ae8d71ee7378982bec11220c070f98561ae15120a330fee9898ae0d7606b2e2583adac0d717572035c8cfc1d6d7fab840c82af43e316fab845e96eac12fa1f4f05ff8322ce0c67b78add5d7c2c19be0d8f06cf822fc2d7e09bf0f9782e3c15be0dbf06459732cd9967e2b379990dcc1ba26f2b38958200415120a332e5582524f956177b05bd8229c2f4e17173dc0835041bea7499043987cc41b820ea511a65f2aee9560800ae55c20048956177b3a55c5fec3e6209c12539512ae1512170704938229c2f4e0ac906fa82f741aca0e4d3e85930aade5708010544828cc3fba452b0bbd85c1c124e08a70bd385c5ce82a0df53a4c8238c1c9a08730550821d43eba0ded2a09514ae100217fb0f988270494e6712b8610944aec00a7cb326a582e02fc576c193c2299f2c3fba642b2d1585dec2ff6422b0458568ae2e0e0927045385e9c1bea0c9d3e15508ae1ba26f32be15c2a24985609d118bf530ae197a7415343183932c8570801051985b44116217fb0bbd8229c2f4e741506fa839341742095d06ae821cc12162dd4b3e5c28cc167a0ddd05ee821cc18e676cb37998200415120cbd06e8822c42ff61ffb0bbd87dec16f61707045385e9c1bce099706a082b241bea44d90b64827f41bfa6698bb65c200415121781379983744116217fb0ffd85dec3ef617073dc08261cd4955ccb84bc9bccad9970b2d072e9952cd2966f3304009cd64d4b26d19059e833ec19ba08fb05f383504faa20ad10bfd85dec3e8e7d4b058f87fc495c216d30f5d8362c18b60d5b0496833b2fa970e65044c904ccbce54d4b84c582e2c68ca50f2b2a5c20042f02089138a59a52ede6647533a255c52e151222bf065885fec3ff60c070bbd87dec15f6170704c387b9c167a0bdd3525d6c6415914a4b8458832c411220a912125c20049eb20a88ae25c3974d897475324c59d12e1ba2684b0f9882244be266f13059e5a12e10020a89065e828cc2ff61ffb060385dec3ef60afb0b838379c2e2e098704d38265c3dce) (ReplayFast.packedGroup 6 0xd8b26d05035e2f960c2b06c58312c131617ab387c55d5e18667d6d39469ad02f6af0c89066585f2c1a620931044487c243d921741051085ca440414d578fe882b22eaaf0d3b045d8362c1c9609cb25fe5655e199a0d511e98824c2e2af0801065e8215418aa0cf5056f5795e2dea4317057a5395e3dd21f9915fb941841356097106c59b98c13165d4cb92bdc58c170152578482985041d2608711829820cad8af0801065e820c4bf4e4d970474833a42fee092f05d7821bc3e5e0e2d0462831e4cd66679704bc82f3c86e60e6eb3cbc39bcf33643733b0b82f3cc62e0c2f07329f65c1ba24db2becbd1da42d8a5b170fe75365e1912699706248253c3e9e08c5063c9356ad32f0801065e9e19cb52e0855062a823f42dfa70c5056f85b8cf2da0cfb0f9387f9cbe655a97b70b83914162a6d1707169ef9c852f487932ac833ec11f61f27338b9525e10020a8905199ad74f5720bdd06ee821cc3eba0ac90b8385dec17f617fb0658822c491b27722b38bc2004bc764c6734c956c5e117a50a705f485fa497f21798b18bdd29cea8943178400832f4156a5504b68bc267c157e651704f299acaca2f69a7248b87bbc3f72233f06df5245e18f20dbf3ccd9e5b419f608fb04169505adc2f08c5063c9685aec2f0adb06c585f2c1356696cbd0bd956c950d5a17aff38267c157e0dbf06459e66cf82d4217861c9a99af82f082d2e659bcccdfce62b32a0bc20041ba24927349387b9c15f60c070f98827041a820c2136d982e02bfcf0e2d23f35bf9e11f60cfb29b68d64416ca7490a3f3d6f9cf7cf7aad374e56f9e19120c333673827141b8a0bc50be28297c1b121f89059987ccc3ebe0c8b34f3833bc12f25e38b4f3c30e4a1027ae7053189b04ad020adb06c5826ac19761ebb0fcc820ccbaf24d84bd73dcb9caac262b2b573c5e6c85ce1f9ab973d8a9c9bf552e7869d85cec85cf0d8b04258262ca9456ce7aa738322c13fe66b2aa73d439c13fe6373060f825e4d6ba716d0fae93162a1cf40e72b5397a0281cf799b21b382634decf4233045e87ffcad4e1f990bcc9cd9c139a0e13040199832e6cf1f9b042598d9e1056696ca1b3c2fd4c4ce0e9321b982004f55a796d067d87c9c1cce0b673159825e41af25b2137599b98c17020c2106a085f5448fe0cb50696831b42fe2087106845a99e1ba24c5935ae9356411616267841982eec2f760c4b07259569a98cf175d0f868224463a261c3067a5e19e117a0c33068982c4c18f20bff064582b14c74e0dd2afd3c22f418660c7538d38344c3e6e1f4f04629ae9ab74f0ac505ff5ae9e18f20bff0645820ccc74f1ebb05dd85eec1b160c4b07258262cab4f17ab2de15969e145a44fd3f915e69e145a0e912f1d5a69ef08a5aa2a4d3c7b841a5171a7845e830ccf54e093704a785af41a660c7904629906aad4f0d3b3f1185cea8d4f0c8b04ff5ea9e3ffe6d27071b8293c10be0c79279358a9e117a0e19050c85df4b236368b056d5d29e135617ab06c58312c177608330fe982b4c11a658a8a853c5eacc6520c4b05c99c382be4f08e30721836e29e4f585331935dc9e117a0c3304d582eac1b16084b056d85cec81925fe90bbe58c9e118a1fff33599218c15fd6d278534820b4d44e445b30b985e3c173e0c793b135a49ee4320a32a493c2a242e2e0a970bbd85bec19ce0a870b9e9aa8c3e797627863f8322c198a4862a313c2a24100e088726f45a89e17ea08c53c135c89e100208a1261394994bb017c2785ae82cf4aab24380a613c200411420ca105225909e10020ea116685e09e19125b4704408358416c217610fb08292410ae0e570b6b82f5c146e0d37045b9363418f26dc7388d828f4187a0c15068a82a2c1d16587b23a35b71e10020a89227e94a8cb98e170b060a83454192a0a8b07458b0048e8e0eb70b8b87c5c86e6177b0fbd9b6ec2eae17fb042385d74107a0dd1056487cc43f5208913e63c22841a815cc7a5c993d1c19ca16e537208278c1bc61fbb043d8362c2f160c6b06b58276411724d6139dc9956c2ead4f47b3a39cb6ccab6606ab3a3c25e4c0d54747864a92dec58015b47840082a24e08e6a87055882d242e921f0f0ba782b3c3f020a4134a385c2c3d9e0c7924315651e16ba25d0b4a3d291c1d220c0f043c9aa6cc48e5243067d837ec14c277f32d238383c1ba27d8704585691ea5766e4129395291e888e6c470bdc9891e12f20e0f295d9b904f08d6c47a921833ec1bf60a613ec3832c2888f0c79354d5e11eefe65272ac23c31e48d75684786e89f61c3e617047840082a2419c20ae10b7087d2411920c570f6b85cdc156e55b33cc385ee412f20d790fab82d5ca5766e4132c35f61e2ff60c070bbd82bec2e2e1ee720c85961e136e799b33ed5e61e3e6217fb0ffd8301c2ef61f7b057d85c5c134e1ee7334382d5c10f2497304db59a1e1466481105ae8368c15196a87863c9ca1a950f62eb25c95ca1e10020a8905199f81c133a0d9d05ce8213c155e1f9f06ef825fc1b660bb3208382cf419ce0ae70f7385dec3ef60afb05bd85e9c142e09a7060b8301cda0e577b3e83837bc1ba20e4d0f9882a84417d7d07a95d9b904c6e56d07865e85b8c12f20d79348383234151a088305d15a41e100216e3044882cc4efa60d40a083c5c2cc3a57e0784008322415120c3328fd87b14138a0dc505e285f14161e092f064f8397c16be0d890fc482ccc3e6655fb29fd85c2c182a0c95160087d7c2e2e1f17044b82a5cb636177b0fbd833ec2df60dd10bfd8211c11f60a870f988224415220d41172882b22a7f76a9b25c987d7c19165b1b04bc9956a9bf717992a9089f8aabf759fb04bc87d7c19165b1aacfddcb6c96f62c01354d90642a3f756bb0b85830541a2a0c95054583a2ce5f576fb854485c5c152e22bf0bbd85bec2ff60a8727495cbee1466777b0bfb85c3c151e0d4f046785b3c10e61717054b85dec2df617fb074382a1c88c63f630507837441cba55b339dd97c4cb0f5777baebd909eaaef70ce70f7385dec15f60b7b06039baea96f7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac53567507bef4de44eebf77c2b1486e6799b3cdb9393cf6ae1f092dd19c53cc59e088906c59b5dcdc9e0a13070982b6c14761fbb3a749be0cb11a49312cd6513be118a78a32ae195a9cf89e4eb6b877db15cc89d50ef86169a10ac1df456f2077dc1bc117a595704988294412a278033ab78362c1a760a13336c8318c10f60a7b0bbe85e2c1c96564d0fa582cac8cdd756f84c585d2c1c56466ea2b7c222cdc8275792cab87eec10f60a7b06c585e2c1c960ccb0fa582cac12620a5104a8919beffee0b80bd37de134c69e6e410fdd829ec1b160e4b066582cacfad95c6f865187b62d8df094527d7531be3dca56af3237551be179a0c7eb237db9043f760c7b06c58212c3f165faeb837c332c13960d8b0725822ecdc9d5faf866582c6cc35d4faf845e9ae0c9c9a628d30d782c6c2e361f1b064d9f2e41b16178b04258392c15560adb065585cec3f560e1338d782af410060b99071087c62e35f08bd32309f1e2c35f0b752be7835d2fd5f0c333b309570c1d666b03304155abe19120d8931278267c17ea55c52f97922bc1b16098b3ce79acbc17561fab04258392c2d960c9b06988230416e958af8bf590b9c103548af86a58332c13560b1b0698961e416215f2fb7909acbc13160d8b04d582c6c3f320d7506f49113ad65f79cf05c082eac3f56084b072585b2c19365ae0b697c22f418660c2305118253c15ee08130b9d822ec10960e4b0f8d8272ceb720b74bf17cacc4d89a766135819820cdc81562f8645968e2cc5f0801065e85b8c10aa0c55047e85bf4be660adeb117c3644e85d422f865a85b7416995c2f8fdd90d1418f54c2fa951831fae85f175d0652834a2c85f0c7b042597712f05f1ebb04dd836ec1b16178b04258262c1c56083b0b6585cecfada4bfd3f6755f3e1a62670f049851f3e119616cb0695830ec1276173b0698824c459827d6d250182a8c1026707905b182e04ba827ff6bce7c7e642f3261cf0b658212c3e3651c4b0e7c34c4de860930bf67c2a8c1c255ecfab5399acced6e7cd73ccd9e6dc86e61f09281b82222d59f4e4f262752b3ef33650912967de6dcd2d962cf86449433c11121f0905f8827c417020c710724838ac1b161ebb0fe9820cc15a65f28a867c28ac1c9617bb0fe994c3c10656f4f8ba29ebf4c53a5d4caba7dd6e473e5674f84c58292c1b160e4b058d834ec1bb65178a9a7c5f34fe81634f86199e134b29e0d8b0665834ecfada0e130595915143e4634b8aca7c38ac3f765756a4a7c7ea41591714f8b9d822ec10960e4b04158272ce49d6e4fb7618284a9c9f17eb040d8306c1b16084b06258262c10561ecb3927c7c24d71e0888b127c267cf8da0b9ebe27d848c989e66b32cc15313e19120c3306e291582c89f404f3ac75113e117a177d349685e0c4241484f84009548c4e764c271bf05013e19120c3304e283714161e0e77053c87d7c19160ac52dc7d848c1bc96b8f8698824c42e823eeea9c7c2c6c11360c9b06c58312c1c96098b275d5d63ea31e094f0fa7836dc14f208c526ad5a63e3d9a534ca4c7c2b14f36e0b08a8c7c2314f11d618f861385b9c7cc2173d0544828cca6da35910685922428d1f0c890f66939346e62628d3cc29cf041a620e891ec087b249c760d09051082e0411a2637905c55e23e117a0c332f878344c16261ef7053c98e9c2fa60bfeaf87dcc3c15ee0a792b5391a9cbd01670f84609a5328e1f16cd31a69aaf4d6827d6ca587c33ecfd6d730f863c98c3aa61f0ad326d458c3e91ee0c012507837dc1916799b3cdb822f4186608890f84995341c560d2b05958362c10960e4b069d832ec3d761edb053d820cc3fa640c907598ccf41be65172a507dcfdc881e6e410fdd829ec1b160e4b066585f2c1656088933fb87c22881f6bf704158212c2d96173b3b5b834c42e821f4115fb5ffde19120e4904f08f60418620ccd046859fde1912174106388e35c18616bf784449eadc3e1173f786448322c86e679b72dd1822243e120cc10ba0831c499ee0d8b0715821ac15b60e49062c85ca418620acb0b6587b2c1396178b04258312c1c960a6b04f582aec1b760c1b045d820cc3fa674e9206482c94cf52333ca67bc322419967b570618833342e5208d129bc8392291ef7fb7207b99acce6ee4176a07bc2b6c3db60ddb22998362c10960e4b066585f2c1a560a4b0f8490ddc17017377a1b995a9ced6e6b82a1bbc32243de261d707245b5de19120c330715837ac1c9209c930eb85b2c3d96084b0625836ec18365b90a0bbd5a9c8cee447705c08262cf3360d8b3b5b9ed5a8cef17cb0fe5820ac185679b737318362c2f16084b06259dadc13160aab065585b2c2f56596ca23bc322411121f09051083484e2c617990f64972dc17557fb786fb8322c86e6799b05c09e6dc19120c33044487c243de20bf134b69c58c13560bab0bd5827241b16084b0625837ac10360bbb2dc85e6de2f960a2b2a748362c1c9617bb0419923a4b1517eb785448221c2dce66c4a75bdf35c996d76b7866685b34f9ae6373265b5eade19120cc10ba0831c43f325061072482eac2e525cb7842585b2c18614cb78644822f418667a370be587f2c10560c2b06c585e2c10960c4b04c585d2c15560adb051d82d2c1956083b0b658206c2f5675450fcc85e648fae4937060087d04400609e90f8c830c4130608d10ff1832a415460b7306f2524de117a0c33373182e0410320b1907108200c18621fe3058882d8c3fe66da0bd1bc22f411121f09281b8262c17161f8b06c585e2c109608ab04d583aac1a561f990bcc9cf5c19820d2131909dd8cff555037b4b6826ac17560d8b0425838ac2d9673d730eb835c4e4ad47d786448348417021f413cd6830c2e7af0c89044487c24ddae0d8b04c59a5b41b560bab0bc58212c179616cb30eb839242ee217290ba0830c2c3af0c890f64831c47dde0c30b76bc322419960dcb04d59a5b43f32179905c5833041a42178b0bb887d2c1d1267a0be6bc3224dffa4e57206b822243e120a7104b89c58c1702202104c585ca43e52) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16dd05e688c836b03782f3dbc75606f4de674172c0c2b6c3db60ddb06c58212c1c960ccb06958292cfad9a981b69385bdb93030cc52afc62606da4e0976f8c0c30b4f28208f4e8c0db49c13ed9181a6fc82ffbc30375f904ff68606126e1f3726c66060610020cbd051985b8c11420aa121c96ba06113a71a6e740c32f4146609130f898224c19260a93045b8233c3f5e0b5f071f85bfc3efa0afd5940826fc2f86f281858e97e9b65030a8933ff85bc4f2fee881059387c9c2ef60cfb048385c1c2ece08070b73a5204d5fe0ac9064a9e38329030801054482525f4020ea1321385cc4192a0e290f9e7a20615129901638082525ee02ef010ff282c5412f2ff010bbd8339c85b1ff0184838291c1b8e727306047bc067e020cfb05838239df401f701840082e8415ea16e30fe19f7fc3fcdc701854485b8df0028b0104d485cf42dceab01867d87f9c3f858b01840082a24159217070f838221c2ef61f7b067d82fec2ff60ce70683823ec2e7a1f3d428085e0417420ea13213833d42e620d7925ff6140610020a0906a087fb448fd9901854485c2c182a1f15064a85ffc158ad6010bbd85fec12ce08b106589909c1d52f601056487c1c3ef60d070fb3be803ec030a890614915fbac030b7b04838371c2eceaa015d00be806bd860a08dd00c20041b4208452f618382354030c89054482ca41d5208b10403833ec3fce94010610820242e3e171d25709433c3d760d8b04c5838ac17020e49063882c23280308010b71835043f8617d50b7a7e00610020a890b7a82bd41742c0010bbd8339c2e7a09a90ff682b2414123a030f837000610020a8905bd85c1c1a820ac936bf820844da167ffb6ff85ee412f2081f04629cffa97ff1f0d0bc85cffef2fe17ff064585c7486e57dff867d85b9c85b16dff85449c7fc16f6177b0bfd8259c196249810714830a410d971ff84009adfc182a78ff277f83504c5b26380a77fd8b6410020cb1041087f0418da498904b35abfe10020b270b9387c9c2ef61f7b067d8359c100e08b106589092c10421fc106365e3fe91fe1f27067d9189a91ff080127bf83504ffc20807067d87f9c2dc676b2a7bfc5c4419621ffb0fbd8359c2faa0d5d0bd65adfe7e020cfb0f9382d9c3fce657f0b71935fcdaff5cd90544535fe11620cb10fe19a5facaff58d922bfc3574a3b1797f85e185ffab2ff1fc30b7a5a5fe100216f5057a820848385617fafd3833da82ff089d06fb5f9feb4b60c7eaf3fd31fc11796e7f8666903ba9cff0b1d0b8e836faacff0a3305f282d9496a25e790439836444ba20da305d699bf284ff553f060f5f1fe1036443f060d5b1fe1d467db8a63fc262cd57261a106c58260c7c41787f845e826ac17560d8b042582b6c2e765e810bbe5fefe2e3a0bff04ff87d7cd37e0831053c92efc2d9e79bf06169bf0a977f2c010b8b8225c2d9e177b067d82c9c12ce08fb073382f9cf37e0c2d2bbe5e6fe18fe5cf93d375a6fec37e0c9506fb838b4c5c561bf863c85f349d7e0df72c99831fa9d7f0bf5235f82c54ba7d66bfb87c922928d7f733f0400830cc146616cf06fb825e41af2497d3cb68307c11de0cfb29738328c3e4e0be70ff187e8c12c676410759831cc924e087334938377419ce177b045385e9ce82a0df50b68968fc1a820b412c2d5ccfec31e0cfb047d87c9ca87e0df6ae9fc37dcda7f4879067d823ece87d553f86fb9969c18fd453f86609c202f27f0bd50bea955f2d27f0c89061987d943f4a086507249e2741d655e3fbc22921e45802763f867d925f43e4e5496a31fc2004b5be0cbcad1fc2004197a1fa31360837f413fa58e1055a85f544806094ca61fc3254ce19743f8f93950fecab25496b21fca08411a1443f86c58212c1896098b05d587b2ca07f179930e787e62807f59892f6f8b0042e2e1f17044b8325c152e177b0fbd833ec15f616fb05938259c3f4e0e6705f382a9c150e55df23915d77e3daa4b22aaefc2004151216dd065a99df44642247f06fa835741a820e4d05e882b22bdbf0801065e9121419f61f2705f391c8caa465adf8b6e832d4bb0a69ed123f8310c1a820ea1143f5737e199a78a2b66fdc3bc2e160c150f8a83254580217170f8b8225c2ef61f7b067d82c9c2fce0bc7047d82f9ca93e174d252f829e4199a16cd25af56d7ea4ae5ba30fe752d7e19124d5f0758826c41892094f0fa79263c2d9d4d5facaf82ffc13fe1f5f046295a9ced6d595fa8af833149cbe63a73dbc5457ebd020d3b0b9d8362c10960cc537115397e19120c33066297b3c138a0dc52dc75697e1cba44d31f9f5297ec4be0b772fd3998bac4bf6c5f0bfb836dcea3e7844b62fc31e4e0be092f043787edc1cde5fa70f9796cccd7de0bceb82fd167c8f3e779f2fcf9567c1bed5f9fafd39ba74d73e0dbebbcfc7bdcbf4e6e9d0f5f51e7e15ee5fa7374e82afad73f559f2fd39ba74133e0cc537999e66cf36e7617318b99a7c163d559f873b82b14833d459fba4f9267cf08a0af738cf5267ec5c60df6b8cfc2b14f08a0e7720cfde66cf36e43733b0b831dcc62e0a77334fc32f4c74e1f0934b687f4c106616f104d582d4c1b160a450fdd83264c5f27726ba4fde1143ded549f845e830ccc63e0d130589822cc19661f4f0437824fc3d7a093305ff8374ca63e1ef72fd396e9c3d7e6e9d07169a9643fde1fb931d354c7e14f2782eb18fc3224bc3e0eb104d883124129e7584ba8fc36dcbf4e6e9d06c75147e158a6add210f97ebc7b860a1307098362ce19a0adb3b1c5787e117a0c33360f8308c144609ff0bf1834ec2e760d8b04258262c10560bab3e0f5087e158a714ebe0fc2b1418f2696cb60fc31e4b03d4c1f85448397446420bdd0564823c4bcf1581fb8f7917bc803e0b772fd39c314cc5d401fa5f787edc1cde5fa70f97838b4b6660bcf1710833148d5a52ceb5f7c331486e54befbaf790fbcdd3a65ef06fb50fbe9bde71a706fb83314fc994defb2f7836faebdf65ef3c22837dacbdf0ac52567517be125e0c9f073b97e9c9e66099eb8f7d07bc3ebe) (ReplayFast.packedGroup 6 0xb6705f38339c152e080171b0828cb5fc30cfb0f9387f9ccc5df7e1a951913f4f8860cfb070382c1c3e4e0e6705b382f9c1a2edee175f0c200415120cbd0519837041a820eb5045087c843daa0e5d287ea17841a5a7efd0581827f41086a5e105ee82b24185208f1377eb978611e60d52d2f0c8c84ef060b4cc2f0c2a24197a0a330b6e8a1fd1b023cab18789de0c924e0d03074682d3418520a0b0578a258410e60be53e1377b8610023f3f0b6e832d585c208a106a085f04138208f57370c32f4146672d9072e9697c4e7649270bf687cf4ddfa0b030673823cc13fa177b04398210d42c26f88e170c32f47e7e50fd139d832d539c30b031e557b38610ae1ff76670c5c750a418ce1845e87ffc132a0d9505ca85e543f2a0dd70beb8323c1d1e0b2f054f8277c17be1fdf071f824043e0209bd0fdea6584152a0815044a831a45f0217070f838221c150e177b0fbd833ec2df60a0705938259c19ce08c7047d8399c17ce0a975cb0831d4ecb2cb618400828cd1ac2174d0b6685b7dc6c31ed5072e95df41c7a16dd06ee8fcfc7cd6087306e08394c15e18d618b8e90dcca1220aef0bcc83065a0820d8b05559c5843e31b961866f822754a419961d4b0977e54a41a961863a85c75bcc189618544834f419ce177b0b8387e1c929da1618519825942eca0e0b6d208a1fbbcc3dfa1064a82c54ecb2c4610ba685b34199a7eb70b6f833ec1cce0b6721b982bbc1cf20b6f4e3087aec1b7617bb5a508362c10960e4b0715828ec3f76173b0515a72848f2217a51c39671863fa6083305a983a4d03421ed5072e8f00c1c3e08710f748afdb88c3407d21fe830b4f445b861d990822f50a42096906b485c0486e64d71073c9b1b484da09cf066685eace7220c4b06159ff03bf4308010544aee842f621fb1042b87fdc1d1e7eef3ccdb14848e1e174d05c7974cc3f1dbba1845ea1284132a0d950bca87e5416fa0dd70597824043e0209bd0fdea948418eaf2a138b08347cecb2567121b982bbc1ccae5a13ba482e4d69420832f2d0ed2843fa6083305a983a4c17260e1f4f508b0042e2e08970bbd833ec12ce0e6740d094244f2627f850bcc606862d9ae6a10b6f834b4fdf99ea1e5508eaecc31e6fe70b66833ec2dbe17c70f939213bcd4308010ba685b34807e59890b6f89cec2dba287f06789f31b9543174d06169fd73e5438ca1046985e943fa61ebb0bdd8e1cc1b160e4b0715828ad39430c89182987c2413923434c650d0dcc5e8eb4a18f5d82eec1b160c4b055585eace2e584a1e450a62841902d6c10feb662870a42172f0f669b1b3914308bd063a83a7566426cdf04b494a25d2420c1516008273c2e2e1f17054b85dec3ef616fb07438211c150e0a893636909b42d9a17ab04578312c9ae22bf70615821c43e12622f0b789db0c1591b32186448320416c2176106809e6dc86e61f0906188332c2d960d8b042582aac17560dbb0bcc87f4c150a0cd30f8c69486a68a55f8e290c7b34ac5d8521bcdb9e66c3e1217f139fb82e03d24308bd0fff839a412d20d69052b82fdc1a5e0caf0757836bc2e02172f4e1082b14a5120d15160085c5c152e177b0b7d83a1c150e0c8905449b1b484da16cd066682eac2f56437315fb822bc10960c4b39c8821c42d960c2b059487c24159217290bae9269c18619c218bdb838b558430ac529448b004bfaaeb40da10c22f418661fff063ab2b041c66f3c10734825a41ad20b690bb4834bc195e0eaf06d7aaf042f6ecbc10ba682b34115e390104d585eac1b160c4b33c282eec1b9e0dd1056294a24d5125c090fe987c548e8e55b3041782d4c152208913913929cb57831ecd65e0c3314a122426cf9e0c22f43ffeeec104ca83654172a0dd7064782cbc13be0bdf0fefb37043d9ac980e6e0c20041aeec9810ba682b342dbe0ac54a60825d486e6089b34c082bbc18967a1705dd830543e2a2c012ad987f4c112e0a91044882d4c11a60cfb068f823ece44e0d40f760c7ffd6d820e370527bab04c2fdb6c1c360b5b074302445b0ba687b34d44e1796c360eeb056682bd40dd60c32243d9a8b4155607ab063d9aaac1fe20ba103958308bd0619a13041b2a0b95064787ef579821ecd6e608228c5499bcc1e6a0ab503b9830ac53ace82b34119a097514df90dcc16364f7d0ff165306edf672db261f96eac832184c1845e830cdfe820eb30fdd8362c13560d3b5860825a47201b0c1d060acd043d9add4107096830706821ecd34dca4d03fe8308a30492822f55682096905b482fdc10fa5a510b6c8233418d60a6b06c585e2c14761fbb059d91e441872eb418562935c356830c8969a0a2d061d6209b124c76cd06bf4e0db6e9a0e0d0526831ecd50c09d60cae9e0e12c1a0d7e9c2f2ebd41856290c2bba830c3304519a6e41d65ad41abac822f39a830c33058d97e043e35b541b3a0b55067c620ccacaa0c5f0c133de5418be18337c157e1777291082b6c3db60ddb06c58212c1c960ccb06958292d2281d141d9c087f5b22837d6d29a77850614f22830d0a0c2f0d8283171d366f6050617020b110710830c3bc830a890519839e4acfe0e9505528329410e60ac90fe8939cbcc831f2140c069906117a39010bcc837a413d24bf8ed20c200411420c08f520c22f4199609ab069d824c41a62179905099fd0c13067322e120dfefcd9bd824186e1aba03f8830adb06ed8362c1c960a4b2fd76b10619160dc333a79614c8a3db441846285f0c163a538f3dab82dd41b163da304c59acbbb0830a21048466107e0820c88f420dd55cbf06738357c062106be4e0cbcf820c3924bffa0b10e820c332c1a760931050987e449a858041858eade03ff0358a33e216fe062f860b1d75c067e07cb02465931a76be0618f60a7b04258392c9a05b781bcc299d3cde9e468ef3c0c2004197a0855062a8377c187e1edf287782b7bd7037e2f33a79b1bb97031f0b044587b94fd5db3818be1a8603a7030d8b042585cecdc9da381845e825a41ad20b690517829bc2f6e0cc5250d6b606131647cee6c0c39751b03)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8b0562a76c415020b610bb082f5c126e1f377858a36c42f2d9db1e2d8b56c542820d7746d8c38b4852df5b18f9382f9cbcadd5b18400832f410aa0c555658716c610620a7944d882654151e0c9f041f824fd1962e780c4d8c22f59d62a14106ca82e542f2a1f95064785f7c147e09010f80826f43f7a43f954b073ac6113e0a5f06afb1ac36d630c394d5882b5c113ea6b1d0a087d7b8d630ac561209313c8cb23e310bf566ac61912f2b104c0821251563a1410b677cac610020cbd5a588265410aa0c5505eb820fc127ee7810b9f8322d1962acb185bb9c314e0818cb1853c85b353f01b4b1845eb12c414fa093750a0827fb89630c894718bfcc415020b610bb083adde162179707169085be1630a79505885d342d9a9e51041b682c743020e316aa091963fe6308bd4a98bacc50e620d9505ca85e543f2a09010f80826f43f7a0d7732d3831e480f98731d0a0909fc1bee0bf507169ccfbd663174d30c79bf9c19f61f2705f3b8cc418f2a330f198d085c1aeda331f69882fd4e67e0c8b0562b09043e865e56f698d54fd3ca20c8b056287ddc1786171d2a73654c614f2a9310ba685b353ca20c7f0b6f8331419160bc359a86a4c6117abe3106ca85e543f2a09010f80826f43f7a7f5d6550bf8c617ea9e50df18e18c5dc620c2d4f287b8c618fe0ac505e19e28b1c6308bd04be87cdc17fe0c8b056298fe58481c6318b66a18c71aa2e58129106e8c734620a6eed18d39fcd8ad9a31863aa48c3d46317cb2386a384394630a89061482bc3e4630a796ac06c8c61a126bc164e8648c6117a1fff06458370ddfa2096906b482da412ae0bf70ffb828bc1c5e0caf0757826bc1b5e17af0fd7b60c414d217b70f66a9743b0630ac5044e831e53fa20831250db1744f0da2c010b8b85dec2ff66c6d0ba682b34115e4a8d75a067f47422217b6f7e8c22f41866cbd1068982c4c11660cb30f9b87d3c3d7a17bd049985ccdd7a21ef748c097e9bd7a30a790f66be74397a3c3d1049ba4f441062e1812fd364f4615ee0a790f66b3b4387a30ac5044ea57451ba20a790f66b4504f30a6fa95620637461b6e1797073b831e536a195d18418a0903cba30831369369746113a5eace2e8ed084139d85d18732b4743f3a3089d06e987aec1b760d8b0425ab60393a30c890758826c4d31e0db6e8e8c2a24b3224b9306738279c2ef616fb071383a542e4a1f2526ab979cb9da308bd053e839f4157e0dc3044e9b4bbcda3b42105b769b46113a759ce368c32f42dc60d030bd16eb4614d2b44106fb66b463ffe94d1067b87b34118ad4d0f968e61041d121ec96c209d5bbc5a30801054487f442fa2bf50fe68c34ec1676173b06c585e2c10960aab056d832ac1756596cea68c2c74fc5d94d18418bca03c9a30c3306f2821941d6608a30ff195c844d8198d186199728cb15e0e1305098fa0414c6c0d118c082dccf0fe26fae068c30cc1d66642f3bbc6fd461a82f551056467d463ffe8751065fbdd45e5020cf6fba8c7b346e628040eba8c32f5108209fd041a8340c1d1987518534b2d4536a2cce10bbb66d4756a2417f5ea06ad461a3ac520e5a8c36fc1bee1ecd5fc06cd4618eafd5161a8a794572a20c7ee1a8c7ffdf2a20afefea8eb54584820a694ea8e354572a20df6d6a8c7ffd9aa3b951057f635462d9a7a6efaa8c23743ee26f78eaa8c5f2c18560d8b06258262c15b64f62fca8c2f0dc2a1b9518b8e98e9cf36e799b041987f4cd2da1f530669826ac1b1658a8f0a8c5c74f36e43730f8485fc4a255be518b8e98e9c8df19e51c728b0944167e0eb77b286394784a20a6efb28c2a24118a865106648237c19160bc37f4861947f8a2a2512c51833ec11f61f27073382d9c17ce437d0fa1b89442efe677cf128c322d68a1a251c128b09461916cc50c128c5dfcdf85fc518b8582a5598a2177f2e2187d0d8481cc5185e1ad14318a30ccd30777d14617860dfeda28c2a241466a79104ce83674173a0a3704278313c195e0aaf0fcf8277c1bbe0e7f06bfbbe4419ce0ae70b73b3e442ef61f7b067d8379c134e1f273aef7be46127a0a95071e73e4619ce177b05bd9ba7418f20cc56670823db4f2308bd61c88265416fa0e8f05978227c153e17df051face456c229390d9c8ed64414d29391863c835dc198a8ce0e1c8ffa441cd20bf70ffb828bc1c5e0d2f04d785ebda322fc115ac8d13f4f8865c43067d87c9c1cce0b67065e839743daa55234048833d446420b033f7e82fb41a59d191db0885edc14f20ac56c0885c754221fe918644830cdb5221ec504e28371415ae0b0f0f87824bc193e82115b08839dc14f20ac506f285c74c245da918400832f5a9220855062a8263c1d3e0c4104a0823f42dfadc9173c09c55c152a60412c51772461cba8c91054a829a5ea2258a2c648c5b8cf886ab0178c075246198a9491dc4887cdc199e086f0bafab8450421b891d78885b5c2e1e095f063cb824412ee6e7f0b8e97b3cf14590918b8e97b3bc12308310b8e82635dc218091865e85b8cb1c216f504fe9bfa43f85af11863c82004197a16e3788887da415d20e570bfb8203c175e08410720833f43dfa1ed56188acc44152a93112c516cc462dc67c434988c33ec3e4e1fe72cbf70c47fa2283118534b0503fa238d11040a824542e2a08951b7b85c74b6bd8d11be21bd44619f60dfb063075446ddfab91105ec8368c2e4a0d53057889ceb72230a330b718b7441746273b05798241415e1f111e088b844415620b4f6f0878447b0227542d088ee185bf41c111ff0882d3d5c21fe11d70882ac5bc23d61105349dccbdc23799b37b36b8463daad8114b08638462f96d38104156d84614d244a2eb08fb384176d961184009490ca54644fd067d8381c160e1f27073382d9c17ce0d17287ebaf847e7e16dd6170822841a8209c17370608478282fc11854a9628c19f608fb22a17b0461cba1ed5064683a9c134e0da70bbd87dec19f60a6706f385c9c16ce677d0b7a76046152a0c6917c09628c2e0e0a87067d85dec2df608fb070387c9c1cce) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd788d114c34ec11760d8b07258262c1c5609cb3eb67b0a70b920c39621485b358c6209ff05e18b8847a622a213eb6710a763924e033720aa0a42e9a55c30be6b95035053f02911d8939fcf9adf029863aa5725ab921ecf073785cfc1d3adfc94f287ff2611f61f27580477f27b0220801065e828cc89fa7c43067d8381c160e1f27073382d9c11ce0be7068b839743daa50fd0fbaa8f247e7e0d2d06e0b28c4fdfa6efd0581b9783479316dd46c085cf4ef060ce776e485dec142dedc9840085b75e5e20d4104e0837053211d5c985e1bc7232b930c7f05e1a3145212255c2c2e4eeb2563924e033720a272588e20c75074ebeb2313930bc35f287c7261d3ab450d8e4c22f418660c230511820fc2d7a0bbd0bdf827fc19169a3105e187f8c157e787f069d85cec185aaf1106c58212c1c3a098b31b37eb273592bac98b669250d0c619ac9d96485efc18fed78905e19737dbc91b2c98616b0944183e09ff0f67839bc2e7e4e034f289b905b0224c2f227e9f10c19f60e070f938399c16ce0be7068bac025c29283493bc192e4c99060ce7057385dec3ef60e470b8b8261c134e0997287e839743daa1f7577a4828541c2ab488f7a4c32f41466e2d12739821cdd6927efd74a489744d8fe0d2d06f28296413fa16dd04d2886c3d6930801065e828cc160608f304fe83a3411c609c16518908bc7e7d8349865e830541a2a0c95160083a2c2e2e1f170bbd87dec1d0e0ea70463943f491f208017168943f41cba273b6ac4b5d43d2930c33051982894104a0eb30477827ccb28e0872f0a4c5fac10360d8b04258262c15b64444ef24c5efc18feb6495724c2f0d99c1ce4985ff98fe58281f6498b6692d736c930c89045e833942dca0be3372092e843f76087b063d8362c2f16084b06a585f2c13561f4b0fc587b6c2f321f995a2491f5c12120cc105c08388416320c310bbe87b241bd28140da24c32241d6209b104847912660620908d224c2314ecc20909049885f2c10560d8b042585d2c15b61fbb0b9d94885a093ea31321f64126191208bd0619837943f4a0865349f839241d660bfd06088217442020829229f83433af130c8943189d9841a62093135819820cdc82c389291082b6c3db60d8b04258352c2f960d2b4c208f6043d9252fce1c4c3224ee865e7f281f826ac1b5617ab06c585e2c18960b4b0615bcb43ab130dc165186562619120c336ab8a55c595120dc5056b82c3c145e089f064f8297c1abe1f5f4d188267d1ae20e77053c8bdfc198a0bc322b085fac3fd6081b060d962bc1b16178b04258312c13160aab056d832ac17561ecb7bf0a990472020b9f0b669d9b39513d009059f829bc1d6e16cf0b9f827fc17fe0c796e44837dd1ae2e870ee44c20c569120dbf0f66bc8c4a8de587d30c76d2275e120ce50b7287b94dc824ba10fdd831ec14f60d8b04258392c13561f8b0f6d82cad4112174d06169f5b418fda089a70194884123e79bf2310970bc2f32fc09060f6bc261002dc090ba69fadcb9f272dd3bc196e1497260cfb3b829320c19ce0ae704f3837ec160e0ac70be387c9c1cce0b670473823142ef61f7b0b7d8391c142e171704c38265c1c4eb00963048307cca42c9090b6e832d5e5e20c6106e0827042f8208f54c84c32f44e76e6e14e707242610020cbd0519834b4a1fa5d333f7e87dd410e20dc10581824241a8209fd0b7887fc43e420ca114908310c3e3e087306228394c3ef1c6098400832f412da0d2d287e83974ba667efd0fbab79041b820b03052c8350413fa1f2106508238c1371fc098f8f830650ba1dc098462a18c4ecc20c7f0616913f4c31e0cfb35819880c1a621f270f7092e4c15ce1f7b04d3ac024bcfefcd107098248c1cba5c3cd804c7d0ca1f9d0098645adfc41b020bf70697826bc2f5e9a310b97a35c42f6e0a7967f8c33141786171d4fe86dfc6117a0c3361f8825f411661f370fa7824fc3d7a09334d1887afd1ae21ef7053c833142f9a63f949f8ed6042d9ac251043f70fc6117a91f1053e824dc129e083f0b5e82ef534620abf46b882bdc14f217cd066282f0cbd02787f069d822ec2f321f9906c58392c131609cb7bf09873c2d9a17bec8f8fa3c560e2c4f14a78a93c5d5e20cdf0b6f8370df5e20c796378835dc198a089d736890dcc1d226847057771bc610621ecd6eb87ebc62e9a0a2d06bb829e5bae1eaf1cd1887cfc47620ac559787cbc7cc820800d978c31e599e20831051682634f42edcf10f77979fd31a1dcf18fff82734f42e6ae70f77733c62eee487d3c51837ec2e9a4b0eca78c2a0534621fd6d278c8ec5f1e1c4f184c0a68c41b1df8f1d4388337c159a089d24367a3c618ea0c790400832f56ee20995042a8315417ae0a8f6fb8b18c4e18aafe130c777dc63dbe0c2d53c89863c3e860cfb0f93823d36ee38d715db885e5df6e2174d0b66b0944106dfb7185e1a860376e39b7104c0a850336e3e37179b883315428243f946707cdc61aee1f7706169f7e5a921e371e1b883315dae1c3718b66b75c4f4dee581232c775c6117a09bd21fe7b5c61aeecd70d6b8c5c74f959cd71befca75431ae30e2d374e8f754c31dd571c4b8a55c61cd20e570bfb824bd0ae30b2f05d7821bc1cde99718645831e552e30cc564b8c2f0d72a18971d3388360417ee0a2f0697826bc2f5e0a6f4d188322c2e5e5dfd7738679c610225c6ef738ed9c42f6e0a79056285c757741b6718716921e4cab2b5913b1f699c7c0e2b0714638a09c4113e17df051f835dc167e0cdf06458370c18f2089d5368b9b44159a79a70b6f609c7d8e29a310feb85ddc4762da30f638da69c1bedac718ba682b34fcfd8c718418829e5f0e20b3f075b85b3c3ebec47186df87b356881f8718645b21c534621fd77438c8ec550e34e7f366f721c6147e534553688337b60e30995056fa68c42e7de071863aadac517620b3f075b85b3c2e7e09ff05ff87d7c183e1fb943d8820c5af63be31046285d34b9f216cd432861ec61bee0e2d41289ccfbb7630801065e87d0cc6b2793f057a62ec61912) (ReplayFast.packedGroup 6 0xa7d073e824dc166e094f05a78257c3efefe310bdf831e413fe0c8b50a0829a57cd20af6c72cc7ffd7732170b0645833942dca1ee504f29b90497421fbb063d8362c109609ab063587e2c3db6c2590b6b8275c111e8e99062f70966117a8799742c87b3d58b2096906b48266358b3c459059f9488528b209b70b67bb9a328b30d6150c0bf8c59e31c459853482cfc136e0eb70b67adaa51d51e8598537b0164156208570747948848c420e0f4154825e4176dc059859f826ddfc628f997874abe641d6e9e68d7ccc32241092c498c7ccc35e5af3216cf46b475e6619120b610fb0820dcdcc20d56c3ccc7ffc1c6ea398ddccedc6418f2d39906b08315c12ae17d70462b25c4136dd3998fffbe2650732a399852783abd2fd18399f6cc82ac43fee0e8f54b887b3bdb33fe31474cb7a65cb320d8105fb978fd9fe20a6ef2ccc22f57d320d9505ca85e543f2a0c8f048087c04137a1fbd0b6fb8664da7ef0e90b66995f3c3330b3f21fc83314987ea96178746fa671562c568ef4cc2a54102a0a690634b5a65e1d18e998b87838bc153ebd68eb4cc22f4b1462f81067d85c1c3e0e0a87047d8381c3e4e0e6705b382f9c2ef61f7b0b7d8339c118e0a97564c825a41ad20a6f045782f0c2d9a171d20d66b266117aa499064787c043f7a0b3f21fc95ef596c1a499e2b4b12662f1e16cd72547e2663ffe0c8105408215c2dae0e377f18820dd41320a697874823142d9ac0e8d04ce7c641d6e0bc350c085b34987ef0e8cf8cf3c654302af1985e183adb9e3308370b669b4fde1d1b719864487ffc2f720895064a87f941c2a0b15790c8320415020d610bb087d8410ae16d7071bbf4641d6e0bc350c085b35c2220836fe8cd3585e1d2095904bc85d5c1d6e0cc505e1b546529220836ea8cc2fd41946497d3f5b833ec3e4e0e6705b382f9cbcaef6190b9e8339c15ce177b0fbd85c5c172e0c1704cbb1b441466463f069685c7515d2cce904398362c18e66618fb0cc28cc1bba171d24939a49c10e60ce70573831cc2ef61f7b330c8305c132e0d8b6368b33a3e4330a890fffb506415620d490ffb83a3c1c9e1ecf066282f0dac22097906bc8383c181ea5694a4887e3ba83308bd0fffbe3a56fd2096905b48255c1c5e0eaf0537833141786a3812136ad64413560dab05d5822bc1b16178b042585b3414d6173b4f388384c139e1f23073c99e141b9db7e98fffb9fa52fd30bdf51b479fa610020a8961f4833842dc217d77608830dd8c621f9704bc835e43eae0b570651826dc198a0bc36cb470fa6117abd6906ca82e542f2a1f95054f824043e0209bd0fdea57a53ca216decaf4c2fd5ec924d217874835e416de0ca324be9fadc87f20b3f067d823143e4e0e6705b382f9cbcae0c3305199249c8c7e692706968339c15ce171d0bbd87dec172e0c1704cbb1b4599d20d8b0fdda2ba410e60c733edc83acc1ca6784104128387b15d30a89065e828cc13660ddd1968827f416060bd5067a831b42f5a0eb53122828a4a481cce98519834ec3d761fe3041987f4c3f460e9305a99f6e4f4a1f8e98fff83a0413020c570b87a2ac4149dc8e98be6a1da311d3e4a94a547c3a62f6e0d770bcb836dc3dee0af75eb4703a619128f690758826c410921f4f058082e2548920db6c7b4f5da43e6eb769c2b487bdbaed30c895eb482d842ec24e610bcb61da63ffe1f7f047f838dc149e0eaf042f82f7c3f9a0cf7053c87ffd8c620dcd05df68da63ffe08c561a88322c15fdbd69c6b4b35a42efe0cc564b885dfb9ad30c8b0bbf635a7cad2d56906458237baad3a971046f655a6198ab950f2b4e79a58ad1a5698651b65a38ad308c57cb4615a61062d8a8fcb4fb9a51cd2b950ecb4c30cca5ce58af3b209e2ec3fc609ab06d58258c1b16178b075982b6c14d6092572686f9a62d9aa2292410679a61916f9a8f734c5ffc2e7e0dff5e34639a6178623b10bff85cfc1bfe0e9d5e34699a62ffe173f06ff836fc1d3ae468ed34c36fdc4d26e41063d8212c3db6674172e8837dc3d9a646ef134e09a41bee17c338d3609a63d9a23b175c06f1a768d20a6906fb829e5e8d20dbf0f66aeb43e8d30c756c546d1a7d0e20c75063cb91a7f352f069071682315b0d288696120761a6dd3a08fb067d8225c5802d228c434c7d0d60d1f0698462bdea360d30c755bd485d35df525c432e7cab6a4192a796d24be833edeb61efa9fbd4ab6a4dd3a0c9524be7dea7fe520df6dbd4e5ea524520df6cbd4c38b55b520c9504bc835e4183e08ef29108270c15b61edb06c58212c2e560c6b0bf58286c1d360d3b073d834ac18f67be72e21831fc1946f4a8d6d4e56a4dd3a08fb067d8225c58024484cad4cc20419f608fb0f9382f9db761f9a98b85833942dca1ee5372092e843f760c7b06c58212c13561f8b0f6d837fc2ffe173f5b54a3aa414d252214954a5624ea8a66bec754c37dcfbfa503edb54c5d3417c6c6a90534a8aa41bedc6a9ed54837dc3d9ad8a906df76aa72552b2a93df3836fc159a0c7f3d0bb8aa36553ac71214b836fb255309797154d1884183da2a9a91091885055398a965c07f2a7d95208c507378322d72a1eca985e1839bb59531ecd70a0ad5054301f4a98609a4124124a26d2ca54c5e3d2451e4a98644b18c41d6209b1058082e254891d8a98462a22a33153c6314628ad92351531fff4d68832fb115308bd0619bfca43d7a09330be682ffcc7f20c8b49f87fca78c6292290ba6a64a4182a0d150f8a83254152a2c011b7bac8a42e2e0897064b82a5c2ef60cfb057d85bec17f60a0707438351c12ce0817070b8399c128e0a875e94a85059b020c7ede94c2005e4520d2d063fb5ec4123e1ed5072e87eb4fdfa4c1f04028370411e20a0504a9829641722d510cc94c2004197ab22904b6bc8a418fed7b1048fbfe0419f608fb0be387c9c1cce0b6705f3bff241a5a1ed5072e943f43f5a7efd0438820141b820c0504a98350413fa08a106508310c188a1f1f0ff8b55441211f2298645b25c3645308f97614748a6b1464484c914dd984c406))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xe1d50dca86042f2e1ecd075bb86e61916b138d0dcf6ae418eac7d8c0dcc322dce71feb98418b7ae37d730957766c77ae735720c8b0f729b9043f760d8b04d587b3dcd720a6f794079ae63ffe0aff213683adc2d9ebd696d5cc3a7517b19ab9e55c82ac4109eccb8e55ce4ae410ae1ff70462b9ce43d9d92b98519b0ae43f66ccb8e15cc7ffd99720caf053fab2e418eaecb9858eb97435973b1390bbf732e6118aa4b95c5c82fdc1b5eba31589cbbce349730881069bbbce53462b138dc5cc7ffde1720e1d6deca5ce5ce720e9d05277c2e63ffe80b90b878293c1a9e08cf626c85b3b0173e7390b67bbce41cd20e5773ec7bce63ffe0aff075b82cfc14debd69070eb6f632e73c4f1739cc7ffd72a20995074782a7c13be0bdf0fef838fde27208310534b54e418ea082d2efc957e4159a16df669cb9b4529820e91469c90dccd30255b2e69cd0dcc9a418d39a1b982bbc9a427a16ea9cc337c1c5a171d449c9ba7486e608fb05779348419f65fd516009d965a4518939bb2ca3d63e2738ce106bb6c4e63ffe0ac55f1c828dc195e0a7f073fbf8e709b208bedf1cc22f574720e7d049b85af4177a0bc32f409e1fc1a76173b06c58212c1316082b0b8e9a5b3747308bd0fffb50e412d20d6905b4838bc1a5e0eaf0fd785cbc1786ac390bdb85f342e3a6c6d0b66822bc1d3aa790d61cc20c414d245ad071685c755841d4398fffa90e41c6ec970d21cc2f0d72a216d705eb822dc3faea1810ba6ac0e41d3a16cd5788820db60731797053485c757fb21f15074eae3651bb2d228dfece5f64dd3a4373047d85d5c19f60979044b8b0041d3a9588cbecc3a7571b1e7d98597bf2a34fb30e9d46b471f675152f5d968c087b355db1dbd9875b9356df9521ecf0bbfa4f6317b31fff065f822fc171e99d8c9ecc7ffdf5b266b366a8af76572a217fedeecfd76418eab951046fa99a414d20df6c6eccf754dd39f5d9f4ec85afc1b3e08bf0f9787f5d33b20a790bbb829a59db26cdeccecf3b651ad1e9d9cd18b9745bdb289810fdb85e5d530208f7676c9b37c18f2f9a904629611d3ea1ded9853c87b354302aed9a637bae039db30e1d6b6c8267d34621f5eeb6cc31e5d5b20d8f055f87f5df1b2da68fd6cf18c518a208c52f67a48a3d5b39a31496c824dda5b208310f669b4bba5b35fa7057b64b661912e5d15e6cb69a42ec2aca90bcb6f36619120eb104d8ac8c3d9b30d61062b87b5c166e0cb7063cbe364136d94d98b6782b1511d2c4d9c188836db09b30e9d5eb47e36619169568dc6cc28cc3ffe8f59048985ecc116e0ab7046782b3c3f5e0b5f071f85bfc19feef59053ca79a42ffe0cc557247bd6613ee0e2d0534b3a031eb30c89061987ffd91d2ed590f628371415ae1ed7058787c3c145e089f042f8297c1abefe3105cf831e54d620a69073b87d7c118a16cd064582f0c8ac27c7f75207b566117a0c330fffba56412fa0d7d045987cdc196e1f4f066785d7c11fe0c796724829a56ed1e959845e87ffd1cb2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xf0f9073b829a42e3a0e9d366f7c3e7eef217eb040d8306cc2460d8b04258312c1c3a098b05d587b2ca07e174d0b66b0e44173df779853c915836ef39779072ba15c32ef387790bebbb364178609b6c3bceade410ae0e8f05a78333d32e21eced5bcc7ffdfaf2b3794ebc823fb66f31fff4ebc87dfc17be0c797e3c82f0c15fdfd79841187f7c3dfeed78cebcc31e59af1ed79863cbd145f8f1cd79c2bc828dc109e0caf04ef839fc1afefc790be1bf8e30af3e97906c0826bc2f5e5dfd7e3c7a5e6117a0c337b3c825f41a260b130f9b87d3c17fe0c8b066298fe417a61ebb0bdd8362c1c96098b0715828ad5ae1f679f33c82a04126eaf197e3c799e6117a9a79053e8253db4f2e1b904ff769e7346209fecd3ce49e41302fc7904629488415b60d8b0be5ad12324f3c27911d890fe54fb1c279fe3cb21e4167dfc79df5cbfae518f20ab1042b87fdd90f21ecec63cf91e417ee0daf5d18b86e414dde479fc3c834dc1a9ec87906ff7e1e63ffe8879071b8293c3ffe0aff643cc331503718879dfdc828dc109e0b7f5eb483875ebb20c750bbf8322d5971bfb98644a76e41d6209b1042485c3c151e08cf058082e241b6e16cf0645a68c589e2fdb95edc82b15689217cb04158362c1096174b056d87eec2e7683b90b66b52442f1d83b9e824b9123fb730e1d24c76f6e62e9a0c2d4a6c676e79372bd69064482d842ec208b750c085e5c2e9a16cd0f66820dc3fae0c3106658362c3f766e41662883adb9373) (ReplayFast.packedGroup 2 0x7ffd2df20e6904ab87fdc145e0eaf06d7a75e32df30c890fffbabe415620c49062b85fdc149e0d4f4ebc7abe619120c330fffadde43d8a0dc5056b87b5c3e1e089f0fcf8217c14be0e5f06af82d7d49f2099f063ca5504118aecb9073b87b34163a56aed27cc31d418f21f5f064582f0c198a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [27, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 40, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 2 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124)) (b1 : f 1 = true) (b4 : f 4 = false) (b12 : f 12 = true) (b16 : f 16 = false) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 8, 25, 32, 41, 65, 87, 90, 113, 152, 168, 193, 207, 213, 248] := by
    by_contra hno
    have : (neg 1 ||| pos 4 ||| neg 12 ||| pos 16 ||| neg 20 ||| neg 32 ||| neg 43 ||| pos 45 ||| neg 56 ||| pos 76 ||| pos 84 ||| neg 96 ||| neg 103 ||| neg 106 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 3 : Nat) ||| 2 ^ 8 ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 41 ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 152 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 213 ||| 2 ^ 248).testBit k = false
      have h3 : (2 ^ 3 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h8 : (2 ^ 8 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h248 : (2 ^ 248 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h3, h8, h25, h32, h41, h65, h87, h90, h113, h152, h168, h193, h207, h213, h248]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 248/2=124 by decide, show 248%2=0 by decide] at ek; simp [b124] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b1 : CertH5.Sinz.extAssign p w 1 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (1 : Nat) = CertH5.slot 0 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b4 b12 b16 b20 b32 b43 b45 b56 b76 b84 b96 b103 b106 b124
