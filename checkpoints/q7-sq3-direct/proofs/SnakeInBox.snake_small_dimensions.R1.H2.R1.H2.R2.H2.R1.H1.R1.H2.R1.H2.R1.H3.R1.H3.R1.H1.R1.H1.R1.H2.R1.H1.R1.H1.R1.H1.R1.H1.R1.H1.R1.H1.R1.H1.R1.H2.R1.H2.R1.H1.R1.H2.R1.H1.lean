import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 1089541))) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595))))) (.fork (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 40133315338245))) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709))) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 25840603750407) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113811198697607) (leaf 1187857)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599))) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279848181778) (leaf 84023517546404981246148614)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782161559) (leaf 100615985488007)) (.fork (leaf 118208171532423) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 122713866717090412722577554) (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 18143619768341) (leaf 13745439023113))))) (.fork (.fork (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119309428007063) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)))))) (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236557))))) (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085))) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 121506572230797)))))) (.fork (.fork (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 34636696870927))) (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))))) (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623)))) (.fork (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621))) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))) (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88253503491431971867082756) (leaf 88255274378863047984037892)))) (.fork (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))))) (.fork (.fork (.fork (leaf 125906229469349) (leaf 125905424130181)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576176900653188)))) (.fork (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))) (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)))) (.fork (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128105521160359)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786))))) (.fork (.fork (.fork (leaf 24741897609229) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59926403964941) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444))) (.fork (leaf 103915460059301) (.fork (leaf 95119232770189) (leaf 130303739125925)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))) (.fork (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 61027123585067) (leaf 61026049810447))))) (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (.fork (leaf 105015105904807) (leaf 96218744414351))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783081))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))))))) (.fork (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299797) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 103915996995749) (leaf 103915996995733))))) (.fork (.fork (.fork (leaf 99517816152213) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))))) (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 34638307581975)) (.fork (leaf 65425170161703) (.fork (leaf 65425170161687) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))))) (.fork (.fork (.fork (leaf 105015642841255) (leaf 100617327796375)) (.fork (leaf 135801968418983) (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541))) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))) (.fork (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 35738356146207) (leaf 96114251522628260181950494))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317))) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 8657575993) (.fork (leaf 4362477601) (leaf 8657575985))) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55530505150469)))) (.fork (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 56630687948871) (.fork (leaf 98531217821735768226848834) (leaf 98530627489893313900199942)))))) (.fork (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 98531217821732469624815622)) (.fork (leaf 98531217821735768159698950) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 1646665) (leaf 44535120453701)) (.fork (leaf 40136939708425) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576)))) (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128106595147973))) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544))))))) (.fork (.fork (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 51132458688581)))) (.fork (.fork (leaf 51132727140421) (.fork (leaf 59929625501773) (leaf 59928551661581))) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 121509793800333) (leaf 139034586759936223286427788)))) (.fork (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 52232238784583))) (.fork (leaf 52232104534087) (.fork (leaf 61028197556295) (leaf 61028197523471)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 122609439694991) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 62127843434573))))) (.fork (.fork (.fork (leaf 62127843434569) (leaf 62127843434513)) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 119311307415701))) (.fork (leaf 134704738771093) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 135804250415303))))) (.fork (.fork (.fork (leaf 122609976533143) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 66526426882121) (.fork (leaf 48934106505241) (leaf 66526426882073)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 123709622493385) (leaf 136904298930389))) (.fork (leaf 123709622493337) (.fork (leaf 119311307448473) (leaf 136904298930377))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))) (.fork (.fork (leaf 67626072694811) (.fork (leaf 67626072629275) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718491165)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 123709890928845) (leaf 139103322218709)))) (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261))) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 1826911))))) (.fork (.fork (.fork (leaf 105785658228184424664186958) (leaf 105785658228184424664186910)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (leaf 140202833862815) (.fork (leaf 123710025212121) (leaf 141302345490653)))))) (.fork (.fork (.fork (.fork (leaf 141302345474265) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))) (.fork (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))) (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 64328745918563)))) (.fork (.fork (leaf 59930162520133) (.fork (leaf 59930162520101) (leaf 64328209031237))) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455))))) (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))) (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249))) (.fork (leaf 136904835899593) (.fork (leaf 136904835899561) (leaf 128108474212521)))))) (.fork (.fork (.fork (.fork (leaf 136904835670185) (leaf 147498100659037338362216648)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))))) (.fork (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))) (.fork (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 62129856700463)))) (.fork (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 140203773452463))) (.fork (leaf 131407143362735) (.fork (leaf 140203773255855) (leaf 149311710749391465442230446))))) (.fork (.fork (.fork (leaf 1974385) (leaf 62129856716849)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)))) (.fork (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))) (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438643)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867061) (leaf 66528306044981))) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028053) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641074869) (leaf 139104664461493)) (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 2023543) (.fork (leaf 66528440279127) (leaf 66528440279095))) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204310192311)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 2039929) (.fork (leaf 66528440393833) (leaf 66528440393785))) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 113643749955258445950943320))))) (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825207992)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8255332459) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845)))) (.fork (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019261))) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 2105473) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358772929) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4260105))) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210967) (leaf 4260119)) (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041))) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4325659) (leaf 4342043)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4325665))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909))))) (.fork (.fork (.fork (leaf 4358445) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381))) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4276549))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))) (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4211043))))) (.fork (.fork (.fork (leaf 4243811) (leaf 4276579)) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4211055) (leaf 4260207))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4260217))) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4407683))) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))))) (.fork (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077))))) (.fork (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))))) (.fork (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4456871)))) (.fork (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267))))) (.fork (.fork (.fork (leaf 4522419) (leaf 4424117)) (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509))) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4424129))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4407751)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4473299))) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4424161) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4489711) (.fork (leaf 4440565) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4407807))))) (.fork (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627)))) (.fork (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 14362001427))))) (.fork (.fork (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067))) (.fork (leaf 1204315) (.fork (leaf 1794195) (leaf 15033171987)))) (.fork (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))) (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176))) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))))) (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 117657945423896) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14362001443) (.fork (leaf 14362632278) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 11543470124))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))))) (.fork (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 745539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794115) (leaf 1597531)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 117661166649416) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14362042454)))))) (.fork (.fork (.fork (.fork (leaf 14698594390) (leaf 123159664394326)) (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062)))) (.fork (.fork (leaf 16309207126) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40047ff963a9081804c803cc81e780f408f4626da54c0820023ffcb1be881703b401dd01de60ef7477d936d0a4941dda1ffe58d6479783e7c0fa00fab07d721f60acc34ac21ffe57fe45cd963410f344e3d0f430fff2c6623abca4a03afe1ffe58c6477501df117544db41ddd0fff2c6021f801fd6cdb405d50fd787ff962d50fa40fc743f301fa4acee851404c7937290b30a67a1ffe58032c4ea326c0c9c0c9e064f83edc17de05fa07fd359dd0a280a2a05158145815b60ace02b482b581eec87b044c791418334c3ffcb0c00ff707fd83af81f5e0fc607ff8276cae9007ec6c48028dac3643ffc9b6a0a7e02a481518151e0f1a43e623e190d1454cd451502b68159c4727432f023ccb0f0a9e4436c2f3fd1a3c06b006bfcea28200336d48a7a462c231e2cec5122c8dca446d8346c10348d7e8c7b0fff03451618d14540a2b2c3101ee10f5cd3a5372d0fffab610fff051553da8200360b90fa207e407e7820280bf05677428a028a814560516056d82b581ed48f5744c79509d79c2cdb5062b160dc8de4453b03df216e80ba24a6043ef236591b2e8d9a468d834780d220d770374035780d7c0dce14fb0674a6da82bb80a8c277544d3a1ab91a3606d402e8d422ac16336d1a76417589b6858272b3bb580478fc145014540a2b028b02b68159c0ad605d501e291fb40fde03db23d69a574898f06258a7911b5e86d8436ca36d91a360d1e0348034981a8c06b006bf8353c0d24544966e5a15180f92d448432f4ea287ff83f280ff8cdb405d50fdb85f5a336d1ffe57a22bf12302c0c0c0cf2067983b181dfc0fca07ff01ff1afa4078e44c7136d01fb68549051b12abca7888a2a051581ee91ebeb9883c370fff2bee21d781dec0f3f03f056f0abeca1e680f4d3a2e0802d7d5441383baab3f43ffcafa20fc6add30486aef7040144c795f1d08240eaf076515f219b6852490eb5579d1d2f040145f5a276c146c56df020035df0af6487d107e703f3c101405f807dd359dd14560adb056b15b510a9257850f1157b066da0fa7abd1a29f815dc057002a495e94acee8a2a051595988aedf314a1936576f1e3f4db4adad0e9a075703ae80ec2577c9bb1040047ff95ded0af40eaf077501e680fa207e007e323f281f9e080a02fc1595d0a280a2b028b02b6c15ac098f2bbe03ee9ada8cdb5062b01740952a89a746af234781b2e05ba94c10598a43904014493b5cf914fc0aeb02bb02bb80ae04e8b2bb7a209c09495b1e080289276bb4a104812960ec6adc70fff02a315d8d0fc40feb43fc56ee8200a2fad1ffe575a457d815f80fa40fc743f356dca921b5d450fb207da03ee159399b680a2a27a48fa7aba3a18c81f36868a2ba481ee914544f35ab5d05069d7705989c474db4290e03f681fbc56404515028ac0f6cb9a81eb5040145f5a3ffcada685140515028acae64899a03d0a1e901e9d38ee17d68cdb47ff95bd118160c6b031b031bc19e40cf3076303bf80ff887ba47afada8d131e06f1037801c3893deaa0e0f0da37cd0df486ee06ef81c081c540e272b87a2b9815d4051042780a06ab850a8510a24855a082e117d8493a2b7c158c429b2b7da1bb81be60e26285502819094c84f007032a9e91bbe38ae124e870207150129954f4889702784db287ff95bad0ebc0ef603f103fad1fec4f7426da0fd787ff95ba01f8f490e0802d67f0200b5b8908240ecba49d040145f5b5b6515f6057e03e901fa4a0c485989b954db4290e03e9c1fbc098f23794dcea74595b2cad9a863203b101dfab27d580918975b2a0ff159f20802d6c6441383bfab3f42fad19b68fff2b482302c19e60ec603fe21a289b680a8a14f223f6d9e6a0daf436ca1b691f368d1b034801a440d6c0d7b06c38353c0dd40d7a2b5315a08146c56a3493c90688573015e015e55a6e0802ce3846fb21bc40e1c0e4b027a3217c812d36d49d76d21f54219515c1bb689ea43e221bb813561bcd1ebf0fff2b4503afc0d144db4054554c48200a1a289b680a8a062b9527d0eb48412a4390401457793a3e7a54209c9b68521c1ddd0fff03af03bd81fd68ff62b3823ae81de6079e03f001f889b69533a0800d666420603b3c0f320f4a26da03cd9a49256011e0d566042ff01fa0acc24db40fdd0598a49504006b2ba102008140eae26da01d650d1454d7ab35564e45fd03be81f96564f078db36d0a4923f6a9b695806ac80877103e881f48ac04d64466da01a2818ae0a8aa9230f0f66da03e9d0bb148f2ac74859826ea936d10af40c56ac2d0400449335889102e08cb023301dd0100e040603bb35809ac5a52490ecd0a8a04ed958a11a360daf53c90d2a06a314e34683c891642600877ab0fa15e80d15538eac300fba2847b1ca113b6068a0545549aa9bc3509e90e43ee90cc8068a2b003578c0a820a86053f01e211f1e87be44c7158150af0100843a221bc652ed36d4146c05ba974f55ffabfb068aa9af068aab1d092744a5d2be834503ffcabe288ca03ba03bcc1dee8efb26da01dd9a492342eab5d04014493a3ffcabc48827025201d240ed2077c477f136d01ddcd249076722a2aac742fad19b68fff2ae7a302818160cf207a301ff1131e4db407edb56b914fc0a8a054301e390f888a36a76955ca43cf01f889b6854d7a9b30fff2ad7357050f3207a066da03cd9a4920a8a1e0d55b56adca3ab8ab740759692482a2874b536d60b7556dc9b694e2e0b3054d7a7470fff07fd83f1c9c4685982a6b94ea878d43ffcab465599476781e640f408f4626da03cd9a49254d71e0d040047ff810201d5c0ebe43b0936d0a9ae4dd869248e96aacba1dd2ac743ffcab24d58d6ac722ea877bd56391df64db4290e558d8332558b8332137541ffe557742bd03ba80fa207e007e323f281f9e098f2abd21660aaf68b9b02e81302c3c4416e99e8c3ee9146c3ce0a1710beb466da3ffc9b6854e304ed953c918d606360637031bc19e40cf3077f01ff11fb6d56403c7228da9e6422dc131e0a362aaa83f99174e2848059302f580b68caa9472bb02000ddc0df395bd4db505cf92ae017540b461fc7948e01ebe8c7a2a8383269192cd2bc03e222a3caa2cd512437421ba91bac8d1b034801a440d6c0d9f06d5837280db20d9e0335233593a0610f242d081970194e060e060d8910c1f36d5264377037cc08c8888602d4aade44fdc10051bb60702071b8395c8358d21f5ec321bc415cc0aea25ba226bc09e0082a5e8c853ea75da1ee915cc3ead372d4db52a80a36bd0ce88d1b055581ad81b0e0ade5a62a283a6e7d36d40dbc8dbf468d81a400dccfd829b6a0c96695fa321821e48dcb437334af5242611d5068f01a4015560dda06c54ddc87ff953b41ddc07ec47ebd4dd87ff953a00ef80feb2a6bd4dc8493b53950949492aa9ae54d9a9b90fff077583f1d0fcc0fbb6a6bd397aa6bcbbd87ff94871a7474e461fec53a91faf0fff024302a28a99a8eba03cf01f881fd68ff629f98fd787ff9531117f6076007e581ff81fee8fda45d5506c87ff952fd0f3207a069250f3687ff936d4a9400ffb075f03ebc1f8e07ec44ed9528953c88daf436ca346c0d200d8703760353c0dd411fe290e22e6c146c54a34547815181f0ccf3f0f995400a889538c45cdd24184ed952690ea80eae03b2128383acc2fad19b6d4914607019e01fbccdb904c79500a495c263ca88e524c26da9423d1736538c6a11a312c9e6a0daf436ca1b691a3606900348835180d6c0d7b06c3837281a9e06ea06bd047f8a8ea0a362a2b547382a302ea83e4d36d4a88807c947bfb2c98a8ae07b66197a27380ac006f1027a21d101c349008037702bcd1c5c0e3702a9028e87f70a9d25b4ea197011d6066945230916a6dad4288547951100f92d44e437881bc00e1c07368df14db503a20402096b24b1e1eb54dd202e887ea83e903e9d175548f21ffe4db52a129509ca718d42346d7a1b650db48d1b034801a441af60d8703760353c0dd40d7a08ff02ea81f0ccf3f03e6328310de20df60dcb01ee19c4219d21ffe29ea1f8d051e2853541d94f2538c820022bdc15f407de65078f8f87ff9506996263f1aa7188c4b14f2236bd0db28d1b034801ad80dd4540a05d503ffc0f98d33603dc33ab6393d28310de20df6258983ffca80652460f5d53d6a4470fff05d50ffb866da3ffc12f453fa4677949287fdc3ffca7e48eba077983eac0fc00feb45d5509f87ff94871173653ed45d50faf87ff94fa9131e3bde1ffe53e745d50fae87ff82ea81d7c0fc6078d21a28a7ae07cc69ec03e19a718ceb5455d90c859ebe1ee2a14d0c869603283217d68ddb46f3a1bb80de80e1a0737027a909e889ae7f6f048607ff94f110eac0ee707cf83f191f954e8e19b68fff29dd94ea919e40cf303fe226380bb0faae19b68fff067701d900f000fb629d18ffb866da3ffca7548cf2067981ff10bb04aaf255f31f806ffd4e991d740ef307d5d39085d7521c86f9b3d4151ad4e750bb0539729cd148710fc14e520f1807892394521c8493a252ca4923a5e0eb00eeb03f4d39387fb5390a835217603c4c2eb878d43ffc1dec52481fd70b9ba4390a8aa7090fff03f623eec1fb60fd7077703f7a959d36d40d144db422e20734ca6eed37c07ef52ba85f5b4de5181d492aa4960baaa11f0fff26da83fec1f5e0fc72711b36e4146c53446920b4cc81b5e86d9468d81a400d5c06b606c381b781b940d4f0375033590cd491fe2393a3ffc9b6a065e19d881f3149ec0f86433a32831a14c0cfa067b819500de20ade464b237d80e2207140dcb12c1d13de07b869652283a6cd536d4116e0a362920b4cc8a66a86de46dfa346c0d2006e6066b219a954371c9e94873d769b6a4727655c532687ff936d40aec43214703b42980de20f86439b0f53c8aa4432f0f710fff26da94c010dd08dd6468d81a441b3e0dab0371037281b3c1d03066b219a953d207cc522183e1949ec4a0c432b342980de20c17060d837d8192c9b962583a11910f708886064381684363885a944a705e2820023ffc9b6a52bf46e52372d1a360d1e0353035f81adc4e256976a15180f9888f3032f1182d676aa9861ffe52df437881c380e6c4a0c22a901f3109e8c32f04798197809b847150f710fff26da837d81c0e0711038a06e580f7089ef22a303e19960e8ddb46f3b4b290ddc06f40557839b80f5cc552379b0fff26da8376d1bce86ee037a038681cdc45520f9106f343d7536d5fc5c3b1a92cd36d491e536d40a3cfd1683740fdb07d383f5c0eb2098f295946eda847a2e6ca55ecdb41f4d5270428a028a814560516051702b6815b60ace056b14a7ca540453107d383f6a94f514c47ddd14c43bb54a5d0d18098f22988fe340f6cbabf1eb5040066da8263c8a620f3703ac81ed91eb4cd1b63790174453cad28062a2a2a3c0a8c4a9547bfa1f258ab6b3b144798212e2c2d36d48a760f7f59d8a3729839a44ca068d9488d08b40d5f06bf01bc47f7441a8255807c9a92d01dd81f760fa7079b83f680eb2525d42431498c131e0a8a237940e2a6da813000ba229e5434502a2a553d36d437ac068a9a3708b78a63040147ff8104408240eaa075fa3b281d96524e66da02ea83ad536d0a3ce1d6a1f768baaa0d50baaa43905d8a439078c42ec509fa6da92c1d208c6f369c46859807ff81ff01ff60feb28f987ec87ff83ebd0fb407dca16d0927691a27255127e6c720802aa3c46f9a1be90ddc0ddf03810395c1c4e3d86457302ba839fc050444152225c7a3249e20802892746fb0381d52041005508647e18f270beb466da3ffca3e68c9b0328819480cf00764076581e000f040f4b07db03f3c0ffc0ffb68fa228b80d144db528fb225e815e405760577826387a5e8f1f437881bc00e1c0e4b039911e5415144aa71e8a87f4a6dc91da078fc263e495c3ffca3da8a97075501dc8a3c23eba1ffe51e7476501e041f6e51e11ff50fff28efa1d880efc07d907fbaf3d8942d42e60d140fff051b146c914540a2b28e683afc0ef80faf03d721ee1a17286f106fb0381c864241cd663304014493a2d18a382887f0220025280ea28e9f423131c40131f469aa376098f238423b691daec7107f350927466da2a78153e0551077301ed11eac898f709f04014493a3ffca33a887f0220025281d7ed1a042bb02bb808c48df346fba1bb81bcc0e86039a41b68231237d90de343361ffe50b3289683bdc0ef807a007d783f18a17286f106fb0381ca28a0fff28c603c6993db38ce1514432128c2138d118960fff28bf1457c3e6536d423fc8d4f434801b6453c938d21ffe514603f8a2e7c9c68cdb50313018a053c88daf436c21b650db48db6468d834780d2006910693035180d8c0d9f06e501b241b540d4f03750369c0d244e2542de515485f5b38e19fdc8ddb46f3a16180ddc06f4070d01c901cdd3f72080088f3032f02459171c866942e333a95105c042602c8216b80b080b5b78e94f46960f0fff26da829f80aec0a8f02a3015241f0c87cc478d344c553c88daf436ca346c0d200d8703760353c0dd543921ffe4db5257c92bb03f8c1005124ed0bd4465011a008d2046a046b0251c0ed20eea020701280168c098f03321444915dc1008474321d110ddc06f106f7837cc08c8ca9c089d08b72882229f8150c0a8a03b723b3994829b2c46ff2377c0df0071a182c844ea87a9438da1a4cdb504ed81524151e0ece43b72fd15173e077845930a0bd2246dad29b6a29e446d7a1b651a36069006c381bb01a9e06ea286921524151e0546076721db91dbe91fe9e7d4db5232c943101d9cbf9a076d31bcd0dbc8dbe43702346c1a3c069106bb81af81b1650d1271d50cda6da82a3c0edcce2124730beb43870392c0e6c4552059fa168109e885868aa70490437f237fd0ddc06f107430399e0db542d8942849ee45774e9f837850ac8831b2a7674bc1dc41e5c07d1a13f0fff03a481d501d7c8b46250a0f3da38a4392c0e6d42560802855a044b8e325b524381d0e0886f106f301cd83c48c55267bf508f47ebb3d391ccc8e67437701bc41bb60e6b0725915489d3285a04575917f9161ed0b6124e8cdb675022a780aa204a107d3b42000f688a2f283603c3d131c05492521bcde8283141841e1e898e05a3010051e1e8549051b0f3790de20df206fb01c5008c888c7671681249083c4fe7089d4f69428350618200a2fad1ffe0afb02bf01f480fc40fc744c7c579a7b5822dc9ee8505a05a313e380d1541660fb328369f58505627b6c7088200a249d19b68a9e054f815400aa204a106750263c146c3cde437882a281be40df6038a039dc118e846444431402116de08af27f383d59089c8c7a0415820fc107c041e280a83e391576502907bda6db90a528ddf038ca386c1c9406ee0735c559a6da82a989ef68ade45cf8361d0d888faa468d8347895428d9b0374035b81b1c06d006ed017800b42417238774db527eb13fb91ef68c4b22a92f53d1cd68b9f037703ea90e480b2633f704014493336d47a2008af27f383d59089c883f27f5a2b2c15760abe07c7224f99fac0f7b446d13fb9189646f35ea7acf6d173e05e025508faa82d0338e1208c1c929f9a4fd907c733f587bdc2fad54788ddb46f3a1bb80de80e1a0392039b899d845520304a13d118942cfe154c0ade66e049e08200ae1908338044e671c220f8083c4552658a05298200a29689f840f7b5c3206db9089c8ddf041f0385c1c3672629ef6ce4e45cf8312c53c88faa67a3036bd0db2aa3c068d81a401eac86aa035b0361c0d8c0d9f037601ba8154c0c7a9bd54db504bd02b3c0ad40ad708ff225f80d4cb4c5068d81b789b6a29e4255c11c211f548a361e6f22c9817ac06f106fb01ca01cb408c742d1022780b6886410ac34dc8a6da829f80aec0aee0547815188e1087d907bda3e390d140abb27be215a812fc34c514f212ae27bc53de49b6a4eb58a8d0b9f2383a3ea90de20e67505f0927466da2eec0bbc098f279e33d442f942bbc79bf3d2a1f6e07fa941b4f6043e901f888b584dc2486921c090ddc07248b634f499eb50e07437881bc00e6c4552865d0927466db2835177605de27a78f4788e48cf3c47332bc422a9428bc7b7c249d19b68bbb02ef4aa985793d2f83da228bc131f3cf617d68ddb46f3a1bb80de8072407373ce6a6da924b675ad290e383c28d895528e664733a1bb80de20ddb9d33092666da93bc918ae29e44313033380ccc0daf436c21b650db48d1b068f01a400d220d4606c381bb00d600d7f06a781ba81af411fe278513c4d08f008ee0e21824f98c868acb05539c7a820033c2d15960a6b45372d2d01394884b09134db58c870abb0493336d453c8866606d7a1b610db286da468d834780d20069106c3835fc1a9e06ea06bd13bd4146e4ef4224b4db5398b08ee1fde093e8200224999b6a29e446d7a1b610db286da46db2346c1a3c06900348834981a8c06aa06c3837280dd80d7f06a781ba81af4069208ff13b2d08f008ee040d224f99da20ade42ab4ea5a6da82b2c14cc2444433a219f0334c1001124ccdb5024622459105c081a442593ad91596055e049f22368146e2eac4665464385f5a336d0c6c0c6f1e9407ba8e0eb36d453c88daf436ca346c0d200d8703751cc594f221b610db48d1e0348835fc1af40a379d494db50ce908f3032f1125a31e8710d4fbc263e38ecef7479a486f1072581cd88aa516ae0802ce9217d7040145f5a418d0de206f003870392c0e6d159a0de206f003870392e3c9c100517d68fff020a013301334074e03b501e601e7e07a143d203d38103e060427392312c9b680f3745d5138ed15d605760831a44c84f3538f49c824db4079bb390d090c0b4604c7828d820c6ce3b6376a1bc415dc054605cf837ec0e640e7e14ff83ce9983c08c7466db06d908b20bd6059303999120c0b9a4377033191c9e0e5706852ef5a6da91bcd0dbc8dbe43702346c1a3c069106ed0362c7d94489a1e0e85499c77068c02a50263c146d387a9b680baa1e6f098f227906f11f25116382322231d5016be678e914db5962504644463b38b40924849163b09db5837f21c010ddc0de606ed839ac0e4c45528e914db508ff4dd287ff936d03f6536d40aa80caa51f3040145f5b376c9bdc8afb02bf02bfc1d5c077407e5938288ddacdf367062f3490de20e5f03994da787ddaf40a3044312c8c1086f107258397c0e64074002cf033691f769bf146d7a1b651b6c8d1b0348034981a8c0d4f0349019601efccdf21c6e8789a6da9369c23d611fe9b29040145f5afe85133444f20800892666da82b79157c46fd449f219d1182c088f02f0840dd12b4c7110b5546fd15bd0f2f03e80ed75ec34100108144db40eb30400440b936d03bb536d4173e3f6112350aaa9b67466a26df13729f194a8d4dcb415e89b683eee1a9c86a8468f01a440d740d6b22d1040166dd8beb94f2246b86c3c100517d6c9ee457d815f8dd1d36d4145c0b76026049fe879dca2582cc4d9384479c6d9989b28f50de20e2743870377c09e486fa039001181143c2bce19b68b9e07df2da609b3c0bea45bfa3999195c6f1e19b68bc702f2128f033d43ffc0aa40aaf03d7228ac2e0512b20a84da7e1ffe06640345031589af684c8074d81da40f2c0f2e03cc83cec0f3c07a047a303d281e96098f254803c19151405d0051b11bc9e4a43ffc944a4d60464d81938193c0672076383b281dfe078103d303edc0fd007fa07ff03fe99ac80f1e44c713545145c0b77975f0a8a02e8103c0131f1bb61ffe4d4f431901d880efc0f4703ec83f2c1fde07fe07fbb354c94003c6e131c08b72298a2e6e4cec249d1ffe4a00268f134849a48cd4642521346c3be4249d19b68fff269d22eec0bbc075e079f81f881fd6898e051b3e5987ff9346c1d7c0ebf03d083ebc1f8e4d252298a1318173605ce03f8a28d80a922f991cc4123d90dfc86ee03814b0785174a3587ff83c690f19346e1ffe0fab268d8fae87ff83bcc1deecbbd44c78249d19b6cce3454b82a78153e055103aa03aac1dcc079803e901f680fb804a20787a17589a0a851402dd49dda0dd217381f548beb6672a2bb80b7449cc4515028ac0f688f565c2c133a91bb68dde46f3a1bb81bbe06f4070d038981c560e6e1c16a26b866fa281a0802b3d24415237f92204e09e0a9249c66d670beb661da145014540a2b051702b380ad20ad6266893309181c0c0f076581e081e3ec1ba45cdc76885f5a336d181606060635818d818de0ec6077f02ffc180c078e60dd22e6c0a92e40e0802892745f5a336d98d28afb02bf02bfc0eb00eeb03e801804180e07896298a3dad0f588b9b02a4924f171aa4bc525e1931b899128bc702f2019e9158e0bd70579a2abc1efccc8f264d924b9094c8458023f1e018381238191c0e86ee06ef81bc40dfc07311a55af46d0b9484dc8cd30d7e46bfa346c1a3c06ec0374c70d8493a192017cc8bd702f6131bc094c8702437701bf81c34072e07378124916fe8631046b82398194e09ea47bf226780a4c8d7b468d81ba25e5c225e32443a191d1686ee037a01bfa5e352c5498c24c622631926741d2d3182087931821d35318298583b3a08028beb6629226680e9c0602030203c1d8dda854902e706fa16956cbd01e7504014493a2fad9878887f0220011041d2e8751474fa152408c08df3437d237d90ddc0ddf0378838a81cd60e2703873960a3793e32a61883c7c1d2e078e078383b380f1205ba051b11bca59e530ac982e8efe03c1017580a9328d208028927443f811001d8c0ecb02eb106e90b9c0eb75fcf828d8118c8cdb46f9a37dd0ddc0de6074301cd22a8d2f6882dc4c1243ba01f426055303d1e5e05ba940f4c0a43b40d07097a306ea8ddd1c6a08028beb65f1a18200fcc081e020801804180e4a352298a2e6c927885490324028d897864bc50dc38418d0de20dff070b01c300e1c07381a55b24b90922863107052120013d486f404ed226dd1d1638d50fbcaa0c82dd106e91736040145f5a152493ba899a03d2113c85f5a3038181e076403c003ed80b7405d624f8492b85cdc9dd870f21bc41bcc0e070380492e866db24b91c1486f40745afd18705492e871fb2f04390c39991cce86ee037881c081bff24ba0eb2078a47ed83bb81e6e0fbb07ef03e9c0eb4098e051b11bc80a924b9595294b820667a37290dcc9d35468d81a4010d72672116e4b9442fe02fe817f60c660633818d018d40efa05f702fcc0cdc0fda64ff831581e36c4bb45cdabcd820032e2109920f4a079b2315897168a8a02e8411c87832af351736f14a96ee8c5625bfa17f81dfe451f45cd8174093ba3c7a96eacb7803c42af35962c0b9b25488f5782e83ce383f703ee896792db2080286f00387038d809e4852c4274823a841552d2896b00f5a4557826ac962c078a454512d6518964b4b0dca9182115e686f10f5ca1c381c6c2a4266594b26966f4b4f46258a7911b5e86d9468d81a400d6c06ea963d2bce03c522a287c648b9b82150beb44e701580542885580ee5a1bc40e1c0e3a2197b291d09e48c3e05273fb9862b106e9173649dd15f32a1f8557826ac963e0af342b08249d13d49f31070d2386d094c86ee06ef8225c0e200e2704f7c16f871fa1c850ddc06f106ed839ac0e1d1be20ac0795217d6a8430de6a27a909e886ee026c013a9fcdc781082b42e6e0dd4bc4038cc2eaa50852c4195832bb295fe4b0d650a470887ff81fc595f24ac1051b11f81e6f41005124e88c7423221164115e6dc20de20e0786430ddb46f3a1bb80de8072407374af187ff815240a8c0a8f078d21f311f0c8b9f7daf0beb62a902cfd0b408b2766cf0b26256f828d895c28ddb46f3a1bb80de8072407371154859fd2b7979be37da15d72b56080288c7423221164115e1b74441521bb8107e65c2080289276383a1bc41bec0e070463a119108b208af025326dd1089206ee041521c901bce8b3f437a039ba2a9415d815de3d12864304914249211c411be4761151cc72c88ff22e7c0d4c8d1b06e5033590cd48cba4583065e53ef0ddb5754812450924c72e42bc476182f922bc82f8c1001173e45c40e698cf99239d2a4e17ac0b2602f92f3b859f46f8e2a942fad1c9607360f1231548135c1a37167f0aee4eeb47288ddb08f222fa081a82cc4a8f82a49ded87ff92a291e8c0fca20dd07fca543a16e894bf29829504067443742346c0dbc6e2a0c780aab253e329e51de6079e94d90fff077b81e825364100194e884c904cb016e8f3cc1001124cca6c4465811988a62c6a125328766a298a2ddc92643d06064d327a85885189e16ee4932252f929800bad1bb6543a10021b2c9b800d990beb4378037fc0e1c0e3a039b06cf9949ec6f8447f013a4187c11b54973891f85f5a1bc00e1c07360d9f31be10c1284e920890beb438710cbd2088d2ae0de20df6372d04014493a11a009243b3a0a34282e124e8e864745a1bb80de80e66070517c185bbc98d8200a249d19b68468023483bb909249ca54d8b306e90dfc85ce037701de11d0d153e1ffe05da03ae03aec0ef40f3e03eb03efc0fc20fea47f703fc81fe64a0b25070fd683788f4bde6942bc80aec0aef1e6fbd2f84c7c53384799cdf85d50263e38441bc237bc166094000f1744c74a0682eb49dd845b928089336c6ef93330b9b062b4531845b8315a496527e853c8362508e7462686d7a1b651b6c8d1b0348034981a6e0d4f034904739e6c5277c7ef4a898200cf3d6304c249d098404c4094d06a646a7a1aa51a360690069301b780db20dd714f21b7ca3298ade864d81ffa4c6d276d18ad24ca124e8cdb64cf22a5c153c0a9f02a883cb80fac07d907db812880d140c5602a492708168c3bef42e703ea937a2872159b121bc408e4cdc20af041ba42e703ea993400b5a05eb0e0940be487b442f011bcd0dbc8dbe468d834781b3606d002d0926a11bb686ee06f981191110c16790b5133d246ffa1bc41bec0464551e02218664e3d5a1cccb7f21ccf49972377499b868d471c82a4828d95e6c435818ad1bb617d68cdb431903d181fdc0ffe05ff8301819d606649303471e4df8a36bd0db28db6468d81a401a4c0d3706a781a48220b17fe18ac49471dcf217381fcc89274324015245f3248f6437f237f91bfe870043770377c0de20de6038101c780e0c070a072f039e80e420e67070f01ce40c62495d42f20129908fc05ec02fa22b9893c5256d0af106b2124e8be6451b017b013d484f44253211c0929a0af34258a6dd1501609cf1595040142ad0156054d009b742110b8685e3124f517ac05f247332399d0ddc06f1038101525e6cd24cc7f3415e81d5c079903e901f880fcc0fbe462b0173a376c173a0dd42499127607600763b5b897c809278567becb82e844eb85f5a336d19360650032881948194c076403c003d2c1f6c0fcf07f981ff80c0048f507ef3240092280a36062b114c50b9ce27e08028aee02bc031588a6285d002e703c7d0fe88491592f2e6200dfc85ec0463a11910ddc07300dba2216c2e6428d88eb00c562298a17400b9c0f1f43fa2ba7515dc2f9967a5092763b403c7d902488eb242f123610e488e4b437701bc40df807020398037d81cce48e123f7a12990af0736208028927449f922410858418b4230a15e012be2faa915a48d1451b041a1548406f1072fc76c8493b232512de04b902fa21cd11bcc0df736cb04014493a12990e048e064703a1bb81bbe06f106f7837cc1ccc0dfa0378017d117d4c8b1440d821780858418b459f211850a35204608028907441521720cfdc249d0d100ae6057502bb80af00a8a244b21bb81be6072e0463a11918316096f244c012991c0c8ddf06fd01cc64484249d12b71db21bb606fc071b81cc09116488f1e8a89078200a10b80a783d150909040044932249d0964096f025c8231d0df48df646ef81bc40e34070e2436a211c0904048103fa23e79173e1d036316037291a360d1a03530206923fc093e423609168200a20a990beb36f03fa22429173e3fb9029e23ddd09e00a2a1ea7814a87c5d1ee4200c1005124e8c4b2420a2ba815dc05782428224fc12de47ef0463b1f148ff6fde6909a872463a58e4b8200b1f148ff6082a46edb1d84392a06ee0384838680e3247fc13d504014493b20a9127e482b059fa2178906886ee06f98399817d4895f905906fc0dba0241d0b9005f4439a237981bee0a3608c947341c974828451b47ef8200a249d0b408b3f442f120690ddc0e6602fa212e40b9004a64483a4ba470341005124e8ddb0381020a9094cc7ab041f919c851b481085ab044e8493b20191bb686ee06f981cb808c89b1c44af8256c2e0c10058f6a8688057302bb8151447e223fb020a954a66da214ac26de08028c4b02d0220fc0844a88654a604014232220fc083c05c251ab072e8200a1c911c948e4b43770377c0de20e5e06fb0231d08c8c002441fc771a3efa392d0de306b20802c7be041531f143ac28df3437d21bb81bbe0e3703980397814f40f9e63b62235c08e80f8b42ca017300fe88b9f0479918b07dae8ada122d0401462582cfd10b6085f0463a4af027a4112408c886fa46ef8397a3dbc1681084427aa161c05e416ff1068437881c381c740e4b072f81cc88f1a47aa5521476c952809278200af3b47d5a08c7423231e8d161d1dc60802892744153000910b40456045701bb814f604f242532728d1bde0501089d0401462581681167e84f444f52217c084420aa14fc057023b821c090ddc0df30463a11918e908c4b034501518151e0f9e47c5b1de08a8c3ed747bba28ac47001ec608028b9f03fa2173116560b3b0415210782e151da90ddc476b093c217915364a90893c437cc1ccc417a0a92474442bc11d398eb004925e912249d1bb686f0437701bc41be60e070463b1b502324249d0dfc8dff437701bc41bec08c742323062c12de6dd2092286fe46ffa1bb80de20ddb8359040142d022cfd107ef4868e840a365677472e239a812498e640492451b0249d3b6aaa4206fba12991bcc04b94eb90dff4378828d883441c090ddc0df3051b1db586eda444de8c41005124e8ddb0381340e82eb29f887ff81fb10ba41fc6124e8cdb47ff82eec0bbc05f21fd736578ccb46f28a6f0d4f0d91c6479f1922bac79a486f106ffc536855d8a6e8831a1bc40de11bc6106e161215dc10084dec339985eb819d117cc8c7706551da49e758100517d686f0072581cd88aa40b3f42d021618161cf39e124c8acb055f024f979b819d2697a27aa0e1c07360f1231549a5ed0ccc64d415e17aa4392c53ff15de15dcd28a15dce8828b5286880577015e020108d16068b83a191d0e87444745a1bb81bbe06f1037a01bf81c340724070b81bc00e6c0e0a2369a2dd88d1d1a1612b6a9168d5a864e064f019c00ce20672077f81e980fd005fa0667a37290dcc8dce468d81a400d220d1a0353036e81a740dbf06cd11ae48a6245330fdd0a2e0d918ceec8c9a87ee48e703c798aa4049260ef013d1214105da0800892663502232c08cc08ce049b812700ed00774077d0201da3c41302305d1a751e7c07e14f8d469747a383f2c116e453122998fdaa346228a8145c468e23478fd440f6c8f3753b71be879eb040163440beb8200a2fad8d084685457d815f88a6315e67a1c9f1a8cf88f2f03e80dfb81e1c84c0054511916308d19956cf436251e93847387a1c45b123398f3d43c541005092484915a3f119ad3c48c5520210320199b88f7f952f4608847581970139c0a6e0f913625232da15b821e686e846eba346c1a4c0d370354bcd8a31326c8d0d4c86a9468d834980dbc0dd729810d8746c5a346c0d220daf037034d786e521b991a360690068d45b382383379869d0353de6c4361d7a411872124c8ade42af024f90ce885e12983339d080104004493318b01234848c423c023b81034846c049f21a991a360dca03352335919768b061a968d2606e7819a98bea335a59624cde6c4a461e468d834dc0dbc3cd8464d2767c354c1a980dd117061b0e8d8a46c5a346c0d200691068d01a901a76048c6307891a849322a68e3ac1001117e88be420c96f185451171048b4f37c0e420e6708b1a17d1124e8cdb5e6d246291a1c77a63646f362080286f003870392c0e6c35290415315487f38279e1976998e080089264345061a08b883f5e048d21231106e04190236117311a3606a606b3836bc127c84f6025a022e90d388d3a469da1a791a3c06900348834981adc06c106e301b981b1606e1066b219a94f10a443055729a2c95ec24991a6e45bf445d216e4096808ab59ae893e86a32352d4f04477279b094bf37dd04004493234dc1a8c08bf445f22469091884a8020c821380968441e0d4c0d3a79b1040145f5a2bec0afc0b3e1f770a2f1ed705a062ae8b3f845b914c48afc8768079783cf81e8e07a622cfaf8c60c64276c08008a3603450418d0de2070e0df4215240a8c0a8f0783a3cad0f28a7755f6ba2b68159c3f5e62ada212c1094454c22c283359442219aa1b948dcf468d834981afc0d4b22a6ae9c8200a2fad8a6e8afb02bf03eed146c6e8e08028927466dab17d58788bdb05ed019e90bcc04a6438121bb81bde0df302322231d5478f4960b408b3f62b0a1088185cf39e0802c55904f32217c415410058a9c2fae0800882f38710beb62a901681167e89e6458783128304ccc305f5c2fa90be88bc737170b2767ef0520122d0daf436c2346c1a3c23d206bfae9c85153d4f82a481518151e078a43e4a3dfd7ebc8ada7daf0d1f488ac17c8f3722abc135608977ecf0a367c6541b520db29131bf7428d879be418e1ffe05982275a326c0ce20672076383b281dfe078103d303edc0fd007fa07ff03fe9131e0a362285229f88a368a8a8a0f451805450af3478f440211d0c87444745a1bb80de206f4054502a180dfc06f0070503c7979d03e2a5ea83e3260780175878f410011b948dcb468d834781abe0d7e06af01af8676c0f8a4547826ac155e44f00804079510ac007ce4e19229ad0852272a1d0c8744437701bc41c34fd921ffe443d43190319818ce063406350339819ce076003b103be80efc0f4703ec83f2c1fde07fe05f702fcc0cdc0ff744c7912ed0a280a2a056d02b6c15ac05ba2265b1302264ceb6478dca83a0c0410010c9486de46dfa346c0d200d1a035201b31a6ec47ad1a348d1b036f016e832551254383c07b96258311301e3691eb468d2346c0dbc05ba192f44a8453f112a815143c6e13eebf6d09a9346a22494449a2519046c1e3685491d10444982003124c1e3685ba064ba1b791b7e8d1b0348034680d4c06a40366047f9a6ec14180d151246152c0a3671491b0d436f236f91b7e8d1b068f01a401a3406a606af81ae41adc06d00352111fd23d60f1b451b444c8493311401ebc851a2236311b41e3691fe223801231123496d14255012a00b7416a20acc0a8702a04468854b38a4a233215248892c4642011050a4d8a89cb878da2a2941143a190e888e8a4745a1bb80de20de6037a01bf81c340e26039b01c481c1409ef1c6503e1d150c37ee0c340f1b851b1110088900f1b42a48e2905ea805ba59e1092648ff01231123496d14255012a00b74cc9e0acc05681fb69c1387ff906e80ff80ffb075f03afc1dee077c03d083eb81f5e0fc707f503fac86580a3607ff819900d1443482213a131a1c343ffc8802855221c323ffc090c441d07c3216e87a4ecdc61ffe051e055781eb97efc8b5a02002276c0b743622063d0af191934c33142b301b791b7c841802c08346c1a3c0d67035c836bc74560d5e06b70135150cd0e1515cc438742430276c7efc8b5a07ff816e86c443d2715e32cdc40a820f8643e630d910de20df6038881c500e2c43df21f1a27bd13dc89ce022d026ac8496cece1ffe43ac03dc2116a0d4c100517d68e1a470da38790ddc0ddf06f30376c0dec0e6b06f501c680e0043c8426c026bc67c80609441522cb811fc08af0861040061d910ef9108e08fe04578e1490860841802c48b368200210051054882b02388e149123e8426047d82cd936e80580108d04014274820a908e20529429c891f87ff90e4d09b804e9027510e5c13d4a80043050cdf4660a0a0603d7231e838060c9a6198a2ff921e406de42cd33828200a2fad09b009af7a270beb47ff813d109e48c261400226ac185e07ae463d0700c553d0cc61ffe43841e35438145450734c23d6fdfa1ffe0f1a5fbf2249d19b68fff02dd0f49c66e20f8655e3215040f98c35c42b0015840ac4436443788381c0e22071403a20129913de067a467b07e6c376a1eba1bdc073605f5a40d5367c84d8047f022be08ec2fad0c900af3471fa1c850e4486ee0378837981bb60e37073581ce0206a9b3e59efa136067c808fe08d0063187ff829f839a6434302a48f1a87ff847ac85068a8f02a3047f91f0c87cc43532353d7e882456068d81a400dbc06d97f170c77031d336e9d11ae36064d41bc00e1c073683bd0fff028a028a814560ada056d815a415ac07b843d730a0e18f4249d13140986094d092745f5b0c090ae4057404c502618094c870247032381d6bac06ee06ef81bc41c340e26071581bc00e6c3c4d60ef2184050008620030f046d513fe144284f8889a2173a2b9815d441cd03240116808c0b49606f9a1be91becaa3543770377c0de20e2a07358389c0e1c073820c4af13566fa063144ff91b5a14b90af808b4040145f5a3ffc08c08df3437d237d91beeaa3543770377c0de20de60388038a81cd60dea071381c380e4441894579a2abc09fc11bc47c3246d4139c09cf0304a1f3110548612122b0211982f8419f02390f1a8493a336d1ffe0adf056301580158e07cc610921bc40e1c07361e3103e1948ac417c20cf83c698536046046f9a1be90ddc0ddf038103a180e0c0e8e0253219e966668c7e05e70341d0b7c12c6080288ae050f0773c4154249d19b68ddb437821bb80de20df30713038fc1c0e0744023021160094c855a0579a2b1c0a1c067a463f050487ff81524151e0546078d23e1983701f327efa85ba022d109dd15dcf346124c892745f5a3ffc84928ae60575107211bb68dde437821bc91bce86ee06ef81bc41bcc06f406f9838680e320e2b070381c601cdc0460444b812990964424b44e7013a00f988a3b0304b06341f0ca456033a232a8677c8cd642f0870f06e54287d13fc13ca848e4237794d092746eda37790de086ee06ef81bc41be60e3f07158381c08c08897025322b188410839e08028fff2107a2b180ac00ac703e6308490de20dee0387076841f0ca456210c21c091c0c86ee06ef837cc1c560e3e023021128105489cf1a4fa13c966a8864604ff330b866db07b808c08df3437703a197e8c37d81c0e07446acd42054378837d80e2c07211073a118115e68c8e028005128200a37ac1bdc070e039b1077983e08702470321c110ddc0ddf06f3037cc1c7e0e2b03890118115e6844a1c2191bca0f71079423041005124e844a044b820a9094c89cf047d0cd51a4fc37cd1bee86ee06f301c401c54072283b904f45c4b89ea8200a249d17d68af342ad0129908b011bc5c4b8273c09d0082a4304a11280c2505de124e86f04e4aa1bc4127e772e19b69e1b46f9a1be91bec86ee06ef81bc41c540e27073b01c38789a8cff70530b4620cf3f50a0cfa915a0be4a2d466dc249d1d0c8e8b437701bd01ccc0e0a02fa2f60c5f54249d1bec0e074f790560379d04dc0200a1bc00e1c349f4279230bc09ac1d20139511eb7ebd075c02dd3bef85f5a376d1bbc8de743770377c0de80e1a038c81c701cdc418d0304a13a870ca13d282f22fae15143c1e0802842c118f0beb60c10182509d00a1f5e84215c1cae418f8135c281e7ee010081fbe305b5ff4434691a360dca3a8b04d80f2209ea823908468200a124564d8042e13b50c7604fda1838b2641568281416e9adc41005124e8beb466dafda9509027c606f9a1be91bee86ee06ef837981bb606f6038101c400e3c0e47072b839ac1d1e0dea03830389c1c760e56074701c888202413d05f3b049817b40bdb0304a19e9094c8ab70226104a91236091e046f0a01c15e6882a4ee70aca8493a2fad19b68bde05e502f2c8208067a4253227bc0ac8127848e9873e9091c091b0304a225882502bce17963fa4096311b70da1055c8493a336d17ce8bda05ed819e9094c844c1fd23fb68db3860983453c9483450cfd4361a86de46df236fd1a360d1e0348034681b8e0dc6035201b9823d6066a4d580cd68493303d512760ec71adc216e83acc249d19b68bde7eef04014493a1164115e3f680253220a917963fa40258a108424322f9e81c485fe033883bfc0fdc868a19b2249381b948dcf498fa346c1a4c0d1a03530352c23fc048c5b4b3f6285d5900001f740fd603bb03e9c1fae0fdb07ef03cdc1ddc0fbb0345028d87fd004014493a2fad5090284313e3101ed17bc40802048020a91056409c4377037cc0e3204644463a72983ac20886041f0107808b2045a07ad212997f1887b6463d0381939043d4f06ef83dfd1c2e0a8f0279227a9236a09da5400218440c140a574296214e80aa4055913e9a19042e4a8c96426a2cc506df41c081c8e0e4f072b816880ba209276049a1164d3842fad69c0bf6316d50401466da22bc118e8df343770393c1cae34e042d102da910bc0bc702f2019e90d0c49e2124e8ddb4d8e21bb812be485e19b68be745ed02f6c0cf48cf6202d101bc0f6cbd4f07bfa2a3e01841005124e8beb422d0231d1be686fa43770377c1bb6070207278395c1cd60e8e0415212990b442a440304a18294a541005124e881b04159012d08b408c746f9a1be90ddc0ddf038106dd00e0c2938094d04005fc621ed939a63d4f040d23dfd0848084b0547826bc19b6a848142189f1817ce89ea48da82f6817b62800433d2182819ec05590dfe22ae93f4c336d0c9005d103f52a120508627c605f3a2f3c17b40bdb033d233d80cb4055920090231d1be686fa43770377c0e200e6b0713839d81d1c09ef1c650341d66fa19020802889e0457820a937f88ddb4d8e2725437c48aba0377025381eb4b37d039d01d18dd941005546e249e7fd68ef207df833780d143f7e48f5a34690d248d1b069301b780dc40dca06db033590ba20fdf54f481959182e68a67ea2868a02dd3ce382e882f180802892745f5a336d7f102848142189f187ed48be746f9a1be917b60bda03770377c0cf486f6037e01c081cd607060385039581d1c04a6455b81130368cabe15fdb0239c08e80c7e0304a20a9136e0b2e08daa2758115e0546524f0ade42ab067482b03fb484e70158029e413a8304c474018f616b2124e8cdb542409f18118eaa1446f9a1bb80e040e4f072b816885278067a455b834189a34249d179604ae368d0a3602a534c682bc040216f8c231a10be2cfe1cd6182608b408c746f9a37dd0ddc0de607278395c1d0c073402d1395985b78aa099cdc1528e2b461a03db433590cd4a4430ce90ddb437821bb80de20df3070581ca81ccc0e0703a23f4e85a3016e9e454249d17d49e117a13082a48230df385e582f28094c867a45630474c238449e21d0ca9db0377298e8200227e9083427de08c888c74457a7ed9989a1bc40e1c073678c50622165f05d11fcf369609190cd6550d866a9fa20335919540674491321ba91bae8d1b0348034981a8c0d1f0354b69f85a3016e877e2ee7a17ce892745ed81299089808c64da322d9816f66ece146cfcf21b948dcf4f21a346c1a4c097b068d0352d4cd4249d1ffe3f1444c7815c80aec098a04c3013180ff80ffb075f03afc1dee077c03d083ebc1f8c0fc707f5812991e3485ba07032381d0e08bd4f1f6b81fb11bbe06f106f301ee10f988e2b038901168673209ce04f70a1f87ff8f5107e128758077581f480fc40fc743f301fa40b74a67a124e8fff1f6201ff01ff60ebe075f83bdc0ef807a107d783fac0b7407ec5f7822eb80a9239881e6f2231d0de2045907038cc71669c129a1ffe0f1a5ea781ee108b408c746f9a37d90ddc06f10717038dc1cf6070e051d0fb5c0f98854613c7a158079bcb366064707db10ba4198a48ac1d4546e52372d0dcc8d1b068f01a400d4c0dda06c5047f80ce8892646550155018ee0cfe42f0b17585f5a336d7d548606031b031bc19e40cf303b083b181df60efe02dd03f6d17543eab03c72f53c0f74845a1e942231d15cc0df34852bd869f2289278493a336d0c903e1e5f170f97c7cb08a9e054f815441dcc079803ee0128819d4067602eb016e80a920fa75e6f2e0940de207b4438a01ca01cb40e77039e016887cea8bd607d52cec51b9486e65f32a346c0d200b4a02d2036bc1b7e123c464b232a821e4860a09a8a693018fe099e05030f5685f5a1920729e85e01f328cec41f548b2602da2323d188c061e059fa13d11c9c86f41c3f0dcb468f0376824788caa02aa14c18493a336d177605de077b03cfc0a92e53e0bac04014493af92508d0046903c10f46d0a920dff4865272950de20bdf05e3bcdb8493a2fad7c708c0f02a48e62008c888c7422c822bc36e886ee037f0f46d09249db544ad9b1c8831a1bc40de00dff1f188f4d053fef8be0802bd3517d739a319b704014493a336d10fe044004a50252c1d96046142eb037cd1bee86ee06f303a180e68a2da080289275f02a10f010fe04400221025281296074a076583a5d08c285ba06f9a37dd7a9e075a4377037980ea28baa072b83a180e68f7b6124ebdec44650251c0948074903c103b390b740eee5ea782ea81db4845a0463a37cd1bee86ee06f30393c1cae0e86039a016882010e56619b6bddf474d01d501d74076414e2a16e815dc075945d509f187ae8a732124e8cdb5ee80f6c9177605de077981e310b743d4f07eba3dbd1754045a158f85f28493a2fad19b68a9f02a881dc40f3007dc0787a16e87a9e0fa743da22ea808b43d284463a19181be68df6437701bc41c540e6b07258f379143e86094278816182d04100117d68cdb5ec12303c0ca20652065301e001e3e85ba1ea783f791eee8baa022d0231d1be686ee0381038dc0e603d1503fa2cec51b948dcf468d834981a3406a606a5847f85334bd86457302bb83ed80f9e432f023cc122caa61446db3168493ab17d587885e421ab29c545770f5ec683805ba03c52f5cd3bac336d0b3028bb53baaf5cd0ed00baa734928b3587904005ea78a70c52723d63066b24899148c0d1b069503518261e91fb0417821dd23fca39608008dca46e5a1b991b9e8d1b068f01a401a4c0d1a0353035781b7e0d4b08ff0325953348c1a0417831e84d3ca3c119540554066b237291b9686e6468d834780d2006a652350cdb47ff815e81d5e0eea03cd01f440fc00fc647e503f3c0b7429ea13e30a12145b42668d8fc2bb820109b784248aa8e47434249d19b68e07073384349177605de0be3045a3a030dca5b1006e685b381139107e2cfa731076d610b620aa1a360d1a239d0af202bb0f4502f8c26380a921246690a1006124e85f4425c9cb085eb336f9e6f8e679a50882a83812f3c4703c353d7a14443e19b68798079f83d398b6447514f2443502fa414450ae2289e1a6e9bee468d818f091341bc41c9606300b3d0daf436ca36d91a3606900693035181a9e06926d3f0aee02bc040211d0c8744437701bc40e48f3763742399e178c0b0a16ff06f103a204021a04c1521a484d028304c1681167e858666cb0a8a062b33d182eb078882cc29ea83788392c6a5278920bc233fa37a8336e696a462a1bfedfba08008926445f222fd0888088b38dd0e076d770fff04ed8152479663ccb07f53ca684932f26d797885da05db02edc0bb80bba075d83bc80ef40f3b079f03efc125cef5a0800bcb51df7a13241d36076903cf21e4875781f81e56c24991ffe049e03cb03e7c773c3eba794cbc9b5e50210e01194076907753a1787ff83bdc0f400fc6078d2d9e9c2dcf26d79283c995d2ba28ad9e8c1e201e0cefbe0800886e1e4a0e95d15ecf24a080084c943c904005d2ba2bdc0bf00b3653baa365d6628269e0800bc72457b02bdc0af80f9f07df82ce91b2c8d9746cd2346c1a3c0691037401b401b9c10f31e39a2b5819ac8674463bae1d8a5f9a35820023ffc789284c8026483a6c0ed20796079701e641e76079e03d023d181e960a3678b50beb44d5846d413d484f24304a27380c22d266131e3c54453f02bb80d140549789d068a17aa0f13d15141da31e0d1ded10f20f068200a2fad7192392810550fff1df783afc1dee077c03d083eb81f5e0fc707f503fac786e8581059d236591a3606e80879b8be9e000100108028fff1e0b228a814560ada056d82b580f7087ae5e0c8dc506c34364c078d22ce90b38854902c10206908b40847058d01fc5174c398817cc8d38423043ffc098c37141e3536251e09a346de06c1ba021e63622059d216710b04ee8608008d96036f02ce90b388582040d22c6c17fc86d9434801ba821e653021ffe0514028d014600f5c87b8463d0700c21e42bed064ba2ce90b3886de42c13bd78493224edadc42499773c85da05db02edc0bb80bba075d83bc80ef40f3e03eb01f841fdc0ff3049701a28131eef5a1bb686f0437701bc41ccc0e0769a90d1b77430a361d9303c5d774e3bb517aa02a2877463bbf020022ce91b2e8d9a5d8da34780d220a2b056d01a600da00d4a05a7242ac48d41608776e8d96468d836bc77420bfe4cc43ba882ce2ec75dd4447ad1a348692468d834981b940db605ff29f1820360a8a0335232e857cc3f7e0c740581099a2d7a42d3428b80980ed5208008d1a06d7b68584932276c74ae8a9702a602a681536054e075501dc00ee40f2f03e803eac0fb00fb6024b0126419be3b2e45170eded0a3207aa463d01118670089fa42b701ad91adc8d1b068f034680d38c97276c485f6031d0160476e69105434506cfc68d4100176208b3a42b7036590d988d1b0348034681b740d3a06df822fd117c8c9742220be6040d4ecc1087004c01daa215b1d9c41c091c0e8e0a437701bc40de80e7f039b03a2db11c1001768a8d964366236691a3606900348834681a740d4a08d4222fd091884442de30b3a42ce2d8a86c148582096503469763a110a468d818680dbc2a88192f0a8a056f2361d1b148d1b0348034680d98d82a1e1c898e764d098f051b0eb84761e068a1d880ec941e1c85493b470a8a1d8d82ce90b3885821d8e81f515ea8af9a0b1833556c390d964366236691a3606900348836bc1b7e0dce05ff24904326416049a0c1a28760091eb4545034690d248d1b069301b781b940db6064d219310cd4863a3a6d0f0e42a48ebd5150c054107bd21f190bac2bcd481fa6f608044eb8d1a360d7e06d78cf010d2206e0064d219310c740641095982ff91ece8619061b09e3c14d41f1a1ab40d874f350a2a051582b6815b60ad607b3aeb581e1c854902eb0de655e6cead523d6886e068d2347d0d248d1b0348034981a5e0d9606cf81b781b9406ce06db011200cd4bac11b06ae2782d0c1604757c2ffa0a94d8060cc8066a465d032ec0fa887c642e8815185ea8ac5a755e8aee02a301f1938e42be60fa93a92059d236591b2e8d9a468d834780d220d9b034c034fc0da006d606e3035281b9c091a42002335975263a96431d032ac0b54841908dd12bd1d3481120881c3ffc2f1416040b043a851b05216711a348692468d834981b940db60335230dc5ff410011b2c8d9746cd2346c1a3c0691068d036bc1a7e0d4a06e70206917fc848c448d219a911e40cbb0237219700fa887c6428f017440ac009ce083220e3820023ffc6c548d9646cd2346c0d220d1a0369036b81b5e0d4a040d22ff9091888f20427017a59ea41001124cba2f44650232c08cc08ce03a501da00ee20774077983bec0f0008071d1921218683e098f051b0d11914540a2b056d02b380ad20ad603b623b59122c8d47468f035780d7c3469525dae275269c1d99131c05496c81367a1c0bae254146ce85e0800858102c10704d21e4385242710109028641001166cb9e959e91008474321d111d1686ee037881bd00dfc0e0a6fdd04014493a263c73d488260413811a008d20946077f01e08081c04a01d02247ad6c4a8a2b056d82b59c1dc3b390a92091f437f237f91bfe870043770377c0de20de60388039ac0df00e2706fb03878118e8464422d011391db489ef05150e32858c01dba0d14e79e082c042670a539a1453f02bb80a92054605478e77473bc395073b9385b0f13385b1d2f39b142e882499124e8cdb5c948af191e0e078e078f81e191e168f1648d2828a815b40ace19d8a3c291b94b3b2068d81a640d4c0d5706bf09f185090045a0463a37cd0ddc070207278395c0b44293c033d22f1c17ce8bcf05ed8d254e2cce4a4578c8f0703c703c7c14540a2b078521e1150900bea51c0217911bf49f185090330d58790beb466dae609181c0c0f067783b2c72520f1f42eb0e62008c888c7422d022bc08b20f774dba228a80ddc2bc6437f02a18092488e61f170df346fb21bb80de2070206ffb4868200a249d17d6b95842088104810fe0440022083b1808c08df3437d237d90ddc0ddf0378838a81cd60e2706ff81c3872520e9742eb0124911cc0ea645430af1914540a2b03a8a3a7d72b606094274014450c3c13d2135c337d140f373c19b70927466dae511177605de079f81f88729e39290f1905d602f9239991cce8734437701bc41bcc0ddb06ff837dcedbce48c7282b9290f13393f5c94878e9c960e4a41e0e2848141783c59725a2cf04515028ac1e14a9bc43c2233d8156c2a1442b0077783c342eada63c1a302010b8bc4f8d0a8a70b709cf04570d27d09e8861e144d0beb466da175871f68c0b0303031ac0c6c0c6f05ff830180cc8040143240e40c578c8a8602a081f111f3688e6024921bf90e0086ee06f30376c1c3c07390318827a9652213d214540a2b1c63a1ee91ebe84721b51a466424941005124e8beb5c6ea1a302010b8bc1bcca3a191d0e87444745a14180ddc0ddf037881bd00dfc0e17070501249092284701a3ea1299082006010603823ec13b4d2ae36f0aa4211bf0231d08b2a04e0dbc85a1468d8d9b8493a40211d0c8e8b437701bd01be606fe07050124508fc723a155e7c8a09ac044a141704014515028ac0f748f5f5b51a1bc40de0384369573622456b361a8200a249d17d684cc04cd0266c1e7e07a407a7018080c0834ab43788381c0e2c074408040b7ed145434b3079321299158c0458143f068c02ec8d21066b636af6cb52e9d0fe9389c166d3479134f0b1605ff218e86cc48b5e0c9504015a5b8beb8493a336d153c0a9f02a8015441d560ee603cc01f480fb407dc02510263c146c388143460152815e68bab66950beb43450e10914fc0a8a0543015041e1e8f7b47c72175811cc0492437f237f90e0086ee06ef837981c6e0e6b038d014a514ac861619efa13c050008c3e0a790beb4324026ac140c8c7f5c14a309c1c3690fc63a111eb5c1da28adb12c22b8139e08ff050fa12455d5238aa080088764e1a881a8200a1168118e8df3437d21bb81bbe0ddb07150389c143eb82704e7882a95e3228a8145607b45c1d83c3d0a92e0ba23d6886e068d2347d6c988d1b0348016046c7e0d2f06cf81b380b42d98a0bace0960c1284e8027a218782884192066fa31fe09ac044a0a05045a0463a37cd1bec86ee03788376c0df80e2a06ff8287d67a4049144e7330782002da4d0a280a2a051582b6815b60ad604c78de0915cc0aea0577034580d180d171bf7a3aac1dcc079803e901ed16efcb61a059d216710b020582022d0d930103488c742eb02c681be68df647d521bb80de20ddb6f3537146fdb05d6690d04014493a336d6fc084680234812901dfc07820767219e91d0caea9123f0927466dadf45177605de05df83dbd0f18b61a02eb016710b12045a05b52d9ec2f941005124eb78742eb0df1510fe0440076303b2c08c090084bcd8df385f5a336d6f5a379946058181818d60636063782ffc180c07ba47afa747d6d468a5a037881bc01bf60dff152c8d2ad0922b3d2660f040045f5a3038181e0f7743d8ad8681674859c42c0816086c98081a552902c6836381dcb43fa21bc41bfecf4a124e9008474321d111d1686ee037881bd01be606fe070d0382809249be802380d1f5094c9bbd1ed70e97078f81e241e0e078e5ea9377542a48ddec6efab7141e1f371403c6377a9b8a0ece82002dc501d2e07890783b76b9b898dc500800b762076703a5c0f180789078383c3c6c340b3a42ce216040b04364c040d22c6857cc3c5a0bac375e43da26f05b59c1005124eb7551ba7211a01db48492422d06c806ffc249d19b68bbb02ef03dbd17cc845a563f04014493a336d6e76887f0220011081d8c0ecb03a8a11811be68df74377037981cae0e86039a0a4f0fbd42fad19b6b72946058181818d60636063782ffc180c07ba47afab0f16d468bdb037887311139ed2ae6e4487e907b5a116836f088c75521237e820022fad6e2a8c0f15f30d8680fe88b3a42ce22c680b0205821b26081a9b5d2bcd9b0d365d85d581005124e8cdb5b75a2098104e094604a3812901dfc0782076d211686dfa86f10394039680e88116342d10a4f152fc2fad0e6c074008618d88d0cd88cda4743a3a29195e0ddf06f3018250e5807290623819180b442dae080289275b578db6108220412043f8110012940ec60765823191be68df6437701bc41cd60e8603a03623866dadb4d0cf02a5b579a87409b66a1f480fcc0f6b422d08e18463c249d17d68cdb5b5fa181819e607ba47afab0f15090238045f522f6c38f237ce6d78879819a536b39b5d34c68733b4d48200a2fad09981be85a598bcd038742f585cb4249d19b68a9e054f8af38493a336d177605de079f81f880ff00ff605f32399d0de2cd323c3011820e2834a842ad0225c282412316d38246a139cd1ea08008926446d0236c9234198017ae172a080089264479123782002d8946d0690f3437421ba91a36069006cb01b641674859c42c08160817fc8b1b103504005b1102ce90b38858102c1020691636bace2226395e08008a2e1b12844146cde36221b2b22ce90b3885820214081a82b7043cd0dd08dd7468d834981a6e0d960354822fd0b38888b022211318493218e82134912044ab8448859d2d8290b02d932080289275b15b5329b1291059b26a6c8d0d4c8d4f468d81a401b2c06de036cb3239a7b08be868d2347d0d248d1b0348034980dbc0dca0375036d80cd4b60f17fd05d668f105f61b1aa346c1b2c0dca066b2195018360b3a491991eb868d047ac6c5e8d9a434883739a26410011674859c45831bc282ecb342820022ce90b38858102c136039623a31dc919c2eada7bc36590d988d1b034801ba01b7e5302080091eb66f50d964366236691a360690034881ba01b7e0dce03352d1310c3214bf0c950b3a459b230ddae4c100123d60b3a42ce216040b0412ca10350b17058b10a49af42bf946bac04580563011816bec86f1038701cd86b96d7720e100716039081d106b8a8af346eda379d0a0206ee037a038681cdca9526b9447ae124eafe51aeb012990ab408970230222b86bb886f11a5e22ead9adc10050de0070e039b020a909aca95217d687024703a1bb80de20e1a039b0430c54a884f444d71d1388619d21882b8d1a88f5a16680d24b35f169f04014493ad599158e0af342ad0129908b00bdb025e211816936050023890400449323ffc081004090205010f010f4043e049d01d241d340754075703ae81d7c876103b2020186abe85140515028ac15b60ad603a823a79131e356b1ac3a15240a8c24ad474b23a9d53c485d0122b0a76c19b68b46022d0231d1be686ee07278395c0b44293c5fa3358557aa357f83acace650de20df60ee5acc902324a8386adc045a14de2231d19ec0ab606f9aa8510ddc0560038103a9d52820be745eb0777875b42e6c0ba02bcd1d2d054a17f28786d118e8458392b0927466da19e941ce8ab605630d2f02534276c131e068a1a9e0d519173634ec5aaa8bd501756bfba14fc0aee02a4892b51d2ca7755990833590dcc869006df89f181934a848060d34ff9a952d4fd15dc0549074b217404f8cd4326a5e0e965a47abcd8517814640ea08e9e5a73848991a36336e436f031d864d4cdfc09229d4b094d0a3617aa0d4ac0ba0b706146cd31a6a501d666a382fae17d6b4fa1a8ca2bb80af01008474321d110ddc06f1039207891685a8c5f061705a0845b828d853fe106343788d3f86a1834e94f122d0b5090c0a8a026c34eb853f01524495a8e96599089dd519ac86e64348036fc50900c9a431d0a0f95bdcd3ed0a9234ea1d2d34ea69d3068c02a5028d9a71c430da67c34dd1a74869e4df72346c0d200d2606d781b300dc2b12217541d66538a1d4a173ed3a269c83a5a57cc3ada155633f8431e1de599bfb3948e360cff0834411284154393c1cae05a20b6d059c459d224690918841c0215081a864d2193118ec43ca124e85f445ed02f6c696a129a0cd88cda45f5a336d195e0cae0304a32fc33d441919a64bcd59a6424991b5e86d9468d81a401b0e0d4f08ff14e799f204f48200a225c66268460426b1e1884e7813a19f0477b066dc28f851bc28a814560f2643c8a6fa10ab40897198a870e832401c380e706eea124e8e07038b01299158c04580a25336c20110de74dbb060985f5a1c380e6c28f109e52fe5022504608717838d8147614aa5fca11820800847a0537225b9109e22aa68fc124a20108e8643a223a2d0ddc06f1037a01bf81c14347d0925042c54b907024703a1bb80de20e1a073fb47b991b89278493aa9657f0c1cd999cc158053bcd134523cd12d0a280a2a05158145815b40adb0567015a415ac076c476b2d1a5579aa9db2011076654ee235191a8e8d4b468d834781a4c0d7e06af01af81b9e344e04d38291c1db689ab1a2803b790ac009ce13bba13c92010979b1c350a6b52812e9c82fb344c83070a4a917a8cd69a2101d99683e344342bc0be190bec0a8a56f53436686f34394344015e02010af8643a2217d80de22f5356f534360345028d97c34182868363409437881a28685e0a365c212f53054507668200a2fad0de0070e072581cd80c129cd7462d82cfd0b2c0c4a0415210884f3c15b1a004122915ae245e0b741dda0b7407764200a2fad681e86f103780392c0e6c0609462d8d030e6bc28d8831c129911f420aa161c0b3f42cb082a8493a336d1c0e0e6703a20458d0be88bc702f233f982b7043cd0dd092c453b906f1039b01d019f7c4598253418f04fd41825161ebc2e19cc0ce703b003be8361a9be423fd0beb59f38bf2519b48b3f42d02311c1856182638142fae098011ce0919040145f5a13a809d2304c0c130beb44d78136066a61826124c86de46df2346c1a3c06a606ab1b81832102c582d9442c4200c100115ec0af707cf83efc0fc80fba459b236590d988d9a468d81a400d2206e806df83738ef44356c1b169e6a0ce88c77065516538517043c43a6a864c57c6064499cd04008213020b840d4401c279416299d74335953d28caa2649040046e5237391a36069106d7834b81b340b3642ce216080b02087645ff2212c19740642260d084a04258a6e97a7866a94f6052485f5a1c380e6c1e2459b328f188c521bc40de00dff072581249092284014493a11c854b2082a4253221780e048b3e437702df94c7c346c0db830ee088cccaa124e893f66670beb4308030a84f54744840d412491bfc8dff46ef81bc40e0c0e670ef184b18543331f86ff8492859305ca833a24c94f8543a195f8c86ee047f81bf8248c1618304c13a083a42ca8304c1938193c19a208028e3f483987218693018e8e02435391a3c1a6a1bb68de7437701bd01c340e7f668b1c050d250b2e3b990401437903878105489d609e906ee037f1ddd838701cd99a1c38fd0e4286ee0378839ad9a2439b999cc1c380e80cce60dfc87004380a1bb81bcc06f40735838780e840beb48618ba840cd884f4431206098238012490dfc8dff437701bc41beccc7209e485380a530c7a064d25c8c4fd431e81934b3220b5108971d3d2c48193513301b7d0caa0655ab7b866b219a91956cc1608c888c744579b7487ff828a83b7c1ee2084c206a0de2cc4e1a3c357a1bec07140390811810a04850e15e728b317d50c5f2fb90401447f010b80a222b2a0802842e12170beb466da3ffc0cb8054917e80ca05181406060635831bc19e4076107f701ff15fc032f3182b8f9b82eb0cb4065a88adf197202ff956f48daf45430346c0f8886de0557832692e043d7e124e8cba07f321200092286fe46ffa1bb80de207020717038dc1cce0a7a451d21560be0cca3d19740fe642402b3b820021005124c8ae605750ca3d0c32061c065d019311fcc8674436f236f91b7e8480068d834780d200491435301ae41abc0d6e06ed01b980dfc8dfe43770377c1bb60e2e071b8389c0e34053e453d228e90a3c1df507afa2aac0c78329642b30332c0a8809ce027481ee91054850c44158206909a808a604fda44ac49f4100519ac8ca70473014b109d209af10550bfe55bd236bd150c0d1b03e221b78207e8c9a437881c500ce8863c0efa8f5f87ff8c79115cc0aea18f98c9a90bb40f3e07f52406d1d0c87444745a1bb80de206f4182b81bf81c140f9642eb0124964641246124e8cdb592da1778177c3194182b83e5d5fb68cba03f8212000922aeaa172f1105117f040145f5a3ffc649c899a026701e8520108e87582b8377c1e56871c0a793200191321a301a2c1008474323a1d0e888e8b43770377c0de206f4037f01c700e7c06f00717838280924849157eb8c8c991ac752411be129a60ae3231465d07ca9901092785ff2ade91b5e8a86068d81b7819348674431e0c7f1207ec7ea1ffe305703e62bf6d08028beb466da3ffc185e0cba03f8a19d109000cf60248a1bf91bfc86ee06ef8376c1c5c0e370398039ac1d0c071a053d214f90c12867a451d21a101734885f065b02398ded4bf70836ca98827a4bf6d197405d607ffb1b983d4a76843de41005147407a85071a744409d21cd410550beb466da3ffc194c0ff307fdac15c1f3c85d617eda32e80fe884800248a6c7853d42fad19b68fff18e5a194819de0ff307fdac7385fb6b057065d03e790fe884800248a1bf90ddc073005eb0b9784d582abc295417600bb22fee1fbd0fff18c92c650638231bf474d01e850bb005d916780f3787ff817587f54c6a81ffe305703e62c6e119740ba60fe30cdb47ff82ff956f48daf45430346c1f0c86de064d219d119ec063c18cb07ae866da17600ba805d917f70c15c0f9287ea465d0c5f80ce88bfe47bfa33d81b5e8d1b036f032690c780f5a45578c280ed0c3ffc0bac3fae124e8cdb47ff8c5f50bb40bbb02ef03cfc1fd68be64733a1bc41bfe0491582b83e5d0900103f03f821f09150cbd3e08028beb58b122668099c0f3e18b98c15c795c24f90abc410619b6b164433a233d862d4053c42b1019e9538e3a1a1c6e8e3a437701bc40dfc3048092504914d8f0a7b85f5a3ffc0cc830c1075f03fa85fc0305703e62c4b0092286fe46ffa1c010ddc06f106f30376c0e040e37073583a180e420e1e18972c4f1185e06190304a19310ce886de46df2346c1a3c0d77035f01471802c249d17d68fff15bd2c410150c04a647c32158414f4853e4579a293809d4787a1ffe311d0fd9092747ff823ec090007f1465d0bd3d150c0f86481fa1bc41c0e072103a20c41025341001080289274248a1bf91bfc8dff43770377c0de20ddb0381038b81c6e0e6b0743037a80e4230ec02532c4115fd630fc440d22378e904336d1ffe2b7a454303e190ab00af342b12fd182002100517d68c2f030c830dc5fd6060955f682cd910348580042386dd0105484d9108d040047ff812c80ac20a7a429f22bcd147484dc02a902abc0f5c8674431e032690dbc8dbe46dfa346c1a3c0690035001a981aae06d206d7036bc0db80dda036602ff90c320c37065d0b7415fd60b3642ce223d815ae0566040d210915794249960ac0bfe46d7a1b611a360d1e06cb01b780dc80c9a43262c26c60ae0cbe584eac2ad176e05dc03ae03f59213242ea19b6afee033a2ade919ec063c054303d691efe8aaf081fa1bc40e420744369107c947cb2dfb866dac188092286fe46ff237fd0ddc0ddf037881c081c5c0e37074303a3c0e340721182b8c19c60f2067455bd233d80c780a86033d2c1f8147607bc582c87a98493ac1bc0ac404a642f72fd48493a3e5960de04a642b0829e915e68c7a051d22abc7adc336d60d0067a42b1029e915e68558147505e622c709274a5fa3e59602485615fc31b78582b852fd08028f96447d823f860861c3010550aaf04d5852982a0afb68617818640c9886de46df2346c1a3c0d77035f032ed825c1364415414705fda2fee60830cdb470381c840e8830170cf504015818892785f5a32e80ce88cf617fdac03d6072300d092304014493ac09c605c07ca447f023ec10548420046f04678f12410055fae88ff0703a20a90de204203c490927466da376d0de086ee0378838fc1ccc0e0703a2019e9602e07ca45eb811f8384e2f9a124e88fb02b101299095c2bce14f48af345278a3a85f5a12490dfc87004377037981bb60e6b070f0182508028c5f04f5213d1133c04d9026c076bc105484e90f790cdb43e4a1fa909000491437f237fd0ddc06f107430399c0cf48bd70be905985bf70cba174e8fdf820021864186e2bed059b210602ce437cd546a86ee073590c3823804a683492b0ed1a4c0619380908fb5f6f067445ff231dc367e36be08028927447fafb9866da19041a1e11100ce906e843752346c0d2006de036c874d832641d005e2c862c0cd904014493a3a190e888e8b437701bc40de806fe037803828092484914415211f811bc129a08008fff065d8197817fcab7a47efa36d90bb4075c079f03fa91fdc0ff302ea034980d241099040d2211c0802af990415211c8092486fe437703a182010af9a5f2c249e08a204500c890ddb437821bb80de206fe07038124909228470023f04a68200221ac0b388b3a45af820d845dc1001124c8fff046581198119c08cf049b012700ed00ef3077ba3bec0f0008070203024a8125e2e9903bb22ea85eaa8a7e17b522a381dbcab7a465daf5797abaade90c32061c032621b791b7e8d1b0348035f80d4806e6174d814d01dbc8a8b076daaded1954335a5d1413090cd52f4e53e3100882a082a181dbc903f1db70cba56f52f0f032621b791b7c8dbf468d834780d200699035c8366c0da40dae06d781ba00d300d8e036801a900dcc0bfe57998af340ecc8a8a0cd506f120d106f123150c37030e0bcbd1974bada0eccae9b0a5f819d119742f2505450168419ac85845c3b0fff02f4816c915140cd654ee2245d0b08067c0260016a9089088a74f11a13e0997c2fad0e6c07400304a19b10c22335e0ddc39ae0c822eca178521865759c16504154bba019348c77099202ff9185e061a033a21ba51a3c0daa05c703bbd17ac0b26177a017d11ccc86ee07278395c0b4416d217d68bd60593017d11ccc8e67437701bc41cd60e4b0304a2c2c59f4336d0dbc8dbf468d81a401afc06d406d781ba00d480bfe48790ba6c0c340c3603b6229bc0ce88b8e076f233d81dde856005eb017d11ccc86ee074308f550cc219ea5d820c9a436f2346c0da80daf05ff218680c32bade5d6814bf4374a1ba91a3c069006d501b6417fc861a05c703bbd17acbaa20c32b02217fc8daf436ca346c0d2006de037514c08537a159829b41cc10ddc1bfa489a092745eb06c5911fe047e0eee04a685f5aa9512186061619b50bd6587905400a6905660567a9dc9740ab0215b0e8a860b3d8ba3919ee067443742346c0dc4195a199e86190326259e836f429f856f6a029067b833591b968d1e035f0292925dc32690dbc8dbe46dfa1b811a360d1e034801a440d320d67035c8366c0da40dae06d781a601abc0d6e036801a580d4806e606c582ff9185e2e60453f019a919acab7b465d832a937cc2fad1ffe2e2d4575040211d0c8744437701bc41be607360304ab8ec0ecc8a8a048baa7710cd48cd655bda472c08740acf02b501864186e0cba030e032a80cf804d402f489df5570eae00444f022182304b8c00cd48cd655bda32ec19740caa076f23bbd1db685d4207f0a86076da136081acb8290ad00a8a02a081510150c0766476f213501db6ae1c043b068d50b180eef42ea1065833e05a682eb0b849207e8562037881c8415e68aaf076b211184fdc336d0bacb83e5c14adea11cc103f437881d1056be19ea0bec2b7b463b832691b7e86900373019a919742be61ddf04d4043b25ca44e008acf265f0927466dab705153c0a9f02a801d500f3007d203ec81f680fb80af34345038fd0e4286ee0378838dc1cd6070e16f18ade90becb75e17d68a8a02a082a185b900f0f47c723ded0c129b3e4275023f853bc2fad185e060956e40495456f68c77064d236fd0d2006e60335230dc346a9105578d0a8a02a082a181e1e8f8e47bda6414d9f41001124cad31443d021ec087c087e074d03ab80ec0076103b2020181016068a16b8a17d85b340c9a436f236f91b7e8d1b068f01a401adc06d003730b6710acc056802a082a18264609fa0753ab5603a94aded2242335a5b12ad9516278b15c551422ee08722d87456b815980ad005410543011791d4e8752469bab5ec34e4b4295b0c0c7756f7056602b402a280a8205440543021d91d4e87524695234ad1a360d1e0991835781adc0750426a0158013ec27771d3d2d5516ab02ff91b5e86d8468d834780d5c06b6036f01ac00d74064c568f215980ad0054102a202a181d4e89cb03a9213500a1209f603a82aa3474f4b02d61b4b52837dc0c9a46dfa1a400d2c2b7a456b82a280a88045e10ed2d3b56a002ff91b5e8d1b069b81b7808bc864c456bad1e969e8117915aeadea1a6e8d1b2df7063a05ff236bd1a360d2a036f019315a3c8a8a02a20876967823f2c0fcc07e903450b4505a2aacfb568e047ac0f12863a05ff236bd1a3606de03262b4750a821df1525f28210f910d1f434921a401a4c06ea06db09a585ff4b031688c17d85a122d0a0df703269266e86de561aa346c0d4cb2c6589eb17a59f6ac6307bf2b3f51a348d1f561da346c0d20061906e501ba9590c47ac370e1e26588e2c4208f581e25578c9b8705430f7e864d236f91a3c06d0169f0400561ca18c818cc0c67031a031a81e8e07fe05f702fcc0cdc0c97434501b791b7c8dbf4370a346c1a3c06900693034680d3206a606af81ae41aee0d7e03640371c0da00dc6035201ac80d9806e6034f0b2c1150c27ea466b2b30159820b3a42ce22c5cde7cb2102004b2e123d61c8108828b1bc1e3687b942eb2b1682ce2a120505e07f2458d04c1c579c3c6e5950100208008f87451b8b2201674859c56468b29536461d2e441b08bf82002b25d59342c9f42140215850b4100110349263441d0410c4e5c15043a060abb591d07b954de2156454288aba02b003e690a821d030894059282c501958199e8cd642a08cbe820027204220a2c7f5641216695f241001166c8418563d2848163781ee55378845a02ac8231d54288df342b001bb81f3487020e818a50442dc1fca0800ac68059b210601034842404258a168200210980b2492634e8189cb85430b18124aa4416150caf1a50902faa58ae2bed0326216711b7c8dbf461babf3830d018640b38867446cd233dc0d220dce199f06e843752346c0d200d96036f01b64551819321a348d1f468d81a400dbcb0f6220a886b068fa74b80d201c57193528480be90d1a56010d1f845b8af94581ab0d60b024cde0d140c9a4d1aa4cdd0dbc8dbe46dfa346c1a3c0690068d01a640d4006a606ab8359c0d720dae06d7835581adc0dc603730aa7908008b1b061b820690cd4a7ea041b0107010740ad702b3015a01514054104fd827ad59ccaff96024b0210c72060c091a0b3a85ff21b650d2006ea297f0c77031d1d23868d81a400dbc06ea57cf05f615fd21868564e167257da059c461b81a280c988dbe46dfa34780d200dc603730333d4fd4ac821b2c86cc468d81a400dd00dbf0879864c9424282f95b32bc6821302d3d082c206a124e846446f9a1be91bee86ee06ef837980e040e860383039580e6805ac45f3a2fa917b60b7b0da304a682eb041a136f086f1023801bc01bfe237e5495068a15bd217d824aa1c8115bda80a43be28d1b03530359c0d7206c206cd81b481b5c2bb3430c880b033541001124c864c46df236fd0dc08d1e034801a440d300d5e06b701b400d9806e606c5819a919ac8c37065d0187019760cf70655019f0166c8418040d2135008482b8755c8240dd5432888f2af9092644f582858157e8494025b011200b6405a10b51092647ff82b790a182a1915be816a10b4285b244b385e984932253c224448e550d4adb95bb424991ffe04ac0bc506744ef8a346c1b5e22f505ff23359235842f60dd086ea468d81a400dbc0dca036c8486c64d42b5c0ad8056602b402a28150c054156bd0bc7394b04005595832690dbc8dbe46dfa346c1a3c0690034c81a800d4c0d5706b381ae41b5c0daf06ab035b81b6e0dc6036601b9856288402020b01060105c082f04fd82cd913d62b3905ff28bd460fc41a123321246124c8fff02fb02c580b180c370953823dc199e88aa032b219f012b405e855e704005593210605628967a1b2d0c7715472ac88247219320c34770e23e4333e19ee195a376c231e0800864c436f2346c1a3406d2040d210902d8ca6f150907de608008a8602a081510553a8d1b068d01a981aae0d6706cd81b481b4c06d406d7036bc0db806e8040d216f0108e042604250109010960b3642c00ab940c988dbe468f037680b02abca12dc24fa124c8fff05ff230ed19960cba033a231dc19fc85e105a3824f90b6243ee0c822ae0154229ee90b0243ca124c85d6154f230bc0bec0c86030c8190809ec067442d089e1819ec093e44a7031dc19348dbe46dfa34780d200d5e06b701b400dcc04d40667a71600bc20ca702d42221822c01150155da239853781eca124e8492437f21c010ddc0de6038103878094c9be815380100517d68492437f237f91bfe86ee06ef81bc41bb60e6b06f5038ec0e42082a4304a2bcd2372211a0b022ffa08008d2a036f01b881b940876464d21931084c0b364306031dc0cac0ccf430c8a9d833a415813bbc2ce937e616720d3c934c0c990d3706cb022fd16962cea151405410f0d0dca43732346c0d200daf0374036fc54ca193217d68cdb431b031bc288c1ba10dd48d1b034801b780db24656124e89770ea222b183dd42fad19b68650032905c1866da1a040ab032de0c840674485e8bfe8217082a86d301b513c1c2f1c33d41bc40e1c6fa210bc2dae17d6aa5619b704014378037fcea6419400ca2335e218627aa253649e2112e047054930df346fba1bb81bcc0702039a1fed8eda8491823221be91bbe05e43bcf096f094d0b2e03230b6b8493a256d40ac231d08c89ca6044b90218200a231d394c4b9a0ddc0df33b6b0ddb038110218200a2fad1be68df6437701bc41bb60e6b0387013d113d489ae026b0182513ac20aa0de0070e027a227a9139e77aa13d492bc08c905d002e70f16857b02bdc59b432e917aca4bc32641001124c89fb44fba21e827b4785c15e69bfc4391222b81bcca1121ccc9046532b0927466da19e9158e0bd70579a17d10ab40e6648ba01bb8118e87023b910e864745a1bb80de80df307330382882f42ea83c5423cc537410010aa80caa066b219a518ae0628032f014703b5e8a4a441b89a785d50fba94f2033590cd48cab23570baa0fd5062803130bfe874d01d651d3ca9db05d5040213aec9c003b343a190e888e8b437701bc40de80df3037803828edf42b790ce88caa0ed7a19a514bc14721d34075953e30a120175445860ddc0e1a37d1292614c6a33d80aa80caa066b21b990d200dbf5357040145f5a336d08b408c746f9a37dd0ddc0de607150393c1cae0e86074781c880e68100852c90c77064b232692ca6864102dd01780533c0cdb549b89f18509010083873040145f5a2bec0afc6ee20800931f42462790d11b66f1a1ccc87344377037980e040df73b7d0e6617d512181e9f297a07b583c984f8c28480804019d10dd086ea468d81a401b9406d9066b219a919560bfe5417832e87b74100517d68cdb422d0231d1be686fa46fba1bb81bbe0de60381038a81c9e0e57074303a3c1d1c0722039a0402052a0067a54b0a2bf949e4249d19b6867a45ed02b1c191c293c45f3a8f5515e68a2648e98a4dc4f7285a2453b012c09434249d52820be745ed8129950ae292f09132346c0dbc0dca064b233590c700ca752750927466da17981a0c1e17094d0bda064705b6855ba1cd942ba92f84739b468200a2fad1334099b079321168118e9cff0a230674437421ba91a36069006e501b643a6c19aa090810c20a0c12090e698100517d689db148ba2bec0afc0eae03ba06ee43c4c35dc0d7c0d8a51f30400547221020100c080b074b26c25520c1226468d834a80dbc0dca043ba33591956132550a90caa066b237290dcc8dce468d81a400d220daf0374036fc1a5c274c2203092648ff02b7915760abe028e024f911b4292a135c182650ae1325091e019a9244c8d1b036f01931192c8b6f063d28cd8425091682002249916b4288154590a15c264a123c066b219a9244c8d1b035701b78192c8c7a145daa3351196046604670201c134e998a08009b09433a21ba50dd48dd6468f01a400d22069a035d01b641ad60bfe44f58187024be842424c70cdb478389f1850900baa080402fa90be88bc72317040044932155019540cd646e52372d0dcc8d1b068f01a400d4c0d5706d7036bc0dd006be06ed036281b7e10fa53ca031dc192c8cfe4879217840b481a4c09a8a267809a42885040d224f9114c04b2055f09e2038ee896e426e025ec09e48f074fcd040044932232c119c292a080089265433a232c08cc08ce03b401dd90ecc96bf448b29f185086284802b50402050da8caa066b27700525493504c5c8a4a43070a094505e3bbe50c88f0754110f3793e30402050902853142c0a15c244c8d1b06e5019a9505e280c0fd528564655939b8992848e40b74193219b68cf602aa032a80cf48cd645ed0372d17ce8d1e02f0160d839a2a0b51bcc08af06fb88c7838729f990de2045906fb08c7866da33d80aa80caa033d2335917b40dcb45f3a34780bc00d5e06ed033f90c78269e17ac05d10be90e66439a21bb81bcc0df70463a119108b26dd24fbc066a48d127fe88f59b098493a175836f09063423801bc41bfe0491447d8a04d094c979d2011095e0ec304648493a11c0094c8702437706f151ccc7de61974748e080289ea427a220f8812c119136c88df3447f022bc0ddc06f636cf0beb432427f185f5a19201b5e06dc05ff243c8185e058c061da137009e484f44613018250c628e6b43770e6f8200a225808986dd6150c19aa264a050c4ef306ba8493a38690e1c86ee03788376c0e040df63ac50cba033a21ba10dd48d1b0348037280db20bfe43140183866b4249d19b6867a42b102f681a1ea3d543a421bb81bbe0df306ef03818eb14249d1d0c87444745a1bb80de206f406f981bc01c1408c74eb0902293c78f0a822d0336d4f4c88c745eb037cd1bee86ee06f30395c1d0c0e8f039a02db92010067a42fa22e3c158e343e19b6845a0463a37cd0ddc0e7b074303a3c198e1008033d22b1cee2424991ffe0a9a024b01264098271d6124c8fff02f52259c096c2b7a0ac0045a04e7028991c5486ee06f988c7849322598923c3ffc12dc8b8e0bd105bc171d0d4b4903a34980c320dcf0cd508a7027b016c813ee05a1022405a88557826acf2a410010ae00ae7126429cc90eac0ee703f20203c17ec275f48ff21a990d528d1b0693037281bae0cd6433a232a8151e1efa4eb605461f1f2386470107340be9273c13a5833591b9486e6468d81a401abe06e806c50276c13948a8f055d873143df416e843bc276c151e07be465509cf91576123d4533819d10dd08d1b06a30361d2ab427293bcc1ac21454051604e5294a00d608a8f066b234780f7c86e925392686066b237291b9686e646e7a346c1a3c06900693034680d4c0d5f06bb836980da80daf0374035581adc06be06db836281b7e0d4b1388a1d801df40bf30d86a47f8145405164a5126f4137e09c000a38270b1227270985150145926f410014e0224f6526f2770911b6175c4425881a931e264b82002249911960466122d056a137ba95b81dbc8a8b1db7051c08ff2149131a41001124ca68a1352a30d80c380c3a0270827184d860c965368215a823fc887a021f03a681d5c24ad43a8227d80a4c8e9e446b824380b780b8e075b2174447041e1b437d28df91bbe05e4044b9de7820029b1c1034a6a94417024590a620ade467d86749256a19d120828a5b3b8f0a2b056d015a44d668e9a0757092b51d3c875042922297c0b780b8e075b2174417ac98be08008926440d29aa5105c09164477024f9488885e10ce90926498fa123108d84a1e17fca6a045150145815b494a2080089db134a847f84a5084e00ab225d7108300c1f431c867482002202c495a89ca455d861a10ce8904142aa01220293431d827e41001124c88cb046724bc8200224994aa825cd532ea232c08cc08ce077d099881db68a8b076f226e8137c22f5468d81b781b94066a5334819d119ee24434ef8a32590db08d1e06dda1fb8374a1ba91a3c069006dd81b650ffc8bd86a3432a849a80a4742b5048a048b410014c5826564d86a97611b7e884b361704005319098d04c78264b48ff2353d38c086900425810d8de8410014c8c884b021486fd44efc99091a3606b10e4110438200234681abe081a4273210d8bc5c10010c38125504df819a910348dce421b1c3d8753a2a2c3a9432a8195625923a4724580be9056a02440a47826f026e8137c25d80200224994bfe856a04bf025ec45ea8d1b03588410d086c1107443d010f81d340eae03a82249d19b686b1035b03728208689f60e81810e81d3c8eb643aca2e9c47008df346fba1bb81bcc0702074301cd00be88bea42f61c218200224994bda88060495897b80cd48a67029908bd51a360d4606c38245915bc932b067d1d23917b0dca8200297900cd48dca46e72346c0d220d1a06b325cf82002299c0a6422f5468d835181b0e048c456f210d819f412331035040043b006c350dbc8dbf468d81a401a3406b2040d210d8821c9664495a24f6525d8971d151e3e1e4b8091fe43532346c1b94066a430e22c18200296b50c380a6712db2482409c0178b4ab2220b848b410014a048654033a248c10dd2884b068f01ac04e5419a91b948dcb43732346c1a3c06900374037181b140dbf12ce22aec0ce8a528467b830d864b42b7919f411d50cad0caa0655895a449a8256c12c4896450c3848f608008bfe436c234780d6004e444e5a212cb5ec1001159e056a12b7095dd1a360dca03352187017fc86d8436ca34780d2006b006a78272d101647fa0800892643530357c23fc887b021f0202c2646271e0800a56b124d24560ce908cb04670a4783b003be8361a8546036f236fd0dc08f9a468d81a400d2206a6035201b981b1611fe0335214c814ce0ade429109168200224991ffe0a2a028b02b68159c056912698948118cc0c6703b003d1c1f960bf302a302a3c1f348f875294019a93a060a6703f928e4911b408db0e212212c109e048c46a321a911a36069003530355c1b5c0dbf049f2192912dc8b6f0bd1040046e52373d1a360d2606af8352c49ac272a08008926527c232a80ca8067c1256893d94a04066a46e52372d1b9e8d1b068f034981a3406a606bb835f81b5e0d5606a5828dc17fc8a6b44e3023b81034a444127d0400430e0299c17fc8daf436c2346c1a3c0d46035824e89273093d00a8c0a8f0f790400433a21ba10dd28d1b068f035181b9406b003352187014ce09ca4425848c833a21ba548ac0d1e126f01ac00cd4861c09c9040046e52373d1a360d2606af8352c138e884b0214848c89138d7b82002249911960466046702459151e0d47476da34780d7c291e08008926525d2205c119c0efa125e892ed0a8c0ede522b10c08ee3a4bb8ee102a3c76dc1001124ca4404205021e810f6087e03b002018101604981227292b0151e1d4a1ffe244a1225891580ce89dc746550155019ac8dca46e5a1b991b9c8dcf468d834780d2006910693035f80d9006d206d7036bc1b7406be06c701b401b140dbf0697036681a9605265234228a8159c2482432f032ec0bd2247117fd0fff0537223cc121e05e9123882ff918ee24754324816e816de0b1f260d064a45a7a18680b3816120bec063909a8a594d0b0205a402c8819290b60191248c68639085ea4d450b48594e17fc8cbb122d02b790a5c048c463b832690b74915e159e090e14dd1bb647010b7610ef06e843752346c0d200dca036c83359441c19aa0a8c3a9e0be891130e05051609dd06b146b32346c0d2206e806e71d4591708400867b819503a6c325a13b60546054788d55478c242b03de21ef8146e8d77435e235e91a3606900348837280dd406da066b219a91976477e124ca3cc08ff09069147e0a3e055383359127c8dca46e7a346c1a4c0d7706a58147111dc245a4824051c46bba1af11a36069006e501ba8ea2c1001124ca3d2468d834681aae0d7e06d781ba00ce88cf60655033591b9686e646e72373d1a3c06900348834980d7c0d8a06df834b81b340d4b02932236811b6093e42af023b820828a6e4246228b80cb80cbb11f2a2bd815ee080f043ba16e859b4100110348bfe4212018e426a2896e4b29a2f3c0bc005a403252190447aa86ee07330be7866da3a181d1e784a1a8c0dca066b219a90a420530122d06a64354a346c1a4c0dca06eb9d4585fd0319818ce063407a383f2c17dc066e07cd23e1d476423b7456d047f937c8325a46f4865e052f014c047601fca0ad20a3f2513040047ff88e4911b408db0290833591b948dcb43732373d1a360d1e0348034981a34069806c701b400dac0d8a06a5820690bc40ade42462219c14560a2e02c213ca848b21a910d200d8a056f228a8145607b947af2174447041e1b46fba8df91bcc05e4233f1c8c42f613ff8834249e4f0dc37dd22e88de605e3919f8200224990cd48dca46e5a1b991a360d1e0348034680d4c0d7e06ab036fc361a8ace02b4829b911d608ee023c023cc127c9e43440d21fc9129c08da020b047ac12b48fda42f002e9c17d48e66437712789146228a814560a2e056d02b380ad2231745fd031980c680bee033703e691f0ea3440e9b866a849323ffc0cb8065e03f928c911a360d2f06a3035ec0d8c0d9f06d581b880a488a47446d04af40bc404481195824f9220e8d4e423c20b98e31223b81afe848c468f01a3823d670ee1a340d7e1084214d111b408eb0523a1af91a3c0d47048d247ac31003f6a0800a2bb03de21e501efc07be0e3fa1ea10f648cbb032f01f0145f00cd646e52373d1a360d26068d036bc1b8e12264e122352c17fc92e4031c84d4510348418020e091a916088bc91a360daf0913219505ff41001124c8d46035508b7817fc86d8436ca70751a3c069006bf81ba838c40674449f219f008d8095a420b091a8200224990ca806744374a1ba90ba20d1e0348035fc0dc80d1f0e31014d1127c92e4040d211b01234841604ad2178020d08bea437881cd10de00de606fb9e1b86a7a1aa50d200d26036c8375c8efc1001124c9dc7033a21ba10dd286ea46eba346c1a3c06900693035181af60dca0356035fc1a3e06d9035481491148e866a46558236811b62211049f212c838c407c807c783d990f528bfe440d232e808ec07ca4246217440848096e45e7872300be89bb63c3722804d86a3e691f0e86de46df2346c1a3c2108435f02a9c11b4291e0800a259468d834680d4c0d7e06d781ba023fc06744ee381ef10f280f7e03df084210aac225e05ff230bc1976066a429b2373d11e60478069301f0110348d4b02360246923d619591eff0654031c84d452ca685a426190d4606bd8361c0dbc06e206e5033590cd4865c111e219503b8e0cfa0ef8a33dc0f7887be09220325917fc86d8436ca34780d200dbb06a7847f815bc8abb43f70926433a21ba50dd48dd646eba34780d200691069301a680d740d7f06dd8347c0d7806d906b581aa423fc221110fc024f9443e07bc50fd22a9c11b4101f15bd0926510902b790a68a0ab025482aa808f007be048d227ac239c132f44190abb4419079a03ca23cad19560cbb17fd092650fc024f943f48cbb110082b7914cc0916446d087f832b482ac0f7c0bfe460b8325919348b6f0c891e3e455387bc8e3101f201f1e07bc465582ff9185e0cba03e5287a815bc9fd748f5865643e4c1488122c891a4475847ac31001f2608008926426401328132c099703a603b3c0f3207a202020203817e40bf7107a22538439c8546054783ca91e4e9dc742ef2168439905e61a0f217a0793a1790433221be50d7a15480ab40790433a21ba11a3606b6063d09f7849321e492458122650b8247f8127c8d1b1055835181b940cd64335214882714245a43340af3471fa1bb81c5c0e37051d019d1124c86e84374a375d1a360d1e0693037281afe06a90335224f90cb87f7642f2249a14540a2b02b481e490f20855a044b819d1124c86e84374a375d1a360d1e0693035ec1b940d7f03548291d0cd4893e446b8197038c404b14795238390ac009ce0378a0e3828f216d82b003ca90ce886e946eba34781a4c0d7f0354a1058916047f8ac242f585f3c19d10dd08d1b037103728951c33d83b8e0f2742ac085250ad20acb067d02aac19ac879046e52346c42100f2a44d5885550ac01d840f250af3471fa1c810e4286ee06ef81bc40e200e6b071381c383ca87c9e124c8beb466da8410422c0f2a508d8848d1a3606a608ff024f942520ade455d02af815e68792471fa27380ddc07100715039ac1d0c067a4f2a226ac09b009ee0304a322c28841b111b148d1e0348035b80dcc84860d6c0dca0e2c033590f208ca704d5811d02964336d0e3295d5437701588debc84211a3606b606e50716019ac9d0303c82329c0f3889ab02f20174408e85efe124c86a606bf0718849f4336d14540a2b03c921e41112e09ab0f2a22b1c0cf48e864377038681c4c0502450d04f2905c228a814560ace02b481e490f20a0c61074a771c3cdc3c9e244e0d7b41c10cdb439081d103bec2bce1c5e0e3a051d053c84932249d0ce8a03d4374a375d1a3c0d260f37035fc0d520f274523a2368121e093e429a012c81e5484a644e7015800e049e370377038fc579c1518151e0f2a4793a771c244c8d1b06bd8291d0ce8a03d4374a243c1a3c707e411ea0911056215a80ce88dd742a302a3c1a4c0f2a4793a1aa5055c828833a42499154e1226449f2346c11dc0d4606e505c2048b424990dd086e946eba346c1a3c0d2606bd835fc0d520546054783ca91e4e9c620523a236849f4771c151e3c9e407e07924d84a7cc840aa9dc70793a7dad41028acb067d033591b948d1b3b59118a437881bc00e1c0e2f071b081ad1b948dcb43732346c1a3c06900353035b81b1411fe0e2c02b790f208aba05579e98866b2329c19ee205f468d81a9823fc1ffc455781e4113eea0421adf0401435b071600f208aaf04d5814b109e4852a4475102689160489923fc0d1b03710372819ac9f6b502587d7c32b42b2c0ce886e94375234780d2006ba081c2117102041a4016ec05ba3c4705060f99202f833a21ba10dd28dd7468d834781a4c0d4606e5035fc0d520cd64335247f9012c809d19ec1174372d06e64348036fc865c33ec19f44c2a4016856a404109264a5e81231127c9c6227151226468d81b000dbc0dca066b219d10dd286ea468f01a401b761fd345bb016e816de1e23032207e50297a14da192d1ff40916824993ffa1226468d835181b0e0dca024622b790cd4896a05331e3e8fe9a16e816ec1e234dca81a4015e68d8a055d0ade856f846290de20e2f071d048b0244e7fb221aa17d2124c8d7b06e5019a90cb806744374a34781afe1fdb0793a28e8148e88da049f271883ed83caa155e055903c8245d0fb7c2499297a048c44b5093e84932249d231486f1037807de03f349fb30f3d01e413cdc0f274ee387dcc244c8d1b06bd8361c148e8ade446d02ae815e68674471fa375d0ddc0d26038101aa4094c84b2127d056a0fd6a771c15560f274f370790849327e6c0f209e6e0793a2a9c244c8d1b06e5033590a4406744374a375d1a3c0d26094d01aa449f431e8f91c7e390ad41f940793a79b83e4a1e423b8e1226468d835181b941708123509264f3d01e413cdc0f274ee3848991a360d4606bd8361c148e88da033a2375d1a4c06a908ff024f9248e12320cf48bc717d505520f3d01e41156c11743c3711fe424401a993b60291e0d6c09f64443046484e7053c83c926c253be811fe0faf215483ebe0f274557815640f2091743cef1dc73dd91f590793a7c980f209eb93d311dc709132346c0d6c0d8706e5033590ce886e94375234780d20069a035d0462934ee06f1072581cd83e7c0f364f11a7cdc0f208aa604fb22228ac2410e03dce0af3455d02b79265e85222535040145f5a789139ba09ae26e71e1c3e4307024703a1c110ddc06f106f3038681c4c07360389027bcf91479e918f40aab091c8c9a8f0e8beb8200a249d3df49dcb437881bc00e1c0e2f071d01cd83e188ac6025321c090ddc0df30463a1191115c0a1e0e4b082a8f84279f4f4c41ba12640193217d68f27451d0771c0ba2079c4eef03ca9139c04f2427a214f1184c0c3e0c1307924efa047f83d980f274ee3817440f389dde079527b803dce0af342a90561111b406744523a76c03744249d1c7e87224377037980e040df7204704014493a2ae80ac204a643812381d0ddc06f106f981bc0118e8464444f022180a1288af0f05820a9394c1e42124e9e7d0f4c22ae83d7207904f5da12c8094c87024377037cc118e8464444f022183c161426124c9e9d127d04014493a26ac3d5886ee06f983868118e9ca60279212e810b41c951055092745f5a1c081c5c0e6b02532158439da8a3b037881c381c6c11b504f5279f829542aa83cf28ade431e0489c6c3c1005124e8beb4579a57541c7e8721439121bb80de20de606ed81c081cd6070e06fb81299118e8464422b020a9107c041e08da827a90a5886110c130552055781e4118f40c9a4b9189f782322221813ec86b646b72346c1a3c06e806df14c08493a2fad19b68aaf04d587951158c0ac702b0012990e048e07470521bb80de206f4070d01c641c5e07360745846d41476067a4304a196429542fad15e695d5071fa1c850ddc06f10717039ac0e1c04f248da827a9139c0609451d81844295424991b94931f468d82368e19c19d10dd086e9468d834781b0e0d863c270beb4381238191c0e86ee06ef81bc41c340e2b038e038bc0e6c04f2451d026b809fc053c4304a1884288478805f5c1a580d6404ee10ef070e039b1a168d0a09ea84d59cf285d51db88200a231d394c08ae10550ac6022c02bcd39de231e157e2b7a1a1e19ea0e048e0a437701bd01ccc0e8b3c0b06b9435d2346c1a3c06b603749b7a8dc40cdb8ed0a2abc0de2405e19b686fe46ffa1bb80de20e0f074301c8409788af342f702ad833d426ac50341a9924588d1b036f0372819348cf719ad0a363b4707440da01163826b082a82580af388f98c9a838304b1868f121486b72429864d4249d19b684b0055b86e2c5f3448f0e81c11c02494100519b685d40e46020a911bc04924e52a1bf9219485e6037702f5cdebc135827942cb813ae08b60861092746fb0381cddf41160253432a83b5e9dc019ad0bda1a1f1234166d0cd64525a372d1a3c1afa080289274463a1191115c045836e105ba1e6d0491424921005118e84644216010784154346c6bdc2a18195405540a4906b90374040e10ce8889e067b0761022e8231e0bc033fa3ab81d6d3b3b0aaf04d5903586930375ca5fc249d3b1804a643812381d0ddc06f106f981bf80de0040142322231d115e082a420f017582494249d0bac1c300dbc2758512bc0df74cba0bea866da1ae40dd010384285222780c820674467b0231d1be68df74377037981c9e0e57074301cd00cf48bda02db22f9d1796168a124e9008474321d111d1686ee037881bd01be606f0070501299080288c74232222bc089220aa3aaa05d6022c82f6c3a881b7842391cfa8200a40211d0c8744437701bc40dfc06f002eb01245092488fa215d04014248a124911f440e62538335a124e8cdb425c01590092286fe46ffa1bb80de20e860733819e9178e2f9a384c372a0c322ffa08008dca4373237391a36069003489d0c820021b791b7e86e1468d81a401a4c0d1a035301b300d3c74220ce8911617fd09cf09e9084710550beb466da19200c6c0c6f05ff830181f3689ce0288238a90ddc6ef209d018261634167217d688fb053d229dd0c48198a1a3406a6069d03668103491050d9181671085022fa0a82065e0cd508c74289245446f9c7299089406fa488105048200a231d1be686ee06ed8383c105488fa097911b504f52737850341c891bcc37de124e8cdb438881c500e420e6703a2027bc140c8af344bb8159017ce86820cf5065e171d06100c13040145f5a136808441cd70c1304b90be90beb459f230fc2d047348804449548f44249d1d0c8e8b437701bd00dfc0e0b070501299113608de0258a17c02494410433a41005124e9cb0041521358396e04a6438121bb80dfc0e26024921078503c1568113608de0505212491c4e8ddf1bfd092746eda1bc10ddc06f1037f039981c0e04924e138bea822504648249246648b1c336d0e048e0643770377c1c7e0e66071f02bcd0be88d0e159504f248da89da841f04f28493a376d0de086ee0378837cc1c0e0464444b84a68493a336d0de093ff437882f5c1c0e074408b1a6d0025346e682004100110de70ea0cd48dca468d835dc1afc0a3714d506ee03811a7086b381ae49fb424990a98068a15bd08f3032f01231355619aa37de206a18f427ea0e488e4b439321bb80de20de6073583a181cce0741381f08ee02af053483532353d1a360690035881b64380c277e2548129a0c7827de0dd443ce1e6e86300200a2fad0998099a079ba279d175e0e1a4387238790ddc06f106f303a181cce116343a09c25830c09ca8200220691394868e468f06b088d189df868d9c3382c205a9821a081a88c58be782002206910ee8d1a468d8d2a8353093e864f0327c5354249d1bb686f0437701bc40dfc0e0708b1a124912bc129a234229aa370c17d21aee0d7e051b8534825322f5cda0435fc29a414603dcc10010db086da46db234780d220d2606bf835e80d24704a3810100210348a37023c053485f5a2ebc17d485f44dc3218b00c5c18261a341b1410350c4f37b70d2606db0bfe86d7a1b651a360690036f01ba82e04447e15e68e3f439121bb81bcc1b7406fb846486b326f0c246418300c342ffa0c520c4e17fd089f127d0d37434f2346c1a4c06e80370911f8200a2fad0998099a09e513200d4d06f10e6d0cdb46eda1bc10ddc06f103a301d10ac2c18a85ff420a9136c14b20de21d121d0c19ea0bb20baf0f150744033d2399cbcf428d8579c347c40d4160840d4273850fc37cc1c34046444f522218133c6dea2f3619ea08ec206a124e919319b706911a950b171035072246f3037dcdcb4129908b0231e1c340e6f031884f48dd003eed17546e8e32e837de112e09ab0a05044c16af064805a3031e80c8012400683a484c26868ca708ff023bc19ac8dca44b72346c6abc418d167c86f11c9705d00dc6221b810ce11eb492a9564821b021982ac892551035045a118f0e3f4391239190ddc0de6037a01c081bee0e6a20bd18681ed70bd70cf505ba063d0c9a88cd85f484731b79866da33690cd886800685867a84ad093e868d81a400dd00dbf033a218f064d440dc33a417580924919920c706f41cdd1b1c105504014493a376c0e04082a422484a68200a37780e34082a441f01078294c22bc463c13b0165c10c2146c231e080289274232237cd0df48df743770377c1bcc0ddb03810383c1d0c0706039101cd0105490080da7012990ac208fb24e50927466da2378368c84b002f302bcd0ac419ea19b684b145f3a2adc8c5c26d80b10211a0bcc19ea2640326a08028beb432401bc01bfe070e071b01ce0105489af0238827a9236a04f2448fa18c50a72061114af04014493a11a008d20490451b037fd0de20df608c9092644bf812f849f4459c463c152489e41bf90ddc38de124e8ddb437821bb80de20df3204910ca09231b0e08010400435c836bc17fc90f2063504ad050bc319818ce325a13be86900d65092647ff861a10bb40bb605db817701774075c075d81de81e760f3e03eb03efc0fc20fea43fb03fb81fe6092e024d03378331a04004ced21904190c0c870d1a068d81fac9aac05ff236bd0db086d9436d236d91a360d1e034801a441a4c0d460358835ec0d8c0d9f0371037280d28069a035801ae81afe0daa0372035a81af40692033523359356084c00567815a8356e05a94d5d8206908a812bd044701068122e89eb04ef928b8972061c930f20a0f10af0584420024af410740917432b24bec523c10010918891a497218ba83051aa986e7a34986a5c22dc131e0baa0d25069dc34ca04004200a6a011b948dcb46e7a346c1a3c0d26068d01a641ace06b903680352c10348454041584f0d10548acf05a3016a50b2808af04470106433fe89eb048ba1bc40a1288eb06f7013702184100119ac8cab03e0a69bd1a360d1a040d220ac9c2c249d0de093ff437882f6c1c0e116342f204a685f5a367c146c0a8f0831a420927c686f104eb01cd8304c1001108e040209f78696c19ac8cab03e0a28d8151e4f8e1b968d1e034c034fc0da005a94224269300f82846e048ba11e01f2c8546051b13e38655813449a8c100108028beb460d833591b948d1b068d02c1c10348a3604238418d0de206f0072581cd8105499fb4593860982dd0466064d41624116e098f0d14268b5267e859926190bfe46d7a346c0dbc05ba1935040047eb267e5108e040202150684c17fc8daf436c2346c1a3c0d4603648245d163c88d705c39a0784f5246d418be18260c141a0c048ba352d27de8d26060d91f1846b8681d170e0b1e499606c88200a2ea830ec19ff437881bc01c9619fb1055072808b1a16880bc84d2e17540b0e167d040042c821b210d9286ca468d834780d200d9f06e501a380d6806d8069b035d819ac881a48792182818360cab02d4a4f0d0f82888e056782a3c13d60a36084121370997c1001192c86de46df236fd1a360d1e0348034681abe0d67035c81b200da80daf06e3834fc1adc06a4035901b300dcc066a466b2669d186e0bfe43050183818360cab04ef822dc3358081a499f84f0d0b228acf02b5019780b8809cb048ba142908324d16080084020215061e408dc4c0a131e199f4617832e81fbe8a360cac865c87eb42fad17fc860a060d832ac166e07c147eb22a3c17540a3609f1a418d0de20e4b039b018250b2c4dc20c7418a8461783218131e66121974066a45c5242b06e541001326e88470271065bd085408f2042703f7d32e20fd64cb9a346c1ace06b9087f0a1686f3073486cb016e82ce428d8cacc1c9059f4100132c6066a4983237291b9e8428068d834980d720d4b0972850c865d03f7d329e86a44348036fc0c988a360cac816e87eb42fad174e0b260831a1bc41c960736059f22cfd0c24182608028beb424622b3c32748d1b036f01931146c05ba07eb22e9c20c686f103780392c0e6c082a4304a2c3c18be16821ace06b9087f050a8200222dc31c018f60c81a64200cd48cd6430e032ec323c8d1b06a301b780dc4048c448ba1931159e12bd0286220690d1c8d1e034d17c28200234680d320d6706bb8206913d6920a028e013e813e4187c028622b3c09188d47468f0349c0d7c0dc6095e84aec41dc37291a360d6721fd04e9026c04f28c7601429142e861c0335237290dcc8d1b034801a641b7e045445b7864c820021ae50d748d1b068f035180dc40dca0347062ec48bc2b3c09188d4646a5a346c1a4c0699035c8373c0cd4861c05ad1263863d0633813d618b9456782aec318a047c465d019a91b948d1b034c81ae40da80b8a42c7030e8931c359d0d688d1b068f037280d42066a465d032ec23e410010d4086a1468d834781a8c06e206e501a3812348cd6495e881a8c57819a91b948d1b035001ae40da80daf028524a9c97ec187019740cbb0285211f11aec86900d45040045ff236bd0db086d9436d236d91a360d1e034801a441a4c0d46035881b881b94069a035801ae81afe0daa0372035a81af4069203352335930f6081a495e82469122e84c00567843f8265e8a6704e5a277d133e195a17ac0ba7059304d10831c2d6822a461d421fc61ca080088560270127685e3160c856782aec25961232256e186b048ba2e2c197c84e0098405348200210a4109c40e20800892647ff85e4512f404c00567815a812fc097b0bcd05f510814087a043d810f810fc0e9a03aa03ab81d740ebe43b001d840ec80806040584824308a939d0991a346c1b940cd6467b93278c1604c8d1a360d3e035701ac40d6c06de06e50491013f40c9643352335917fc9325465501b6108dc09aa068f0245d13be06b0035d128b866da3ffc0bec060a09122321c2fb68d1b03500357c0d7206c806d301b501b5c06e80284a17a80ce891d5026e033d819ac965346e5a1b990bc00d1e0348035781adc06be06df827e8193497eb4475824380b481351499f81d650b2005bc05d50458d0de20e3a0bf7226e809a00ea7423e21d4917148a8b032e014f915cc056205f52445033d4269913968a5f149505a405f5a4cfc0eb2859002de02ea817161163475b21bc4164c0e4b039b02cfd18b618261ffe0d9f06d58372819ac8654060d934d88ff21a991a9e86a9468d81a401a4c0d9606cf81b781b9406d906eb833592f888bee23ab17bd463311f285b7845482fa217b02534458d228214b208008cdb47ff8325918ce10f2433a22bd815ee057c03e881f801f8c8fca07e7833d80cf80b3707dd22ea80b528886051b011911be68df74377037981d0c07340804118c85ed05f4870521bd0745c1bb8743410010994099603a60203824e091fe4643844606a7410012f168404040702fc817ee5a8a2ec4176e0bbc85d7118ce0c6a05f702fcc192c96f0436f236fd1a3606900352012311234846c2da304004493221ec087c076004030202c293016a24643046b492fc1001124c8c660bae221ec087c08060405852602d448c860b3d925f820022bd81014080f02fc02fd8abc41001124c92090246224692e6a846c046d012a0095214980b782321824aa081a4214821382e829746468d81ae42e86285a1b940cd6467b94bd86b381ba0b81c4911192c8d1b06df236fd0d720d1e0348028591abc11b2026a1729820025c052e2217220ac1819d12d9486540abda1064106e16d606b3836bc13d690f204fda3259214c35ba08008926495104a4c24801233049f250ac11dc08ef040d210702734132505ff23259264036be2e0e8cfb04f9848291ace8d1b036003728155c852219ad15830b7d2346c1ace09eb431e06748b77a5be42b0616fa468d85b450c72489a1b9447ce19f61226468d81b881b940cd642910305c32b4213840d45af4ab241001124c96db4949824f908ec08ee047785b811a360d1a0b68a20690bec041c274b0dca0922019a919ac8cfa27131583033a25b290ca816d1468d8361c24880ade455f1343849321a980d720daf049f243c8157c48e219ac8dca46e5a1b991a360d1e034801a981bb40d8a09340ade82002205c98c41001101c080f0b56a319818ce0c96436f236fd1a36069006e381a900dcc048c4972066a85ff248241b5e86d842462346c1a3c08f2023c037280dc84b5608009643457b05a542ac884ca04cb03a6c1e5c07a207a3056c52b685a4a08008926420495748200224991ffe1564426481328132c076903cf01e810f440f4b0ad8a1250129c15bf455d02aec1e5496784b3d8335919ee552a1b948d1b037414bf8b33832690dbc8dbf468d81a400dd006a40373019d112348cd646550235c194e0f27454795de8b30824691a8e8d1e06c7016e82c24249911ae08da025503c9d1516165346538592d11d605ba0246216112632351e19ac8dca46e5a346c1a3c06e806ed033f833a416e80b088d8f44c7849e10d2006ee06b795c28200224991ffe15784206013240994099603a603a6c0ed20f2e03cf01e810f440f4607a5856c50928094e0ada056fd15740abb0795258711a360d46035b0372812348cd6446b8236809500ca70793a4070151e576a124c86c806cd836980da80dae06e381ba00ce8960a066b2372d263e8d1e025503768a60c2ea816144d861ffe0ca7067b819f0195405bc0793a2a2c2bd2131f048d219a91a8e86a4465f234780d200d5606b7036fc12b489f7064b23269110c07904643814640bd405ba02c802e2d11d653fa124c88d7025405778192c8c8702d08577c091895cb1a8f08eb2b9b0dbe468f035b813ee07904557814641356052c438ca1c690ddc0ddf038103a180e4010d224ef0c8702d095c9868f01b402d4c16a50da2898f0693049e10d7006ee04fb81c642a441e4215bc8d8746c52346c0d200699035c81b98265e8cd645bb14b98493212a40aac48a6124c95a3066b237291b9e8d1b069301a980d720d4b049f21231157c04b40a1309264acb024691a8c86a4468d81a400d4c06e806c5024f9157c128c15bd157b0ac222b2c244e092646a3012310ce886e946eba34781a4c06ba035481425096824fa18f4325a1a0e19ea0ce8892643742375d1a360d2606c381aa4a73c2af849f433e8195414ee08dd040044932559508140760049582ff924120daf436ca24691a360690069f037280dd40cd6433a232a8237455700800881a468d247a11a360c66063381b7864b41001124c8fff057b815f015f40eaf077501f440fc00fc643f205365194e14fb424a025382a921227297b0cf702ab019f0195407be4a9e824691a8c8d1b036a036b81b8e5482124c88d70254016a50da086d144c7834781a4c0d470362036f80d70048c456f2325911d60aba055d8283824f08f8f44fd01bb815160f57438c82abc135614b21ffe131f048d219a91a8e86a446a5234780d20069106ab035781adc0d8a06df8359812b48ade464b2221815740abb0643828380a100cbe42f502778171684d40475827dc1eae851904c7849e125361192124c94e5467d032a829dc046e048d235190d488d1b034801a981b14539e124c8d3e469fa346c1a3c06a60362024f9157c2b7a124c867443742375d1a360d2606a3037280d52048c4a5f066a863d0aae8493233591b948dcb437324c7d1a360d1e034801a980dd00d3f06ed03628298a093e455f02b790ce8855408dd09264254812a80ce88c7719fd0c9a463b867489c5893e86a301b88123488da0cad14ab4a5a0326919ee1227293d092646dfa1b850d200d26035201a78123484a8117f09264a4f2346c0d4c06e8049f219d1157c10cf467d034ed15bc86911b170d37036f0433c117e8c9a467b911e82fb02fb817de05f805f9018282630142808ef047a00918891a4475850e828fc88f2023c050ad27320cd646e52372d1a360d1e0374037688f841001124c8fff040d24cfc10f4087e03a483a680ea80eba075f21d840ec8092b024c01d65131e146646558475508dc86e8468d8d3e87ff833591b948dcb43732346c1a3c0690035001b201b4c06d406d701ba01a7e06d006c5036fc0ce88639064b2321c0b2005ea02d4a17800cfc05bc023722b790a3c0baa055d02aec22c6847c4753a1bc4171485460717838e80cb80a3a14f50c1b030604c3119ac8dca46e5a346c1a3c06e8069f8376823e0067442d204ca0237410011016047626870400449323ffc0bb40bb605dd01d701d76077a079f01f580fc20fea47f703fcc125c13f5460d8307819ac8dca46e5a373d1a360d1e0693034681ace06b906bb834fc0d7c0d4b040d2123112348429023c021380a3813f908dd0ddb437821bb80de20e6603a210c4829222b2c154c09eb2071136f4423822dc131e13ef031d13d886a5a34981b9e066a466b232ac0f828a36054784f8c1fac92e325f5040145f5a2ea820c686f1037801c380e6c082a4304a26bc8dac1231123488f2023c04f2408dc8cab066b24d451b9684d1068f01a600da004480b530d3e469fa346c1a3c0dc706e592d5820023ffc100c082b09dd84e951fd4898f272d04004493215301534054e024c82b791b0e8d8a468d81a400d320d5f035c81a900d6406e60997a12311234866a453392c388ef012311234846c09a1a23b811de139a460b818e42478335a26ce865409aa04e24335418e826ce865409c28477824609354048d219a908d813434477023bc0ce88cbe4374a34783724100517d685da075d81de81e7c07d603f083fb81fe60fd645d5028d820c686f103780392c0e6c082a4304a165018b62cfe0800881a468d2346c1a7c0d4606e504ca448d4100119ac935146e7a20dc1a4c4cd626b610d208b1a1bc41cb60e5f26ab07024703a1bb80de2072e072d82de82e0437291a3606e823ab0cd6460fa372d1a3c36de0bc416a61a4c1b86124e8e07072d0129908b22dae21aa2f9e13f627ae25d02e6a124c9213127d05ba031d1337899d237390d220d9a02dd0b3a866b2305c0b740b3a48cb8c9a86a5891a82dd02ce921348d97468f06d08284a1429190e11521a360d3e06e50489466b4155067f44c9424be489221e491160ce906b906d7843c850bc346c36f437291b9e8d1b069301a981a964c361a3c363a08008926440b0232c08cc0937024e03be81dfe492223f6120708ff091a860d8183019ac91ac19350521146f12c10801066a461da37291a361b720800891a448ba2b3c109c1432171404e108f905300a390d4646a52352d1a3606910693035dc1afc0dc706cd0373c166e8cd6458d032ac197c8a3722510ddf1bf506f10e65052814f708af10550acf0919047825970400456782aec25a80b37421502c6809188d4646a5a346c1a4c0dc706e7832f8335436591b348d1b03488371c1a940dce0246219a911e432fa08008b1b021502ff909188daf468d8d4684e5a20dc4efc16490b88081a448ba236c32b444c86fb410010838083a052386568200210a010ac1426109e142a0d3206b906d782ff921e40a174285213880c3804544335246b090b42ff921e40c3a0a15094e127d065619ad0cfa05558335913d68dca468d8d678655067483770df386a381b901b9609164335223b811de32fa0d4c86a9468d834981b940dd7066b233e833a4142514ce272e192c91ac19ad08ee127d04014493a49e10ddc0df302322231d112c045904578129910548e07437886f0893a892788040af385c58cbe83810383c094c8bdb022c84bc8567825ec23fc8d4e468f01a680d74045420710926455f02b2c127c84aa19fd0926450b2142912d611520cd48cd6430e028590d7286ba468d83478248886e923e50d1a468fa346c0d200dca092221ba88f9c19381dfe0cd648f5a37291a36346a2412245e12d42b7a10348476127d06de06e5032590c3219aa24720c96430c819a90ce88dca468d86e8891386de825a0a17840d223bc08d824fa244e365a1a3e869003750674891383518091891fe4354a19d11a4c375e12348d46468d81ba033a432ac2374285d0d7286ba468d834780dbc0dca036c0325919ac8c1717fd0b6616af089a06f984648643816e032641ba433a41a991a9e86a9468d81a401a4c0dca036c8375c8ebc27cc4f5c4779190c0d4643522352d1a360690069301ba01b7e0dcf23e9092644bf025ec49f41a990d528d1b069301b781b940dd7064b2335919ee19d21b9e335a124c84a90255019d10ca845d6080088670437081a868d2347d0d248d1b0348034981b9406ea06db11d788ea8bfe86a32352d1a360d2606d781ba01b9e0bfe466b2195033a41a4036cc2fad22248c8a23550beb430a11c58200210c410d4206a09800b77021c03269091891a91b7f0c2b1a0f082a42170a1f8200a323816dc8d0f442f01724597c13c9143e84fe13dd09b6026d055c831f01368503c2fad13d4862009e50400468f81ac821fa206a1a3636be192c91940dcd0cba17fd0c471a1f06900d4904c0021c02ddc45f41e190cbc3c5a0d22359a1a36372a1a3635fa187c14fa0e682faa0de20e07094d096f08c30bea45e5118b83788dff82ce236fd0d201b3221762ffa0d2036fe094c8702470521bb80de80e660745817d117b419ea124e8cdb470381c841cce074408b1a12990be8897702f702bcd1a0c19ea124e846446f9a37dd0ddc0de6038101cd08b2c18e467f4249d19b68df346fba1bb81bcc0702074301cd0094c867a42f705f484f58a1783788df682f7067a8253225d82fa4399c0e88100817d50beb466da31ac18de0f5f43dd21f111f3689ce04d582abc0ac00a0b4288238990ddc38aa17d68cdb4653033bc0cf00ecb03c103e2d0f628f1f447302abc0a340a5648a021bc471b4249d1bec0e07081108c68200a2fad0998074e03b501e601e7e0a360831a13c90de21c3a08008926440d224f9085004be117d092644ab0255c67f4100110ac042a0a690abb02a00a6b873321bb8398419f02d4416045a7c43cc64d424990ce88dd7469301aa4111624fa1a3c06ba0a1506d9434806ea874321bb873342f6819142dba19ec19ea0d4c90e4468d8319818ce411617fc8592485906d882002401449341001086442b60b422d3a1bbe389e08008409076390fa863d09eb84dd89de86ef871a82f4096e887b2319c21e490bd0ce90c974326231980d1219d218ce435e0800892648740206908a00432045f2433c12fe24fa124c886b08668433c49f41a991a9e86a9468d81a401a4c06de036c8375c0ce88689085e81931190c2ffa0b9c3f7e17b6129a17b60bcb094d092744c38262c253412f808a422fa12fe0887117f0c77193506fe46ffa1bb80de20e860733840202fa42fad18bc0c5a0c130926449b8127033a41a240c72326a0c74326a080086d846db234781a4c0daa0349042a840d43478364c1245092488ff0239082a8435881a868d86d4820c8448820022c681716884a0b390d1e1b7d06ee0e050bfe440d236d91a4c1a4a08028beb44eb018801054842013d5063a0b4d04014493a20ac20c686f10378037fc105484914249210b011f408c746f9a37dd0ddc0de6038103a180e6804a64804025785f542fad0b4c85a942dd022181fac846446f9a37d90ddc06f1073581c380c128c5b09e906ee03788376c1bfe082a447f84918200a1bc01bfe082a447f049186fb0381c1cce417a207e86f106fb0381c1cce0744080401191118e892742fa22fa912ec095f094d0d1b1b3f09274557826ac206a86f1070381c440e28072103a2027bc201005024579a225c0ac2129a0ddc376e0dbc325e184c13ca0a880c5713bf0554053f8ade8200a1bc01bfe04914249223f808e220aa145414260c780aab13f7040145f5a1bc00e1c0e2f071b01cd809e489ea4310018250c22052c4295211c4147684e910550e070463a11642534129908ac20aa15760566028e0a47851589f682ed01f581fdc0ff320110927466da381c1c1c072103a20402015e68ac60563812990cf48897046f81798258c400466dc11811436140a1034893e468fa1a406a7c34581a2e19ea

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18677 22772 == neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18677 22772 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b63 : f 63 = false) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 84, 99, 113, 121, 123, 126, 136, 145, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 126/2=63 by decide, show 126%2=0 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (62, true, false) (by decide)).mp ⟨i, (coord (q i) 62 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b49 b56 b60 b61 b63 b68 b72 b84 b96 b103 b104 b106
