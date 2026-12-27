import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 13087334531) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 83022725570691))) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 22541666164743) (leaf 40133852209159)))) (.fork (.fork (leaf 40134925950983) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40134926082057))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 42334217805837)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 86321394720901) (leaf 95117487743109)))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 25840603750407) (leaf 43433863536647)))) (.fork (.fork (leaf 43433863667727) (.fork (leaf 81605370651179753903570950) (leaf 87420906365063))) (.fork (leaf 96216999387271) (.fork (leaf 113809185431687) (leaf 96217938927759)))))) (.fork (.fork (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 96217938911367) (.fork (leaf 113811198697607) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861)))) (.fork (.fork (leaf 46732801122309) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))))) (.fork (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 122109329903209914249134212) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 18143619751945) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280507029) (leaf 119309428007063)) (.fork (leaf 119309428007061) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 3959676955) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 51131384569883))))) (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381)))) (.fork (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342732825)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))) (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078338053)))) (.fork (.fork (leaf 55528894341157) (.fork (leaf 55528357404677) (leaf 88255274414891845003001860))) (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99517145063557) (leaf 125906229469349)) (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 88858040197222780681601030))))) (.fork (.fork (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 100617059377319) (leaf 96218610196615)))) (.fork (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))) (.fork (leaf 127004935774343) (.fork (leaf 127005338427527) (leaf 127005875298439)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 89464347826477860678582308)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)))) (.fork (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)) (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 59927477723179))) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189)))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805)))) (.fork (.fork (leaf 64324987412501) (.fork (leaf 64324987297813) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995749)) (.fork (leaf 99517816152213) (.fork (leaf 103915996881045) (leaf 134702859460757)))) (.fork (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239))) (.fork (leaf 100617327796375) (.fork (leaf 135801968418983) (leaf 105015642742935)))))) (.fork (.fork (.fork (.fork (leaf 135802505322663) (leaf 135802505322647)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558553))))) (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))) (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))) (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (leaf 47834058006599)) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (leaf 56629748359175)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 118211393151111)))))) (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 99135754527527676485877828) (leaf 99135754527523827993837576))) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 128107668971721))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)))) (.fork (.fork (leaf 99740291233316286277107722) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 121509793849541) (leaf 121509793800333)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))))) (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 114912858267791))) (.fork (leaf 122609573945487) (.fork (leaf 131406606491851) (leaf 122609439694991)))))) (.fork (.fork (.fork (.fork (leaf 122609439662223) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)))) (.fork (.fork (leaf 139639713815582235803828366) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185))))) (.fork (.fork (.fork (leaf 101553310987325458780586000) (leaf 114912858317001)) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 114912858284177) (.fork (leaf 123709085573265) (leaf 123709085556937))) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730)) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045589)))) (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)) (.fork (leaf 121510330671253) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))) (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (.fork (leaf 66526426882073) (leaf 66526426865737))) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764505)) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904)))) (.fork (.fork (leaf 142662397308512430458568856) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717661) (.fork (leaf 139103053652125) (leaf 143871470702081848601378972))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364418591) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653)))) (.fork (.fork (leaf 123710025179345) (leaf 141302345490649)) (.fork (leaf 123709890961617) (.fork (leaf 141302345474265) (leaf 141302345441489))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))))) (.fork (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237))))) (.fork (.fork (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))))) (.fork (.fork (.fork (.fork (leaf 125909316706469) (leaf 1892455)) (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639)))) (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))))) (.fork (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599)))) (.fork (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))) (.fork (leaf 127008828350631) (.fork (leaf 1908841) (leaf 66528037642343))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129454243913) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 66528037642313) (leaf 66528037642281)))) (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561))))) (.fork (.fork (.fork (leaf 128108474212521) (leaf 136904835670185)) (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 139104127590605) (.fork (leaf 130307497500845) (leaf 139104127393965))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452495)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131407143362735) (leaf 140203773255855)) (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))))) (.fork (.fork (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635)))))) (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867093) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 64328208916533)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 139104664461525)) (.fork (leaf 139104664461493) (.fork (leaf 139104664330421) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983))))) (.fork (.fork (.fork (leaf 140204310323383) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 2039929) (leaf 66528440393785)))) (.fork (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))) (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833451))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266875) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732019261) (.fork (leaf 141304224768221) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067180221) (leaf 139105067049149)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007))) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))))) (.fork (.fork (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578824383)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))))) (.fork (.fork (.fork (leaf 4309257) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4276503) (.fork (leaf 4227353) (leaf 4260121))) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))))) (.fork (.fork (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4243741) (leaf 4210975)))) (.fork (.fork (leaf 4260127) (.fork (leaf 4325663) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4309295) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4276533))))) (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (.fork (leaf 4211015) (leaf 4260167))) (.fork (leaf 4276551) (.fork (leaf 4227401) (leaf 4260169)))))) (.fork (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (leaf 4211023)) (.fork (leaf 4260175) (.fork (leaf 4342095) (leaf 4227409))))) (.fork (.fork (.fork (leaf 4292945) (leaf 4342097)) (.fork (leaf 4211027) (.fork (leaf 4243795) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4243813) (leaf 4276581)) (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227449) (leaf 4260217)))) (.fork (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4407683)))))) (.fork (.fork (.fork (.fork (leaf 4432411) (leaf 4440451)) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))) (.fork (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))))) (.fork (.fork (.fork (leaf 4473223) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))) (.fork (leaf 4424085) (.fork (leaf 4473237) (leaf 4407703)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627))))) (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4489631))) (.fork (leaf 4522399) (.fork (leaf 4424101) (leaf 4440485)))))) (.fork (.fork (.fork (.fork (leaf 4473253) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))) (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4440491) (.fork (leaf 4489643) (leaf 4506027))))) (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (.fork (leaf 4506031) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4440509)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919)))) (.fork (.fork (leaf 4473303) (.fork (leaf 4424153) (leaf 4473305))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))))) (.fork (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333)))))) (.fork (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337)))) (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))))) (.fork (.fork (.fork (leaf 4522491) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (leaf 11677319179)) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260))))) (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))))) (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 10200743955)))) (.fork (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11677319187))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 14362001427)))) (.fork (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))))) (.fork (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 95667712540696))))) (.fork (.fork (.fork (leaf 98966247473176) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 117657945423896))) (.fork (leaf 14698086424) (.fork (leaf 123155503644696) (leaf 10201423896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))))) (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))) (.fork (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 98967723868206) (leaf 12550783022))))) (.fork (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 117659421818926)))) (.fork (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926))) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 112162266251316) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 942139))))) (.fork (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13691805772) (leaf 14362001475))) (.fork (leaf 14362894422) (.fork (leaf 1794115) (leaf 1794243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))))) (.fork (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416)))) (.fork (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424))) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 123158993305676)))))) (.fork (.fork (.fork (.fork (leaf 13691084876) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x40045ed23ffcb5ea881a04b3812d012dc0ec703bf01e981e9c07a907af01ec10f640f6a279d83d59b2a684f404f502a1814fe0f466941b4c2cb034096602dc817080f2cd39647adb5ab126dc24391ffe5aeb422c0245c1d7e0efb03c721e401e4f670e1ffe5ac1429081da00ed40f0707a783e581f2e07d207d321f500faa0faf03ec16b689e763e6e0ae4530b03cca25980d345ad314a3dac98370234f80d8c0966051b813e0b596851eaad507c044632fb7aa4f11e850b920799451b96b090a3d52e68e6e1f02b42685b92d5d23b180f540f6b04f5d9668200a3ffcb5288414021d021ec087c0926076d03ba91ddc0eef03bd03bd8a69cdaa9279d8ede82e481d850d340a3714a3a1b810dc48dc6469f01a881a8c06c6035901b1423c40966059f827acabc20ecf428f4a468200a3ffcb4d68416045d022ec1d7c0f0e078f21e440f24079403ca969b10b9205c203be21e310d340a3704f596225528e86e04371237191a7c06a206a301b180d9406b2036284788abc20782427c01478ae94557a0f014f3b0f135a6843fc827aecac43ffcb4c687e143f203f3ece1c3ffcb46c5a5e464b1670c7fd43ffcb48e0ff707fd81f801ffe59df07eb3695009f169361ffe0a2e051f814801e7c869a04f5d6d6866b01a6813d60fff2b93154a879f5671cb4888779b3875a4243ed59c3ad1d93cec13d6595347eda1e890b91621e0b924f3b07eb83f6c13d7630e17b68fff05ff831580eec0fc607ff01ff112cc5a2a42e4968569b941e8113d65889679d81fb10b840b3f07f5a1a68528e8a37037021b8909f00d3e035101b280d6411e22abd14aa43df41724188c1fb217b6d9ba2d01218000c020c56077781e481f8c0ffe2cef01e819e7607ec451f813e013d7552a1ffe59f8477383c6c1ebe0fbe07df83fbd1fec5109b3510fff2cf3a1d901dfc07a803d501ec51ed659666cef013d013d40f2e47a3a2598147e4b829f7904016cf1a10581e1d656a1ffe59dd03f001f86954415ca7e4423dacd54100512cc59d3420a03b680ef459d4679d94c2c76f566d43b0c100517b684f82ce4a15400aa8055507cd03f3c9e77453ab35659c643f359c3ace233cec3e7428eace1427aeca9d67019e763f6eb2a689ea2c9b13cecb34ec7a79f8b0ec603b603b980eec59ab9f510fff2cd523b681e1c07aa07df01f811f8c07e604f5d90382b95283851d027aecd253cec3f543f6c12cc47a79f450fff2cb31666cb33a8c56077701e46cb256225187d666a0ff365620802d997420b596585eda339d1ffe5975430001a081dde07fc679d8a51d0fd886e1435001b04b3060b3f2cb0813e0b2fe9467209d054802a702a78167f65de0802cfdd46fd2379c1c4c0e5b04d7b24b480854299a5b34a2619ac0fff2cb703ba80d344f3b051bd6c48200a1a689e760a37062395a611dbc8414a5070f66a0810792b2b50fc703ff163e87fbc1005153650da46f3837981c4c0e5b90574f3b2941878987ff83b9c1e360fef47fb1652d1dcc0f1a07af03ef81f7e07fa279dd88882003650110340efa03d481ed09e760f56698581e59a959621e17b48ce66c86a17d8192e064c064d81f641f9c5935279d8fda82b901a68a50685b902e481e85146e0cdb46eba1a801b1c51ae04b3013e0147459226a5281f25118c7fcab22e8c3e250aa379c4fa427cb070781361a73409762a5687c993e9128551bce0e0f21c7b4e68322c87c9424a8231972b41001b2068409040b01db09e76076e466b01a68ae4d600217b4d8f645f503c7c1f8e58fa079fb3ceca6163f5e9e760fd76c43a17228b2d63951e0c07cc07cd16225b1d288f6279d81f39a938069a0623828deb33c1e699e7607ce42e4d2a1ac6ba15c89f4a040045ed33ced0aa0055102a902a98154e040502040311ac4fc1001121cd8c342060116408b407860403820380f10d8896c6514c2c77bc1340b18c8d3e03702947835303568a93d5a26b17c855007dbb52700d355cd2b1468c3e2a4d83ed8a336d8b3447b013400d340cd6051bd67383ce212c8528e869a051f81b850d4006c1027c12af920108bcf03ab284c00de01e070f75588947db21a68b0d353661f6c8cd6034d16219b0d2051a0517015001e6c87c242591623d0a9c10084757a379e57fd622d167c04f825954e5783ee22cbdaab56216c41c1a6ac2641a6ab9341a6abe4c24981d8f4efe0d340fff2c3b211600f0c0f1a03c721e409e760788459f94c2c63ed605a08028fff2c342105809220ebe03bf03c790f244f3b03c4b4c2c0ef88a37af930bdb4673a3ffcb0a88bff030001a040f6407fc44b313cec0fd88b3f2c0b228b8146e051a03d021f2109f1545a1ffe5849477303d781f7e0fef47fb13cec0fd4d7286984d72687ff96098b02c8a2e2c1f21ea40f60cf3b07ab34c2c146e1e5ab05e89662c1a21db0b06c076e6985828dc3b0415c8848ef98eb0644f3ba92f0572066b15c9aa6cc3ffc1ff607e127e4215c819ac5726079f213e2a9543ffc0b2a49d82c0d160789f90859e2a540fdf859f82cf89e7653230fd10fff03d833cec167e3d5a1ffe580a2bffa3be80f5207b043d913cec1eacd30b066b15c983cb410011ffe040903b601dd10eec0cd6279d95c989f50d30b0ec157fd43c357c98200224391ffe57cd42dc91b388ed057c86be4a1168116e078e43c802038ad32096602e483c5d5a7a307e119735ec01bac8d3e06cd036e80ddc57da42bf0162817b48fff18db2166053ce15aa0f14d4f318db2de080ac8056a465f031dc0d228eff42ec827b808a345daaf928790279d94a0ebe44335abe3433589f4a0fff2bd6215401e1c07cc07df01f811f8c07e604b315ed90ae44ea242dc82dfc9d463cda1f6cd30b2b4c83cd91f768b7aaf5f1ff00db104d0027c028eaaefc2f6d19ce8fff279d95cd0aee28c5e062f818c00d02068203c901ff10fd8d79a03d0228fc09f1557212cc0b3f027c15e2c1fd685c213e902b5c0bb80591662b2399d75c006f006fbcd8785bd0c1f8465c8dd64376234f80d4406ee036c15df9750025dc1bc107be87ff81fc5aef207be67459070a6e3a14d8132c0de70278a37981c6c951371790fff2bb601e241fac87eaae5d0fff2bb483c7ab9ac1005ae6a845c045d022ec0920049103ca8207c091c0966059f813e0a50685b902e101e3160fc232e451d037590dd88d3e035101bb80db05742078b35d19ae944b040f0109961a03a1c8594961c8a1ffe05981caa841c03c0415f8a626ba801bed01e09ae7286f003908d01e8fb41be41bee0e3e290f88afab93572d87ff83c3c0fc287e407dbb5c9aa58d5c9a74ec3ffca9b20f3e451f813e2aa543fd8aa021faa1ffe08f6051b95b591dcc0f5e07df83fbd0ff00ff603f5346b10b7205c207f3b4654ae02232e65ba0c1f81bac8d3e04b3013e01af406e00377028e8942a8de706fd022b908945702279c8a10c3de5512426cc30f80c422947686781b810dc48dc66870234f80d440d46051d035b80d7c06c6036501ac81af606c508f10977caaec0966059f813e0942a8de706fd022bd088056d72b70355e826cd5b78aaf41ef2132c09af4388a1bc01bbe38bc23c70fdea574040085ed233991ffe56c445f58315c18b60eeb03eb03f1c0ffc0ff747ebb45950b840a3a04b3013e2ab5c100117b48fff2b53a12d012dc0f4e03d481ec11ed40f566b5a34a0d0b7205c22b560f5b83d221478942c85b902e103d6dad5854bb0f4954ad432a036390d400dd7a97b0fff2b4d03fec0ee80fa703f083f5909a0528342dc813e014745575abbf04d0ad3105c2a50704006b39a1da40ed807790403010180edc8966059f813e0a38885b902e115a203b8c10e58edc28e8acfc294718bba37691a8c06a8021c8624ca72c1d960dc08dc6469f035180d8c06c525bf14e2c1d9cd5764284a5df85eda339dacce8602034003f6d12cc0b3f027c127550b720a3aab2b09662b048100517b6d64942aa015540aac0411041302fdc0bfc5156595c016e4a93ad5a6437021b891b8c8d3e035103518147406c6035901b143bfe11e22af08f86a8cda16e4a93ad5a6461f01b810dc286e246e3234f80d4006a206a3035680d8c06ca06eb01b040d6406c508f1028e809f056172aef83e1d9c10283003dd30ed5132c053606f3826bd1d5e0711480401bc0153e8e3b0390814a013ec39275497ad01d197608db066da27e847dc1478abbe560e03dd33e281d5e1008272121656700d0ed5132c4f3811dd014da956c339d0a4a0526052703e680f9cd2a142dc813e0167e549d6ad3230f80dc086e246e3234f80d440d46036301ac80d8a11e22af081f050a3c4a1561990379c1bf408af533c21c450e2486f0037901c843688899a21248a26aabb343452efc3ffcab4e55b92a4eb5699187c06e04370a1b891b8c8d3e035001a881a8c06a606ad01b180d940dd6036081ac80d8a11e22ae083e39942a8de706fd11f7850603dea167e4a1546f38a4f01bf40e0f254914b6c7b74100117b48551055381014081007c2446301950169e8db7436e234f80d4006b006a70356c23c4ce32a36b5696528f52761ffe55a26ab487e0aa4ea30f8528e86e1435001b04942a8de706fd155a48fbc0fff296d8f7a85eda339d1ffe0c9e032801de41e4e07d803f303fed0f4485c207f721a68146e549d461f0a51d0dc086e2469f01a880d9406b208f1155e41efe8534aaef392844cb51b6831f54b684631ff387ff955c912cc3fee1ffe556f44b30fef87ff955b112cc3e9e9ba10ebaaad0d1b52a52d3b4983623e3d187c08c6032a02cdc4f9604d844bb014a452e6cfaa0a010fff047b15538aaaa8c5603fc14c2c7fbc3ffcaa948ed703c283e580fc08fc6a9b30fff03fd03ff8a6163fea17b68ce747ff95474aa548c5e062f81a040d04077603ea81ff1096405c92a55a1a68166e057e262e03358aa2c07c8428d14a28aa580feb42ee02b5c9b5696110b2352f645bb37da87ff95404a50685b902e482e580b880fa607d381fd10d3454f06a53d50b8673a3ffc19fc0779079381f60a9b23fee19ce8fff2a85a1a040d0407fc42e482cdc98b84d7364518e0787ff946d4aa02528342e483e9c942acfd806f3837eaa7f43b981e3407d2a94752836a7ba2bbc8e168e8f437b037ae6cec58609b3ab45d2a790ddf82cb47dc837801c4652ec3ffc1f1c851a0258953a8a8163dea9ba04a1546f3837e8a9c08c3e14a3a1b850d4006c1a5b70fff119732dd06c2a8dd6437633a41bed5534d0b9254b12a5b94a0d1f7d52ba0f44079e03cd03cdc1e6c076103be15270a506869a02dc92de5a978851a032a02598167e539454a3a1b811a7c0dd6065f0cdb83cc21478a94054a5027c538b849352e984872151114ac091a45db4ea1876d83c3c1f9f52aa1fed528e0ca8cace0ae54b9a94133746a2ac85c91e6f4f3aa5cb0a9b28dac9f082a714ed880443ffc1e3653001fdf0a9b28da908282dcd283851bd490aa4c530984b302cfc09f1424a0b91455a1ffe0fd647db81fb00fd4078907edd36a866b01a689e7654416a4503f6e9b942f6d19ced4704301032780ca0068004b302cfc09f0528342e103fb9465c8dd6469f01bb81474545d07bfae4a10e448e4643790379c0de34a1a08028bdb6a2fa15500aaa055607cd01044104c0bf702ff12dd012cc04f8051d077fc51f63e1aa33685c2a8b94b046f0504f804b302cfca77c87d1583f08cb91bac8d3e037001bb814744a1546f3837e8115c844a23ef03dbda88c10962546282785ed217b80c7c1d4863e29275867323ffc1ff60fa703f093f2109f0541c69ec01b810dc286e2469f01a800d4406ca06e7037580d8206b2066f219b923c40ca6051d0a1541a3c065e065f832390a88a5a904dd9285513ae0de725480f7a827c14a99a7b05411437421a880dd80cde433722f69194c95ea168c0a3a07ff94f840fe8d40a6548d0f58200a2f6d1ffe0f7a483831c240b2a0f8e68da94fe91bce0de6071303a384758c70ba0cd040145ed237e8115ccd9d46efa37ad0de006f6038881cb01d1e470b04d7a1361085c097622822184415b605f842bca329818ce0aae2c390b5b1197217311bac8e7b469f0379c0d800a3aa79b0fff02a610eb91c1ed1b506f383e391d1c2838238590ed47bd43ffc1bf40e0f23ef03de920e0859526cea377d1bd686f0037b03a3c8e16781e1ddf4d3a0d340a3725d10478809f047a729d9a147a9c5c3abda3661d62a7132856a76237850f8b090e5197237591a7c0d67051d128551bce0dfa070781c98115c88af682b2112809380937024a94d4d153e891a42ec814c2509d28551bce0dfa03935385a50f91c2e549413e013d647a729c083cbda7068a2e028d01e61942ad1b506f3837e80e4c0e86074b83ade6f748cb90b14de0a943e470b2549228b80a3c232e43cc21bb10d4406d802c50d8551ffe059842bf37daa1d401fb00f9c07ea03b7025988f428b3aa6cb519b69b2a1654167c53130fd105b929b0a1f5087503e6e13d646ce07db81f381eae0fd703b714d4111ec0966051b813e076c8a5f320110e0f0743042085eb478dc0d353aa208028fff0413810500874087b021f021f81d7e076a077523bb80ef40ef62992a16e4a654533b42b943a8876f217240ec2869a051b8259808a884f806fba1bc01c6c09eb051d12918871a0ecf541c076682ca94c9c166e3b7a167c34ce0ee14f3b29418edea98d23b6c1e1e07e407e783edda2ac85c929550f37a989a3c680f2007886941a1724a5543bde0d3437222985212440f240789695501df10b934a0e19ad4c220b9146b2a60a07ea29554ea8a95514baca5fc87f907fb01e790b9346b2a5ec85b902e494ab00f3436354517013e295ac2f6d19ced2a12941a2ffc17f40cfa03d0212c8166e0a3aa53b0926077783bd80ec285c9a4f505c8a5070fff03fe03fec1dd4078e078f01ec41f4e07e107f7d2d882ce136752068781e0d344f3b27e42dc889c340fff079f34aa11ffe05b902e201fd16c6a8a2e053b814681f1c84f8250ab46d41bce49f006fd03ffca57c47de1ef5090e431f032f85c22859c05db1367512348495322d52aa295713aa10b92363543d112df6753cd338f1bc379e716417240f408a37933f0536a14d4fc842b903ffc0ff80ffb07f7949e87eb43ffc1f4e8fae03ed51c283d03317009f00cd6294510e3d6fd80de70703839b80e7807520242b35cc0b42528403e42d7a40a351f6e187c040153e5936ca415c37e81c1e841611dc19aa19ce8fff293d21a001dec079507fda2cfc12cd27561ffe059c2939a14840ed40f0729338fa687ff949b50ef4079403ec9499c7fd43ffca4ca8eee03c881f581feeb5812510d1c5834d013e013d604016928a21ec087c081e051d14961a4788de706fd0455822aa37dd1bf486f006f381d14a3b948521ffe51bf292603c781f4f3f660802d1c9422c01170117408bb024801df81e1c081f0247148e41e2c8a3a04b30d79c1c4c0e5b07474d7982bf0259819ac522b454d040210eac8eaf43780379c0df20df70457b2e24224d4879145c051a051b81e090ef8ca5a4ca8238190de406fa071f8b7c0224d47c0a3c0859628fa94774a4028b7e2909a379c1d1c470ba3dd0ce746fb037e81c5c071a073f8431569d888af679c8c18c0d14044943c0226d8139ca838025f078283be3296931908e0742ee0379c0f18b77c06fd08cb99e7237820f010a3f028f01df10f048b7e6fb50c3e051d51eda8f48bdb85edb4774a3c88de703950396c47588af743080ac786fb037e8115e89b70893372228e98d8f43be53f7c17b68e26072d83a388e160af6457ba26bd157d1c32120e87024703a41f50de00de703ab03a18873005dc6edf51c22881127c91535414e1bcd46e220b6cb8aa0930f0607a701f328d643ffc1d7c076903ba33de4a20435818f7f0e5b074751a1a6e789af8707a1c211bce0dea074708eb18e16c59e1ffe0b3f1ff5519b43f522cdca1ba8741474321bc01bce0ddf03a28396c8e16504b457ba2a5c8ee2856063d30ce768baa1494149e091e28ca07ce8623cc09a8c603dbd09ec516503cd212c8147e0b37a1a5514d03cd212c8147e518507cfa2cee6b4415f808028b3f027c0d3bd1bce0df606fd01c68115e88ae67e801219107e5120089338c99e730b3a28b23459412cc04f827c3a30f814744fe1480421d591d5e86f006f381c441bcd29caa29b43fea2c0854c0259144043ce545640f388a3f27f0a13e098b81c256e9b5157454d50419ac050538200a2f6d1ffe055402aa83e681f7e07e144b3473ba8849439d167e50d042bf028e80d34513e28a1a2cde880c2cdc6b004a22461f141363ac4100519ce8525029302938149e091e067b82598167e04f81a77a379c146e0df606fd01c681d2e08af689001125084251122891a1f05187c0b7e50710af767eea40d039642f6d534a8ddf46f5a1bc00dec0711039603a3c9d4a470b0302226bd0c3c2bda0802b4312199011259fba8420041f91c2d9bde141619ce8b9b02e702598167e50b5687505e982a602a6c69e1436aa1ec8f9a07df91d449f029082438321bc00e591e4aa1b343ca1bcc0e8e2385c3b48673b439d173605ce286f143a08fb4d0b543a0ab56e385c2cddb15d1f110a980a9b08412383d1bce0b3f69df38b442301e7e827b07bc8673a2e6c0b9d315a153cdce219ce8526052783dbd09ec0966059fbfd2a6c44f39853350a2a6a48f9f8673a2e6c0b9c0fbf03fc83fd80fd48c4714a3a1b810dc286e246e32371d1a7c06a00351035180d480d5a036481ac80d8a0d4708f1142cc167e04f8a15905b902e103f9d08e2066127d5b41c64fed31590e828e8643780379c1bbf412e17b68ce7462f018c1fd3c2439528e86e04370a1b891a7c06a00351035680d940dd6036481ac80a88852a14a3091a85eda28e8942a8de706fd0383c0e4c0e86074b83abc1d6e08ae4457a40209bdc5056422281270110c0bd653e590e3d0b200ddf46f5a1bc00dec0e1e039603a3c8e1604d867f1057984631418c11f68d5a469f01ae00d900cc6053311e0c3d4ca522135e84c00260a9758463023ed1ab48d3e0364032fc17b4853126e7214318f06052a03092f97824a229b89b962a7e6aba475846f38396c1d1c470b8ea1355d06f3cf838200b41105edc100517b6905b46f3837981c4c0e5b0747471d827c47368200a2f6d1ffe082e04b7812e00ec80efe03d403d7c0f628f6703db010400bf85007461f13cec1eaed00d42e282cfc12cc04f8026b21c450e248e26438a21bc00de40de7037b01c180eac072906fd03a181cbc10080457222bda02005794563a1614088c10c117ad05900228041185eb51e089fc68a9702a60b6f1216c135a9ffe4f3b07abb400912cd313a1e5c8a3f059fcfe382dc93f940d344f3b07aba172412cc4b74027c028e83cae87114389238990de006f206f381c181c7e0dfa045733f9908a0049442961e9d947d87a5a14d33cee5bd425988604184026241e2409f13f1a1bce37ed218b08af4457299e16fdf1ff22c3136d20e0487044378037a81bbe0745071391c2e3d641c090e0886f006f50377c0e8a072e2385c7fc87ff93cec7eb4335a7d153f048da28f57459fb8c1a7dd93ef81e8ecaea9e6ccfb927bc0f2e876313cd03b2c2ce88ef48de7071303a381d4e040145edb295d12de04b8026aa30f80b7d1e867026e2d21afe86a21b1f0400440b13cec3b74100108184f3b0f114f9f43d513cee7b553e750f533da69f084f8627c823e580fc407e507db21a68188c4f9145bf827ae5b9d1e2079b53cec0edc4f88461f02ce88ef48de706f34a73a3e3c7a1a3e8c7a182a813cec7dbc15ca7bfc396c1d1d1d420802cf7c17b7040145edb27cd0aa80555195c1cbc82bf4d6a85ed33d8917d40beb07b303f1c0ffc4f6c19ddb3cec187c4f651faf4f63279a0fd7a3c147918200220689e7649f31ead43b546f3c9f4859bb4ea820033d691034096703d483da86a4c4f3b1ead4f4027a8a15400f5446391a9301f711f6c8b2f6a6f4f4f459d37dfa7a513d2c6a4c4f3b8dfd4f3b93f9057e27a1a100517b6855402aa93cee39dd1e3d187c0b3a94ed0bdb4301030180ef207e6940b05729d930698651f04519d95100861db0eafa79a335ee4f343ffc93cc8de706fd0383c1c360e2e038e01c981d5e075e1ab893b741fee0ffa03ba01e389dfc0f3e47ff884fd0a8a4f0642dc91b393cb686e043712371d1a7c06a20352035681b9c06b206a3847880d3011ba2784a14b01f1c851968194dc6026d027ae7724be789e068c3e9b810ce763c0819c90ce286893c5f213f4200a151487c004da04f593bb85e5204864242a12680928889f04738229d107ebe9619ce85b923672796d0dc08d3e06e701a609dc88a5e38230fff10d6aca950b2a0c760324218d5bb2484fd0a8a34e942e5016e48d9c8c3e04cb026bd0e2286f006ef838ec675c4e2c1c8ea27d8089c089f3c8f0b3a115d040045ed23ffc19ac069a06231270d12ce04b4025a812d812dc0762076383be80efc07a607a701ea41ebc07b043d901ed01ed4080f04b313aa40f2c8a3705bf813e08f4ed382408f2cfe9d3d3a760a344e710f31097f182f89cea3e647cb827c4b738370a1a801bbc48e216f70ea20edc079c43f601e241eae0fb707ed81f381dbc0f9b0259027ac09f13a2a0afc0d3e035101bb80db04b040b314e8023d3828fc9d044e8442dcb3bba3d0b2dd256cc14689ce23e1e0b2a4e7b42dc91f30147eceee8f428b8e05c3828fc64e21008211d81fa17d74859695cf0ce7672da2e6c0b9c0f5e07df01fe00ff44e6003f5231189428079e425910ea10b722d4095ff4a1546f383a18167e096617ad4df9034d138bc12cc0ce646758100117b4ce42425a012d4096c096e077d01ed0101e0f5646231391511ec0a3705bfbbdd83cb2cc350b72d37217b48ce66718a31189c6e85f6064b8193019340f2617d946b7a717338c81e6cb3bb42dccb7385bfb51f87ed03eda717529783b75382c1675389e1c1e0e2e038e01c9834e6dfce9c3207ba44db93879187c29474370a1a800d8338062cfe4e1b447b4b1983ce228ddb1ec2f6d132c053614b1214b0435a8de7071303918876acad4426a218600a02e4a2188c43a842dcc9e5839221c990de00de706ef81d141c4d1eb217b6a7cb0f03a1361135e86f002608266dc66c15c8942a8de706fd0383c0e4c0e86074b83adc210537ba5ab638fa9b960a9f65c0229b8092885d5059f9285917ac85c50457222bd9ada05900222822189b3a889e06efa37ad341886f0037b019680e50072c074782b1c8e1615e69a421fc696f6383e322e1c4608e2053108ce08fb8b0c022bd9b3a8937322d059e50b10a5b1273212510c8205e103328d2ea367216e40a400fff26daa12c49b6ec9e357f1b57187ff816e83fa416f879f53660147536b20e588e5b43780379c0e0c0dfa9b3b4d7e9b4504014457222bd9b3a889e0383220bd0de0083f6fe504f81a77a379c1bf40e0f0200a22b9115e8450044f1b9a86efa37ad0de006f6038881cb01d1e0a3a05edb1c2c15ec8af742b6018110c2004f809b134f01bf504014457222bd08a0089e0dcea20bd0de004213151054c054d8d3bd1bce0e0f875d0bdb638582bdd15ec89af455dc70c8242a1219119e0466240c8a68a3f0c2a3814dc123a60ab4d67269321f326b343d3a693535249a4c8927048f01e6909640cd6034d13151187c0a3f1b1101219090a84f80200a2f6d93da4bd2457ba2bd90de00aba021801c4453be89af426c2187a2824339d11ec4d26449381494149c091e067b934a11a5e0a9a02a702a781a764c54461f0d93d1bce0dfa16dd822b960aa844425f0a1bc01c3c071103960136115ee8aba055d92f5c2624259809f12f429a488a9b6c674d221ad8b62582a7363385eda339d1ffe0c5603170317818be0630034081a080eec079003d901f541f8c0ffe02fd02fe819f407fc44f58259898c407a06650932d499dc4c642681a18a6651c10050d340a37027c133a57e14104e42f622f5d1bce05d40254037980e540e5b024a331980e0c882f4378037de425434bc0a90054e069d828dc0802bf0a05a302df88ed04ba21e4704788974eccc846f3837981c8c0e6e039e01d480b424cd20417a157808880b0f4a66b0558200210941036841a047da236c9994856e6839066a04cd051686fd0383c8c603055445721ef908800446024a21278129e108a662b2118014ac0b9f024c214d06aca359a187c4ca442a70a51d0dc2b64f43500379c0d820dfa23180c155115c87be4223011103c12e90e09f0d9ce6b3e4c6393cf0a2e054b82a680a8c0549263213205187c040148272fc281bce05ec46f301c401c4c072a072d8175098cc0af7457b220bd90948585021881bf10de407190274014780988135a0802904e5f850379c0bd88bd746f301ca81cb605d42633020bd90948df7437801c181c6c3a43024a22798177607be47f5a2ddc0d344709028f07c894d98111182ac17464ef5282c72dc28fc98b804f81b2f812159022121a1bbead4d0242a12198fc6854e903305e9454f05e8a626a14840ed00f0707a783e5e5c642dfa3d0d31191e1e0f9a24fe31d59153c1cba6e714c1d4517028dc0a344c3e4200a10540921295208028bdb6617a12e0097407a8214d21e95096435e256ff0379c1c8c47861bb98494a52a210050f3487c15b11012c86c48848644758233c105e8ddf46f5a1bc00dec072c074791c2dae8d30610ef0079407b581f665c64339d978485250293029380ed20f0603c201ea00fac091e067b8259813d604f8980d0b7e23b40f23a5cccd88897a08a9a1a77a379c1bf40e86182aa22b908884be1437801bf80e220e3e039612fc50ba20aba02f4a16402bc52fac0f3484864242a2369866483ae11ec0b7e23b40f238974411e225d3b2f340f82c32397af040146ef81d1497a4882f638583979085c06f6038a09af837f038f80e9c046c065b8a0e86ef81d15ab3c28e8683290c869df0400432a0231819bc88fb42948375d109c06a0040da363a4f752eed1d8c0efe04b311e8516fc37df1e5d0966027c0d7991bce0e5b074711c2c17b68af7457b22aec0c08861e051d026bd1c4c8de706fd043150b0a22be0800890e5c5d823fd269e23fa17b486b04359234f80d440dd6037103379194d1d6a0800b17323828e2ec1036c76444ab8255823c4b874035824e781a7c46a294448a9b6c511e4f8e170bdb472d83a384758c70b04bf862c857b434dc1a74d6d619ceadf5942b0a9a080423abd1bcf28560b923d5e96ec85c905c387e983ce2170879dc1655bb44100117b48fff02b912cf912ce04b4025a812d812dc0762077d01ea41ebc07b043d90203c96be8b2f259187ac85edaca281e8ccb3f03cb228dc4af28536054b02a681a741008659181d591d5c8eaf43ac226580de006f206f3837a895a88711038c01d281c6e0de621daa38bc68480c2f8fa70a3f46570fff2367215401dae07aa07df01f811f8c4b3042ca82cbc0fb8cb2a25958f36a58daa88518ec063e151a87b8851bcb27859781f71843b08ee817a3f0a23d38ed9119642cf8817a1008258e81e59146ed38211ec0a3b4deb040054b58bda87db12b991ffe33bb42dc82e38170e07e965818d85560fc232e46eb21bb11a7c06a2037701b609608063e0b400c8e863f4a8c853b92ba50b2a058a40d30bdb46f30381c1c4c0e460747065a995e2c7ac4475826680c3011684ae7090685eda37981c4c0e8e0cb531eb10c08899a206547dc95cf083612f70b3a40d307ba656f8ceed0b720b871825b2b41b0ac1654677685b905c702e1c95b0423b7d7d051a07c3a6fa989ed1e6a17b68e2621daa40c995442f6d0a344ac247c3a379c132c196a437c03898876a84d44475818305f1899460a340f87429b0265a509430f8188c4a8a42e482e1c6b06078803b703f681fae0f9b03f4a27ac528e86e04370a1b891a7c06a0035101af81b9c0dde035912a510b2a0645032212a4d953e423b0fd1090e465f014d00d22a7cb05db0136112348976052b0110427152a3c0f74c3b546f3837ea3ef42ce884764a630fd10cbe029a49f1a53b21654950a8f9607d7ca7197d00100117b4ca7142a881548154c0aa7076b81e14080a040807db2d5dc13d7295a8ef4c7a306f3838981d1d1eb294c24a1607eb81ee913d629474370234f81b9c4a6303f422cf87e52a9bf621b0635031f0648a1daa379c16751dea188d2762135e84d844cdc5048200a1170090c1df209f0bc826aacb5510fb94a5103b081df250b412c80802ca39443d810f8948c3b3e0de006f2038881d188e1626be17b684f8022a237dd1bf486f006f381d141c4c23ac638581304723626be0802c6d0422e022ec103e048e03c1212193e0e8702470321c110de006f206f501d140df40e3f039711c2c5be00af764719950a3de47a186f38dce23ac41d151d1c8e8f43780379c0dec0df70707837ad082c259a36ac379a3d5c16fa1d44237c2524339d1c5c071c039303abc09b447c6153f0de70707ca0783f622cec3f8c3a186e70421a93ac49d5459f83f990b2a0fdb462302deda67413e59304100517b6855402aa83efc0fc80fba63c80fb7859bc77a859b8d6023bdc1768348c256812bc125208c91d6608028e5e5af0a1bd80844071409b105996e4f04f670d70c4605bdc7a1a4f0abebc83b4bf8c5f5e32a065950bdb4673a18b818be07ec459db8c3877581de19d142cf817b68ce7464b01938193c0c9f032801de41e4e0f6a03ec01f980ffc0bf6033d127081fb68c4605bdc6cea41001e8991c8c92c24d421cb11cb686f006f3837fc0e0c0e7606fd03a18936048b9424a21538f8cc100512364947442d9092508a8854e024e05eca4b8926511236499e027c041391bce0701039e494785bf47728200a103809f0104e54d48379c1bcc072a039d12092432d2635094a094e05eba3a1d1bd40dfb36350401424a21c191c1c8e0f437801bc81bce06f906fb81cf80e82070006f302f5d0bd8c9754207010c010b6424942bc2115113df238e0802847a4417a2daa411c34bc0a900a96054d01538146e494d4378037dc0e50073803a0822b9115ec24902529256c09288e0e437901c001cef251e0802849c044301118093205e94417b20900de28ac70379015e10e000b6a08f50ddf06ff81c841cec494424a30d7a423d4100510be289e094a094e045721bf11bf486f206f3838fc1c4c08ef0200a20bd925ab01d07f722de872500a2747bfa269c13d42838028307caa44b84018200a30f892208a96054d01538923e891b0252922e4115cc8a12467386da48e21cb18ffe396e0802c8a12467020bd1bbec8190f7601bc01c3c0711071f1234026c4100591f4891b247d82bd9086049044378037dc0e8205ec424e48fc86ff86e7408f48b6a05eba3a1d1bd40dfb027c08afa3f48e5ba47c213e245cc100515ee8af64218123ad0de0074105eba253816d40494423d2574c707410051bbe07060417a125153660421224d04f891c50585089348d94378a37990de40de70391041390a900a9a0a290401644aa1520153448a2245c9233c105ea9ba36510a0e0989147391930401461f02bdd0842084752df29ba0200a22b9115e8421041f815e1917e8b5752c407388a0629f480b2006f002f4a1cf82ec410050e588e5a472da1bc00de40de7038301ce41cfc0dfa074301251115c88af5d21a253c08420444041f817a516ae17621bcf0e3e9134816608028c3e057b22178086208ae4adb09af86fba1bc00e42145215ee884709b1040044872413939540de7071301c801c8c072a072d81ce8147442b3034d028dc905a0b7e242c21254535248242432a1060110c08af46fda37a81d0e0bd742f62176412740a9f4507014c00f94c178032a0206d19bc8dd65bfda34f8109c042603580359c23c4a7a60802882f642f022b9115e885e02232e1786fda37a81d0e05ec42ea02b1cb1341005906c48410417b21291bee8dfb4378037a80e0c0e87024a22f5d09501452080288ae4457ae90d10bc06f002bc21d046d7a2b1e536604014457a1110107e042007f32283c13d647725bed07ca8200adfc4115c88af641822afe412c1005105e842e0a2b0401461f02bdd15ec89af426c210c4108e20be107e2d5e174ca7963156057842af05d8851f91fe10a9c480264058121990228ddf46f321bc01bce0df70707822b98f3622be41d68df746fd21bc01bce07065c1107024703a1bc01bce0dfa0457222bd849204a5373b048543812381d0de00de706efc38f8200a2bdd15ec84216c7d47f6027c29fda3f191fa8090cc7e70243213e041d6a9a906fda12511bd4094e4b6d0e0746f3813e082741c190de00df7027c20eb86efa42adb09410051bbe0706637304510b0c08ae865f328b85a3376f8673a3ffc173605ce07f7a1fa9167e17a669ac099622c147cd63e602dec16fc1e7209f11f1e8f48c10a8f8e8a97059d0b5398214b50582151d390ba426ec6474cc188f080b37236822a5c5b788de706f347a6859b91ee5147f1b428f628de7070783a181d5e100805ebad5e58b7437981cb60e8e23858db0d8b74cad826c438981d1c23ac6385b2b682a732d6872d8a56639842a6994cc379969991e368e9a8a9a02a7040211a6e0d3a8f330499535905960fd1040145edb1e4d0aa805552367473b9adab271859bc75694ec477a859db5c09a0133bb831a84e086efa7c452c7486f004a72fdf851f813e19ddc11d014dc289a1676d896623c1002166e3d5e1d4c87544378037a80e8a0e27875534f0039303a18218a8bd74673ad3ad21ea86964615069a8b3f040146f3038981cb60e8e197e020bd8e1638ce135d0d5f43520376c4b84337a121c8bda447fa23f908c0046e048d21ac11a7c15b508ef85f884bb8500870783a199674100517b6855402aa815e07dbc13d83dcc2bdd8e282bda0c8213c68d9c474547aba13e05b788de70713028e8f2bd1d010f0c0788459f828ea3684100517b6c73842aa0155465700fb7427c1cbc851d470884632e3e96de2a5641bce0de6072d91c8008028ce75aa4aa8d1177c05de0683a175409288706437801be41bee08af44572a695b63410057e52c6dc71190af7457b31c61108e06106abd0401638901359086220be0802c70a17b70bdb638582bdd15ec84d642b0018783024b8b05edc15b18c4c27a941c51b5c13d646d18df706e04371234f80d440d5a06bb01ac9c6641ee90fd089ee8c7346d507cd81a6809f00b3a23692a564395446e103dd2a0e01f0e8ce756a08a8d10fd285d902ef08cb91a0e8dd6452d034f8153e86ee0298123982750114451f4b54954ad88ae82ea016140888114b1b1f8578a36891b51167f1b42146e04f819dd879c859d38d3827c0d3c082dc2f6919cc8fff02b9118bd192c0c9703260326819dc0cef03bc01de81e4c079407b581f641f9c07fa07ff03fe912cc04f82331a28b814fe05412346b1a888ceac6ae051b87a185c381fd90cd88dd646eba37691a7c06a006a301a780db806d18c8d0401454b040218ce28bcf03ab23abd0eb286f006f381bd8146e051a06fb81c081bcc070903d0a1f2568ba345e105f4676451b81e85170e05ca05c701fd90cd8851a06eb237690f928d3e06a301a780da2464703f922cf889ec1bea47bf22cb94cb519c4146e07a15831118b58b1c40210eac8eaf43aca1bc01bce06f6051b814680e040de6038481e856ad01f2613d632d6231a81a6819bc8dd646eba37691a7c06a006a301a780db806d12327918f58ca293bc8ca14637051f87a19db481e85170e07f663231191c0fe48b3e84770b2f67c90400459d0f7740fe48b2f055782d3d15d4841a3cd1463b49de463aa31b8ceec3d0c2cf86adcdc025a823b770fed0520231681e8516743c0165770b3e50b10ce64675c62b82e510f05a29c3ffc875007fc07fd81dd01dd4078e078f01ec41f4c0fa703f083fbc13d604f80200a3ffc19ac069a051d117e1151e04b121d723cf90e0c8e0e4707a1c21146e06f003790379c1bd43c8e06fb838dc1bcc0e2f08dd0d34831260fdf47bd22cd808a20455422202238105e84da47770ce747ff915c50a50054522eb83cf9146e3c8e08dd0d34831260fdf47bd22cd8817a384046fba1bc00e2a45dd07c72296814ae0d07426d01905b94cdfec86ea8cde48f12e68423be4a421ffe08f622d083e398b460fdf459b0e93070808df7437e237e90de006f206f38377c0e0c0e1a071d81c840e6c0750072381cc40e720e9607038389813ec04015704316a009288a5b049d02978093409064475823b8105e85a205cba1584876485ac582f914e8228011d0095285e102f01fc885978dc8982a427dc0a59167a6e44d8d68b04858a020023ffc09a0457f07efa2cbc67a43722031a8d8d50c94c3e2453b837391b9e883702ac034f80d400d7a036001b8069100d6f06bf025ed4b3c3ffc69a40fdf459b0e9307080991606fba37e96cbe06f006f3837bc0e422e0e4cb52266a2b6d12f10a9044be447b4566844f023ac120c85164219211a416ce2e5e1ffe04d02273a162889ca8fff05978cf486e44305407c7312511bce0dfa071701c680e38454922a6a26d909b489960228812f88758c47e1ffe451607bd211461c6c100517b6871143892389d0de006f206f50377c1bde074506f7038fc0e08453242608130062d806044417a15c011d6089e08650400628e114a1084a08eb044f0d09d0864883702b20aea820021005105e841804678d09d120c8428023a02ba9373a0aae0849040144cd020bd119e05054287090685ed31401098a099a04cd9141009b0a65143028b7f40c6a1e75032530f890bf0909606e722b998344100517b684c1026035ca85ed22f6d135e84d44306099450c2206350f3a8cf221f14a161216c0bdb542c226581bce09af426a21be01d1c196a4306023ac089c34080c090fff1a6903f7d166c384046fba1bf11bf486f003790379c1bbe0e3b039081d141bdc0731073f0389817b6c49404fb10c9917b6b05f22662183195b4100517b68ce7426c21351182e099a0417a98bc084885894232811a01a1c2ebe1ffe44bb1e7d44ba451bba1087ff83cf98878c48c07ff8134088720fdf45978cf486e4433d5182a03e3988d28536053703de96b6e449446f38383c09288495020022f690c6a1e7521f121929106e055806e72206d603805f8469f02638f1741be01d1c0bdb480ea65a9098208eb044f3c0287ff82cb867b63f365faa0e04814ee0a7a028d03e3988d2853607bd24895211e0dce46e7a34f80d4006c006d301b681b7e06e0037301bb80da806dc06df01b9088aab48805752d34518cca97e17b68c86054fa1c910e4c8e4e43780379c1bd40ddf039081d140e92101d4cb52c59d0982316c04758453c3154100117b48fff029b03de9244a8c7e0847837391b9e8d3e0350036980daa06e00373035f80af82b58550e810a00bf0b427441b01064804c3ffc69a40fdf459b102f470808df7437e237e91bf686f003790379c1bd40ddf06f781c180e2a0e6703a001d141c2c0e1f038c81cc41d3c0eb60703838981c9c0a9f61f23104587e8a34214d4217040928844621d782eb88816b4dd546f09b6220111035088c40de8806903745edb0ebc175c0604449da45a108cc046509891ab919cf040145eda339d111c29825a11105ec09d0a6514417a31bc0c32089e17b40d078200a2f6d08a2234214d4214e40928844621d782eb80bc40604449da120008ca1192105f0485583138c29a402d1903254100514b60a5721e82379c1bcc0dfe0703838981d1c2f8659da2b814171e040e046d41f18200a383c1c3624e6424a2178408a004a959482ca4811ce04e50417a377d677037ae0802af9e193b8bca460c40485424a2239c094a082f4222340a86f3837981c4c0e8e87550a5f5475024e82c4c2eb9c86c257c12b6125209e089c709a909af5a1a04d884b302ce886da436f1f318e51c1f740fe603c503d681f3e07f107ef03e780ee00a3a872f282a19cf04f821c6234ec4f96395321c7a379c1d1ce0d21bf40e0f4bd505363c11069a21c32146864e2100804f5c37483e2227ac65ac2dec459710df1146e0f3a54b6897a21bbcf23886ec0f3a5f5d0a5b486e6709a2374e0f62374e01e6fb4b7b2119e04661c0281dc1f30c3af8728e3c5a08028bdb42bf108e9145c0a7f02a0829dc86908415020b01170117408bb03c901e5409f00a37028d01df10f04c1f14381238190e0886f00379037a80e420745071f8389c86961f020c090bdb42608656426c4339d863a8927029281498149c0ed603d403e681f5c07da2191028dc0a34079a43e0a13e08664058a12f40ffa921b640be17b68ddf4378a37ad0de006f2037b01c441c7c0722074790c8c0c08899b1a1909afa00c8bdb869d813e06832872460368e4e85eda339d85e686000300818b818bc0c5f034083bbc0f2007d502fd02fe885f08d3b027c0fc280802b8405c1a8fb811bee86fc42e301bc00de40ddf072b0399c0e5207311c96a10386c260ac60ae68b0f851b814680f4084f81fdbc2a985eda339d854c8602060301938193c0650067f83bd81e4e07d805fb02fec0cf4067c2157a34ec856207a2428c81f2909f00401464310acd170c05c61c20237dd0df88dfa437801bc81bce0ddf038301c841cac0e6703a6038fc0e520e961c94019085c040639215da1038098005710283215143c648450214f04014417a2b1813340a27453701251088c538253aaa9ad209d05ca1f9829d5851b814680f4484f8205e902bc596a8b2e12f43ee0a143215381a76429f476d83efc0a3509560802c299210ea21ec087ce346146e3cba19ce8b9b02e703b9c1ebe0a37028d01e7968e8195845c383f9d37d4856505970cf6c15d4855a16feb28ba14123b9c1ebe0fbf791504016129a23d884c08414043d810f810fe081e0209013e008ac8df7437e237ed0de006f206f5039581cce0756039481cc41d0e232c4673a2e1c171c3e4045d382f181a0ec17d02b8b4358200a2f6d19ac051a212a90959097005fc05ff013e1e99509518ddc78987c3416292f4428dc1e5c0f3703b082d1809f027d21c202fb817498f6920802885b115d043a075f03b180ed2076c077301dd80ef20a3703b03087409f03ddd7dc1090e610da10e809180ebe076301da40ed80ee603bb01de413d6421f211181d81844c421d1f7021528152efcb60d3404f8210ebe75847b10881843af006843afba2843a3f357dd1054e1fe410088200b073c82f28415020b0116008b808ba0248012441e0e079203ca908011a5e0a9a080421d590de0070204f58f238840491ba0483077c9c17107c43be5075c0d3441f520fd107e0705c1df283ee077c60e841f188dd227ade47507cd13d6fcd609f009eb83e10a3f120d3c8e1e0281df1170e078c5197237591bae8dda469f01a801a8c06e40368828fc120c8e0743822379c1bd40dfa0713822b908a241150f0109eb20e9a1728780a1df209f005201a06b5e69af38e078200a209c0828087b021f021fc09240926075f81da81dde0ef6040f0104871a204f8022b237dd0df88dfa46fda1bc00de40de706f5039581cce074503ab01ca40e620e26075383a1c13d6419203b33066c834c069a0c49c1978673a14805f0cb3d405c30f901174e0bc60683a164982fa15c619ac069a1e47046e80ec2a32c451f82e1c81841dca19ce869a1e47106252374076151962a1d0171ce2ae19ce869a11962a1d01a0e8ba705eb2f9010bb80b8e03b92e0443b0c177818fe2c9e18dc097f139f09eb82e5069e46a3a34f80d480dd606e3a9418673b03f5173605ce05cf034181e340f5f03e903efc0ff20ff6067b0f2291a5e0548054b02a680a9c0d3b1e47101bc0bd2c12d48dd01e79170e0fe7583f08cb91bac8d3e209c237dd0df88dfa437801bc81bce0ddf071b039581cce0745038c83898827284511a1aa2c9d18ec06400647215c50c6209971a6b391da09707bc9ff5222b91bbe8deb422881bc00dec07bc438883a3c800ef042705c079e45c383f9d465c8dd646eba37691a7c06a006a301b900da2410b444f011440f78c11446f3837e87fd48ddf437801c447d8af0420800840146f303898105ebc10420c015683290206e115cb435437e237e90ac806f206f382bad0e620e96071302ab80b0cb05f809f40f1429083d3c1f2e07d503ec013e07e143fc8080408cb1780af03619cebf60469781520152c0a9a02a7034ec1a6e0d3a203d302d9149c0a4f078301ea01f340fae03ed02478791c11ba03cd2ff481edebff546efa1bc50de88deb437801bc81bd406f606fb81bf80e040711071f039dc1cde0e8f0457a1110817e8b8703e8b001c465c91537821048645a3401f83ab21d65313886f0037b037dc0e12e2127f904069203e0f2382374407f5fe082f6d19cea7cb1c20237dd0df88dfa437801bc81bce0ddf073381d300e620e96070381d248132862e062f0317c17f4fede08028bdb46430402117ec0bfb03150caa109b0c08d02432fb1c242c1005190c0bce02f290210105e889e04cb810c5ad141005190c044404bf0211de76c339d0f4407a01a0f0790079390088673b01311df60f0603c301e401e4e0d0743ab21bc01beee1020e828e874378037a81bbe0dfb7fd5040145eda339d0aa8055502ab03e680fc80fcf05fb8341d0eac8eae43aca1bc00de406f6039801d280e6807092027a1750178e049442280592864302c397136161a19cebfcd45270293c0f500f9a07d701f68123c3c8e1f822ff481edebff546efa1bc50de88deb437801bc81bd406f606fb81bf80e040711071f039dc1cde0e8f0457a111080020486600fa174468e885dc03e8a8cb91bac86ec469f01a884cf4f04217b685a1046d3001c802e0604426088ecc26c42f6917b6861102fc21b810dc28d3e0350037580d82232e03372781d0fa28cbb030c9e4385eda18140ab40ca606338ffb030242e1c0fa2a32e46eb2375d1bb48d3e035003518782086e40368bec59ff5237e97fd28de705c3838980fa2a32e583f3c9a9e29a25d8b0e4f1f8200c37e91bce0e07071301d24090a84864829a1005190c08cf021101f0509b0bc53032a018a919bc86050477037590fa28d3e782104510457237dd0de00e363c110ce75fe121f901f9e0d0743ab21d650de006f606fb81c24ae8cff011eced6d617b68ce75fd3218b818bc0c5f031802fe87f52b84046fba37e90de00de706ef81c181cac0e6707038b8210bca0b871c56392d83d02624c6e521efa17b68c861e470c9c420108bf605fd89f2c70808df7437e237e90de006f206f38377c0e0c0e56073381d300e520731074b0381c0e9232a843150131409b089761fc30e0b83d141005190c341f1fbca265c105ea62f0211025f8108e0486431c82f382c4c1001190c0642170422f380bca0b8707f728cb91bac8dd746ed234f80d400d46037001b980dc806d11f03a15900ad00594440dae0f9f02cfc857e6a3f53478301ea01f3404f8034d0f2382374079a451fbeff9fa80bda8200a2f6d7e68fd3a3daab3dd7e970bdb5fa3a1805f744351d546486a4031e1e768200a2f6d7dd0896f025c01ed80bf80bfe1af12379c1c4c07490643013e03cae84d64290062a834d38159e02bd9782aa815580fc80fcf7e4f0ea746f383a19ac94ddcc228c8446194304948457a6281c464e3006ee63598024a21140177c164a08028bdb466b01a687e063f051f880fc350aaa055603c301f901f9e0826079ba728513dce2b6780a07a0027c3e499f7423bec705c3cba0e828e874378037a81bf6e91e1e0c382e0f3508f61f7c21ea01f34fbee6832872443932d1bc7274100509f00a3f7965040145eda339d7dce86000300818b818bc0c5f02fd02fe87dd08b8e05c3813e0147ef59a09f0fb8209f03e751f6d23f3c7180114b119d100d9aa4ae101546885d406fba2ef887bcfb1808028bdb4643041391bce0de60703838980e922d3f45fb02fec0c540a3f1b12226bd09b08486442fb2b783db37df8200232980ab40c670304a2bad12f479a27d5e3eba43f52fab47ef4facc0f3887ce03f6078dc171c0b877d593d971c4e0d3480fe2f9e20f128f165ecbb4d29f3c01db80f100fdb07ab83edc0fd287e8434d0c1f8465c8dd646eba34f80d4006e00372013e04fa427cb1938828fc7d1c86050633015702b7089761e298994426c4fa2908a207ba484b249f8200a22b971a80df7437e22bec0de006f20383039581cce0eb61ecd82c9d75f08c7602070a395f30cf65c09f0069a1f248f9287cc634d21e21a3ee81fcc05ca05c381fb9465c8dd6469f028fc4fa427cb1e18af1b5e084ce89165e3b7e08028ce746430a645322c06790417a2278115c8df74378037bc0e0c0e5f073381d3009288afb05df0239c164e91921d891f6c9a690f5a8200a2f6d7c7c84b802fe02ff81e5c85ca051fbd3285edae3145874100108028bda45eda339d190c3dfc430101de41e4e0bf605fd819e80f4485ca05c3828fc1fdcb84053e58f238465cb07e06fba1bf11bf48dd646ed21bc00de40de7069f035181bbe0e56073381cc41d2c0749195421b800dcc06d103150131409b0be074567815a00bf0881b420c020bd4cf209971eff0aeb42ad3cff85ed21060156c0ac60575a1625159e06310adc05f88200a2f6d7b5285ca05c38f7750aa8055502ab02fdc0bfc07de451f88cb9797e8dd64228811401a7c07b943600f790115eba1b3a950c860223012510e0c86f003a4018a8f03c2f6d7080a7d21938837dd0df88dfb437801bc81bd40ddf038301c541cac0e6703a283ae81bdc0e16038c8391c0e620eb607270eeb47b760bd65e4b82ef80c08849442230f67d090499ca17b68ce745e302e9c0ba83bc90683a1251136c053a0a06246643ed8848102400181108883d9d153f0f371ce40e9307080a7d206fba1bc00e0c384a1df60b9a82ea0e35849dc45a83568297e19ce85de05df0e32c683c10017b148806020301d81170e0771434d08cb91bb48d4603540134021c4f5f90b940b8603d003cdc0f44079e079701df00f343c43427c3bec9e0681a6808028bdb4673af5547a8086000300818b818bc0c5f034081a080f2405fa05fd01e81171c0b87027c0e014147e07f15c20237dd0df88dfa437801bc81bce0ddf072b0399c0e5232a85c96a1038113c043105633cbf82002243917b48459022d022dc1dee8b87078ba8cb91bac8dd7469f01a801b7406e0036e0c6cc636c85f8457318ba8200a2f6d7a6284b8077f01ea01ebe05fc05ff03cb909f03805051f83d692ba4caa217b68ce746430f3b10c040cff034001e5417ec0bfb033d01e89170e0fee5197237591bae84f81c02828fc1a7c06a0167129f2c1fcc86e0037301b9015ce05741c20237dd0df88dfa437801bc81bce0ddf072b0399c0e620e9603a48caa10c5404c5026c225d879fe8c672b71040145ed232180bf086600617231d8212c0f7f42288265c4c5e05710417a165112fc084705e3018e42c4c100108028bda45edaf2e90aa8055502ab03c3c1f340fbf020882fdc0bfc0f3745c38f2380fbc9ed5183f08cb91bac84f81c02828fc1a7c2ce247dd21b800dcc0ae71e5fa11440f72a67902fc242580cc00c2e442781318684e88360e4a09d847c3422b9686ab92646fba2ef951741005795e878403cd213e0700a0a3f07cfad0650e48bc821c9d04015e47a11701174077c45c381e3160fc04f8051f824191c0e870446f3837a81bf40e270457211440f00a32e46eb234f84cf2f04219ce8bd642ef02ef81a0e849442230e359c86cf22de46cf181e3dce51c1fbcf1f278f884014673a2e6c0b9c0bd6427c01d051d0e86f006f50377c1bf608ae51b488af827c3c7885ed2351d277a79de0b1427d213e58c9c478888b8e1e212181478d83c6d1ca3bc31865327e585edae1011bee86fc437801bc80e0c0745070b03a781d6c3c5a0c090bda434f234f81bac0cde430312e882ad0329819bc8dd7435001b9078a40a3f22d10ce744bb056e10c620d1a0683a2e9c17ac8bbe024a2111850e49ab84282065c9cff8e51c79d42e38170e3c301e07a3759786e8d3e0b3fa2cbc0fdc8a3f78210dd6469f01a783daa3c314597b4c9851fb7919e0c8f0b11a7c0dd6781f040045ed21a780d7006e0037307b540bf0ad00542a8f07115ce065e0533030b9109e263e19cea8551e092e938673af03d1bac8d3e0370042586efa85d9068d29a093e30bda866f21950df541e6569968b87069f01a680fa086e0134931778673223d80cecf0063642181208008bda5dee2259c096804b5025b01df81e9c07a907af01ec80f680f6a07ab213e077ba8b861df283d1977d68520728d07ac4597818d4485a8a7e0a3320c5822881480115ca7cb06fba1bc01bbe074570d1069a69c10ce646758100176f88816075f03b180ed2076c077301dd80ef0077919d121db9165e0edf427c01a69de3c339d178ce1464fa432711d260e1011bee86fc46fd21bc00de40de7038301c541c6c0e56073381d141d740e16039481cc41d6c0ea709f92eeb90b8cee8a7484e1de08028450044f0e0f80928882f42ea0e35812768846091e0bd68673a1144772e8bc605d3817501a0e8494429d0466422ea51ce08028bdb4673a2f590bbc0bbe0683a125114bc0446049dae4340c0886401dc301625108c2b1a17b68ce74687831bc09b4390f44f3218681876054619bf0bda5db2217d81e4c3b691fb504005c230edb81036847002b4016c91b74b90b1b770462055b02d3d655a95f41b6f0400448721a685f7693bc70550cd61d0d03ed80f1007ce03f501fb01fb60f5703c483edc0d3404f81cf701fa108028bdb53e909f2c64e23adc45e30eb8075ea082f420c0ec9d0de00df7071f022bd115c84400210020fc08a004511c5fa1ee90c6a1ed6141c03e1d0a3c04d4426c245a04ca28c1603028283d0a108a1e0294029684c0c8c760bf52323912f6ae3f1b9f0bdb4673a32180e0c0e56072f8399c0e980afb1d8021700761e32d442c9230dc0b683b1114c8a125128188679029c06428673a1754e08c114008a2049443dd224d812742059541c01bf11f0e86f2028f013001c7e2eda3ce53af8422801251174c205945cd237e91bce39ee17b6b2d45c1905928200a339d113c08ae46fba37e90de00de7072f8399c65a88e7b057d8164915be043005cd21748174c0d07434a940c86efa64590de0049c24770ce745eb217700bbc0bbe0683aeaec75a007ba541c03e1d0a3cea2a08028bdb4228822b91bee86fc437801bc81bbe0706072f8399c0e8a0eb60417a125115f629ab024a818110c0aa2060802840e020c0eaa908a208ae46fba1bf11bf486f003790379c0e0c1b9d070b039ec50c412520800b8bf43dd27c485070081b47c3a1098109e051e02600339d0b1427d213e58c9c417ac84d848b4017700bbc0bbe1328a1fa51a0e8605052d018f83ce4a82702980985c3374e9e074fc08af445729f48113c045005eb26e750bb8e1da0b2c29526c6b0dfa46fda379c1bd40e7b0743aa368673a32180b8007e953e909f2c64e20bd642ec81778177c0d07465b0296874b608ae46fba1bf10de006f2038a81d140e320e96075b026d868c2068c582f863a8200a1128113c082f4f392377d322c9eec0f27214c00de00495182f81d280eb473ea1cf48e7b43780379c1bf408ae4457a1110088c2984080305d11c530100517b68ce75c2029f4864e20df7437e22f590de006f205df017780e0c0715071b01d141c2c0731075b0341d09288a5e022306ae15426b90d046b016a418de06044417a579d09b40640044f0267827947b3c6fbce84c742a3a1143d501f31d06c3bec1e0ce8360f200fc6034d0e0b923749f12734f39d44433810d873ca39f742a803c381f7c07e6034d013e06a3e8b2f1cf707dc9c20237dd1bf486f006f381c181cf639c870ef0400440da1a791a8e8d3e0352037581b8e069873d3384046fd2379c1cf6396c73ab0bda4f8904ef4714e337a0800840c022c01e181e340f27027c0e0140f14b9da1cb60f1785ad8e1011bf48de7073d8e7205cd4d348733eb9641c57215401e1c0fbe03f301a6831261e8d1ccea174417b68ce753e909f2c64e2384045eb237dd0df88bbe02ef01bc00de40d07438301d141c2c0e1f039883ad809288a5e022306ae15426b90d046b0235c18de06044262028e88b441a79277a0d3e09482375819bc8bda42f712fb83ee01e29c5741001121c8bda46732e2b90aa205520575a1a686a3e8d9e436821b45165c0b2f0c53834f80d440d4603ee21ac00d800d9706af0376823c4066e466f223fd11fc86510230024691a340535068d812784ba684a00647214a00c6209bb0a7502768092884f803dc21119c32c9f48708085dc06fba2f590de005d40383384782002243917b4840c022c811680d3031db46ad2357d23ca0d3e035201b801bb6462a08a2053672350ddf46f5a64590de006f606fb81c901d4c0e8f0457ae41c126e2a7e165ed33a0802a7cb13e90c9c470808df7437e237e91bf686f003790379c1bd40ddf06ff81c181c760721073381d141d740e16072383a9c1c9ce4020802882f42b887e25178c1646132c0536144f045646fba1bf10de006f2073381cc40b248bc6161d0715071b37f384cd860484cb028990e428722472321bc00de40de706fb81c580e38e2420e2a0e365fd7118e031b0589869f01a801ab406b16ec10bdb483b0b7a55382851004cd8b6a066fce3f871fa20be1334b7a608028bdb4673a1038088838eb054fae36171ac047a422802ef817ac8ba70683a46640c08916c5383040145eda339d14dc0a6f024a211e81a0e85d40d5c211a8108c09f60a702343c0c6c060446670be8466fc2a7d281885d4024d1ab88a8a0e5f827c0148195dc15382010b41e08ad043115ed07450c0911e269d10494424aa8819a1aa37dd15f686f01cbf0ac6460d85889c5f28d98253049482901eb9822310d98c4987ba8398a42682f6427b921b411882c0238b405ed23379194c15f20bf106e04371234f80d440d5a035915f0834c382e8228b89a844f0b278683a2e9c0b10b88d161d12fb0bf10ddf46f321bc01bce0df7038501cc00e820e0f0757b8039a690f9f844706399c492d7896b30388146f3816490e020bbe3ca305ec519d3599822b213c1111c136a0c6c2b1a0bd895e043a0a3a1d0de00dea0383037ec115c88af444d923a83a0a3a1d0de00dea0383037ec08ac8446024a214e0a064e1285cd41bc01cf42e6a0800890e442b811b809a4891a4f290d768417a40d06fbc37981c4c0e8e14e0a41d8686826be19ce8451022b237dd1bf48dfb43780379c1bd40706072b0399c0eac0eba073d83a1c46588b9a42ee02f590ba80ba7024a2341d0a70119908ba940c82ee02f590ba815e20929069e4350a34f80d440d5a035937608457a22b9113c98be706e8b2f1a0dad339150e0542630f07f0034c383185c31087883b0cad94e0c30dc2b8ce0140f140edf020022439703a0cde46eb2376d2c028d3e03520118808c0069e03580357c1036891a48f11e42820022439194c129049de857c923be127f273d0b2e1c09363599ff88fe859729e69197237591bb69601469f01a900d3c06b006af8cffc9ce4dfec6b1895fa165e33a2699d0bd645df01251088c04564d5c22c7c0b5273ee1bac8ddb51d9234f80d480956034f0357d4724136827841c08243437dd20d0df761cbc86f60e2905d269d90a3f1a3d022bd115c8450044f06e750de007021b122121941d68499322d04015bc20bdb9aa4aa8d1174c422208008bda47ff8195019bc8dd646eba1bb11a7c06a00351036fc0dc006dc06cb81ba06f6c855002a882a9c1db40f0e03d501f301f7c07e047e301f980fb88b4f44b302cbc09f008c607db2de0c79b43ffc09f03781078b03d680ee00fdf47dd03f981fbc0f9f03f8825986f0a8a3f1bc181fa1165c25f313e589f4820103791448722f691ffe0534031f032390a520c6702a2217e15d26865e049f8993c5dbc3dd908a228fa4457237dd0de00706143c02f59177c0494452f2b50851d28fb825c192282e4b723831f2827831a8323950aa855c316905345d270fff182122dd862dc87ae03ef01e300ee437530fe90709519d21bd80eb240221ffe33a21bb1adda160848b76059b87f49b1aadc8816740fff059b0fdf87ff8dd7c6c2a1fd223c4c6066eb8375b5b0a878c9b0a87729ba4259fc6c6ab04245bb0c5b90f5c07de07f583f9c1fdc07d10259013e1b91c2a6820109c264242aa6883ab4dd196c2a1f7a6e88b6150f5d37395ba022dd809ec3dde6c6a8dd64376234f80d4406e00374359084b337328673a383c1d0c108245cd817382f44339d6e508526052781f451edeb07e0324a31d808a27e326c2cdc6a08028af7457b215796ac428fdaf442f691bac86ec469f01a880dc006e819e506499b8b8dc596c2a3fae6c2a3f9e20b68de706f30396c6de430421b1aa37590dd88dda469f01a881a8c069e037001ba00da2064a5938840205a7e34286df936a1546f890d96c28a66e0fd0878a07bb21fb93cc0a13008dd040201e748a3f661b36ec1b76840206d7e36150fdd21306dbd057e196b0db900c948c66168022df86dbac5ba0dd0b07e035101bb06c7a36dd1e7736151eef352454ac8416d147c0de706ff0381c08028ce75aa4aa8d1177c05de0683a175409288706437801be41bee29b90457222bd0b200449421085788200a2f6d15eeb1a515ed057e1b5a36bc82c285ec9b4f213e019ce8525029301e69147e10e969dd35b11b552377d6adc86f006fb8d8f52cfe0f6f427b1cab9b4f2d8f52cfe0f6f5ab3a13d80e8a86f006fba436921b296d55352452e13d604f80673ad8cd0d020ffe1b41228b86d2684b2051b87a0851b814680f4087c84817a379c1bf40e0f0200ac155115c844602220125108e8089b081b0485827c02f6d19ceb633462b018b818bc0c5f031801a040f640fc604b3028e80d34d9ca5ae2d93e6c8e07a05b2a01ef92cfe366346efa37990de00de706fb81c081c1e08af5a2ea62f9b2f8d8401fd68b766c6b040143812381d0de00de70383037e8115e88ae422301110805ca1611bce0de607038d839b05410051bcc0e26072d826bd15ec8af74218ae819b20a37991bce363d4b3f8a1603df4d8f12cfed8f6115c885e105f0b7e6c6b07be521b2a37c1bee86f00383038d9b0143379194cb40219ceb62845cd817386c5635b142f4a2a69af1c2a780a9835e30bd1362542a60d6e48414d86c5edc12c8147e12160e0487044378037a81bbe0745039735679af12d7251bce0626031418b587f72c1f9afb417502f64ca1c200c2f5d129c7c46090ab5f0090d048542432d7c060fc3fae6bf487024703a1bc01bce0706071b03a186bf605ec45eba1750092884a804a789e682a422ed8242a12196be00feb45bb032f80cdc8dd6469f01b81ac84100508ec2dc94417a1c190abc083f65a305dc603b358065af0de7074303abc20108cb269e03a1a1d5ed6ea08028bdb439621cb91cbc86f006f501bd81bbe0745038201c50105e8485442f8b8b04d7c100517b68af6457ba2b680ad80abb194c082f9abbad5b8201087564757a1bc01bce072c0747356482bc21cb11cb686f006f381d582010d5560e0cb57c1c1f06b25ad0108e8673a1ea01ebe07b65c010ce745cd817381ebe07f907fb03f790bd48b3b03a0a3a190de00de706ef81d15ad0c19082ca4396dab3c46754a3c377d1bcc86f006f381d041c1e421a21082f5e1cce8734437801bc80e820eae465905ec42ea29d385ed219250c948c773cff06e043712371d1a7c06a20352035680d640d4768190f36462334ed854d01538201087564757a1bc01bce072c69dd0bba05ddb2cb859d8c65c6aaab56e06f38396dab24339d0d380d361a0f0de64b1d2379c1c1e0eaf18df10c5851f328885edab8b1ab2445542a24100517b68af7457b22aec0abc31b70c090de64b1d2379c177c0e0f1a762b7c824a4d51c3ee4383c1d0c0eaf196a90c5827c0d52123c486b0469f0369c658c8b9f059d2ae09a9b8f36827c0d48c1e6c84d01a9ba16e40b9205ca05c382e381f6c8fbb434d031184e082137699b04015a9303ed96a4eaf8659eb0be0864ee0de70242a12191bf40e7f07430b71c5bb8be96188cd492167e32a9613b32d7661b351d07db21a680b7c0a370623315682b902cfc0d340a3705bf09f486a280bd742ee351382e103eed0c6a34f146238d42d1a7c06a6021cb4fb8487233990d600dba065f02d7d0bb20bb6068f82f591234864845cf8110408c00a5662bf0ce646ad0369c1b9c0dd6047facb190c908b47068d8cdb8ff8864a86f38396c65f88eb20b923eda3c6a339e655443d60964c6c61c1ed07662e604d244d32100111fc88ff442b820e840dc100117b484b44af304be22bf34d8451b81e595db08c8a465625790f2d040145edad18068d220be13d6794e17b4856614b4a132826834c9859d1bea8f1f100886b581b292f341001121cb489422c0116408b408b6045b83afc1df60f0603c303c680f200f270403820380910349d434c0259809f009eb05ed2cf485b3285ee0633015600c948aea46e721ba11a7c06a206cd01b800dd80a370337232f852820ad652ccb3e3877ba12c8147e0bda592f22e1c0d343455078ba2abc15dc8aea421c22b3c0d4c8d4e469f01a800dc006dc68ad347d6841040042ac015643d1890961a13a2638084c276e08008aea5a3e2e96834c344c820c810a1a13c37dd1bf486f006f381c181c0ecb62171c05e943a0a3a191d0e86f006f3837a81bbe0e0706fda0ed84cb81138652c89af461789e786e722be91a7c369a14ae90aa12fc088709d304c0203b04014457a22b91136085b024a21264483462e82fc4cf4914fecfda1a7605ca17c32be0864ee2f9e1a0b33f98557827ac0c6a33d519e90192915d48dce46e7a1ba11a7c06a00351036980db40dbf037001bb80da806dc06df01b900dd8a9522c24164a0802b2af17b70618144f0bdb4643012f8139c86385a12230680e2490995c050c665a010400421c27a6840dc321860be18e212fc088709cd09eb67f90b8e65b1183a1bef0e86659f05dc16dd0aaf19fa8aee8673a14940a4c2a7e19ce8b9b02e703d7c1f7e07f907fb017a91d0c8de75f0d08fe5a0308ff8453a436d7c3418642194265992fc1001121c88bf0230934e97c32be7864eecfea0800890e42381309834c0cf499f24be081bce0e7f074333e999e38bda8200224391b3c86d1469f035180d3c06b006af023f911fe9e74269f040159eb0c188090aadc763730aaf15dd33e0077ba28dd8d0cc979170e33ba1e2f2f5b0f6ab3da863daa21820022bb90aec8ab73c0105ca5e532c105f4d05c6083b32c885ed236790da0aa21469f01a880dc006e80325231994f4415602fc436790da086d1469f01a881a8c06e00374037680cdc865e192e85f89831316385578159457541bc00dec07110747a9c18200a37981c4c0e8e0417a25f94e0c100567168539054fa296c0928889f05df012a5114eb292027211778200224391ffe040902050205808740876043b810f010f4048c075f03b180ed2076c077301dd10eec07790403027ad9c2c10e447fc339d1a0ea4e64297014e0656a125209a00966034d0cc4c663685b919b901db90b9205c203b021dc5146e1ff10b0a8192518ec107012ee0765851d0cb585bd88b8603b8ac9c4167427cb13e90cce51b9c8dcf4374234f80d4006a20370035bc1afc06d403680cd4066a690af076fa13815086097603b2aa7053c9ea16209c284e04294897b85ed218c418ce05f845678a8c415d48edf45570cd1450861d9619ce84511998a22b90c8206fc4683a1bc8174e073105eb22c782c3419290c928631063b0ccc40eca8c670f3a909685eda1144115c8df7437e2b7880de006f2038a838d80e8a0eb6031a813681dbe89e6427921514099829a8430221958a70ccc1d0ae43315451f81d8116fecb82661833110ec104f619368765827c0335864e2100818313158827c0cb5866100b7f596b04f8657532fb0edd0a9a02a7040210eac8eaf43780379c0e5823ac459b8cbbc5edc2f6d65d88a9a02a7040210eac8eaf43780379c0e5823ac4b0a8c7a50c50061015ef04f80b0a8b6f11bce32de19700cb654758b1e9447b028dc0982cb6a145c2e8a4b3132db451f82df83b042df996cca3ec7674cb5c3b04c9c02434c189844cc9c48044c6f85ebc397c1cce0afb164f06f003980b0f859d02f5d0bbc0bbe195504948338acb14339419c5658219ca0c6a2c1a17b68ce74332019998b842f6d19ce8658065701811198e341e20b8be1a5f0c8de720bb0b3f1f6f0422105f316c135f04014222b2b2846309ff9719a229d12fc8d0e132e04cc62d10b4f447fa8cb436e48c30673ca6a4e13432181c4c07493b4d0e0f038e012510a70089f13cd0ea643aaa1bc00dec0ddf038301c156ef4bf8c804437ad3740181217b68e2607470a0e426a4b788110e229e5bc4229e0d60b267469f03199188431ed7cfc41c12c04c9ae5c14121a10b6a75a177c04500c64241f411ce04864200a2ce817ae963a0743a20bd1bd4083f06fd845483832383d0de00de7038883a9993742ce92f9ca744119c12521d1cbc8220e096025087040045ed212d4096c831617b486b04359234f80d440dce037129e185330a17829b0a2684f5b25785ed233990cdc8cde43030346c32342f6917b68ce6591003bdd0d30322142a4015382010ad9943ab23ab91d5e875842f701814146e06f003790379c1bd415ef033a01c441c6e0e8e07178181109a00bdb48b4225d84b340781425f0c59d09b40c2f03130186818ce04f103c4219292c1c961c477fa373929ae063e069f01ae00994973e6400c80617b48bdb5901a34bc0a9c100856cca1d591d5eafe302f7018140de00de7078ba1c080e220de607470b60c090c8604465f057bc20c8066e44d7ab3d40c4c1e226400069a027c2d9983028c764167431f546f38c7a40f10869a167cab60c146e3bde1c1e0e8607578431517ae8b9f18df01e2918cc055c02d32790436e4100517b68de607130396c1d1c06044f8b2189815ec8ade030f020bd108e26ba11f4854008fd059518e383bdd63a40788434d028dd8e7c2cbc0f1484f85a7f0bdb58dfa379c1cb60e8e030227c59155cc686637a0788434d0c6fd1bce0e5b16c18c6758d0c13e16de4c634673c2cbc0f1484f81831310d824a2239c417c2b78417c33990b64868e0b610660056785b28f6707b10633e84864242a379c1c1e0e860862a2f5d126c094e09290adb02b7018110ac020be194c318a19bd0e8e0753b18085eda2ab80ab81f1603c52181119ce8745474721bc01bce0741070783abc218a8bd742ea02e9c218c125222a862ea0c0885605ab10ce6433c03bac1e3e18be4f2811e288dd9e8285edac5e05b748672457b22bdd18740c1e0c091e8617b70bda4337233790cc047b608008866021a881b830221958683c2dd816fc3cee08028bdb44cd826685bdc181217b684c002608be2c3024c22462b08595184d90f58487237391b9e8d3e035001ac01acc71b20d340b466297040045ed233990aa2055207db22ba9544286d146a303768954c100117b48ce658578c4b10bec0bee064b819301934077807ed2bec80cd88dd646eba37691a7c06a006a301a780db806d1188681fc9155e0b4f457522bb90850041a1037040045ed2c3c4624084b4025a812d812dc076203d30203c408e8cae13d6c472200e1352109c084f0a19040045ed2c400620a30421887215440aa40fb647dda2ba90da28d4606ed232e988422cf821eaa9fd4e132452d6f5cb2d41fae2e385a012d4e587fa1bc00e0408ee090b2fb161f90706070d0c2fc24a42ce821eaa9fd4e132379c08bc0de607038b8f941d695135c1d0a7f028d0c3b061c6b0eb0f8122ba60cd102f46f38383c0e4c0e7f087aa125114dcc30e08008bda5868215440aa40fb643e122dec205e902805752379c54428e0f063b0125114dc30920f8c07b8985a2379c1c1e0e1b0393039fc21ea8494585f8c108596a0a6e07c3a2a7d14b42e2942cd3063847502eec090a8702437801cd81cec05a105b722c6c14dc12a61c0e04855858223b98214b2d5715c1001121c881702060116408b408b7078f83c98100e080e024501e2116f6309e453f8b3fd69dc27ad67cc2cfc5b789c2654fea379c1bcc0e071075aa67c1bee9f2921ef0996026a241651bce0e2e038e01c9809e2916d153f0b37087aa379c1bcc0e0703950396c090c8485583e8c1cd83942dd8ff8c100508d029d10417a12510860070642bc21bc00b54a35e4674b8220802aded0200a2f6d105e8430605718be47c7ac08c0ca851fa1a7c06e6185d076203d301a69829cb6f4673c246c092a069a60b90bdb43050183826c4339d608c849a052f012190e0486f047df059e115f051a5d09040045ed212d0096a04b604b703be8101e84021eb607e943e801fd81e2eb7b25f44b02018112c0fc60800b7b0fd305bc3e273036449b012190e048e0743780379c0eac0726605f0b37170e817b1153e8741437801d5981742a7d604804864232b028857b215e1182e2b1e19ce905345378379d716c2cdd712c2dd87f543ffc16ec1fd25f5e2fe304773019856b85b6848725969112c246a19ce84854381238191c0e8704437801bc81bce0dea039b039d81bdc0eb6039303a181c4e072e054fabfe95ffa2ffb4673a19e40d2c2de845b7a2e982d0c339d1a4e2f981a0f0fff17d82bfd015ae05b845a305a18673a349c1a0eafde42328bf9815ae0bdb57f52fc6826d04f285eda15800848860c0af5040142100144026a41d595b6e86f0023b01c08242c100517b688ee0242a1c091c0c8704437801bc81bd40ddf06f781cd81cec07390397020bd0adc2fc505b721685119c05d617de819a430242f6d0cd205100302210c90b1c0578460b8af688c7019645ad42f6919cc8c9703260cda8487233990a440a47140b07c085bd8fda85bd8f9b85bd8fd683a2a3a391d1e86f006f381bd80e040e0f06f5adde8f520bda8200a20bd5b4ebdf65f08bc620c341456166e3f6a0bb4b8461bbe8deb437801bd80e220ea65ef105d53c89090e4358036681b7406ee048d214c8176c069145b3231ec2b5415c10db410050de80e270417a13384d7c38981d1cbd725eee0a9f439221c990de00de703a2af5d86efa37ad0de006f6038883a3d790410055e5484650233024d8119c049917b2a1d151d1e86f0037b037dc0e040deb5ec50ce7434b01a542ca4bd315eb48cce5ec1082f489a08a7883b010055ea419c61c4c0ea75e410c7b54650bdb4302219585ea610a603462b98475bc10051d4c8755437801bd81bbe070520a12f2d4200a2f6d19ce8d27179b217e45c2c8de706fd0229d5e720485442d820bd1bbe86f003a703a994ae41c155e3486f60eab040156b0ab7605ba20de70242a20bd1bf4085b114f0ce74683ab984757c12190e0487044382a1bc01bd406f603a28389c0eaa0bdb483b0b5180ce289af461d86048673a349c84e4100108028bda45eda3ffc5cfa04864381238191c0e8704437801bc81bce0dea06ef81d140eac0e16071f83ad81bf40726071382a7d5d9a8a7f053d0146840b20ff707fd01dd00f1c07b003f003e390a6c0f7a575c879d45db489760260813000c08882f43088266c084a05f844d7a596918ce0626032523f591b9eac1f4350010641afc138a09a88a1a0a0b040045ed212d0096a04b604b701d881df407a604078898d0804100117b48fff1760212d0096a04b604b701d881df407a603d82203d195c3ffc5d3c0ff707fd01f8013d62eb842caae808673a3ffc5d1e0f8e45378341d5a0095ef1753214d8175c068807bd23f7d0a108ca60633025d8cd543ffc1276a4f04220034f81b4c2e9d02230fdf859d2e2582002243918cc2e96443d02be953cc46260c948b074b058dcf85ed21b800ddc137d0bf10fff07fb83fe80fc009eb174221bb10d4406e803252319d680433790cdc8ca75bfb055e105f08af445722278dcec3ffc08bc04650233012645c680ff707fd01ec00fc00f8e428d0195019bc8dd646eba1bb11a7c06a0035101b800db80dbe03740b9810b2a08af46fd2379c829c3ffc5cb289eb0325257bc20e40c663ccf0bda42fc227ad59ec2f6919cc8fff064b8326819360cea066f2375d0dd886a00351036380db80dbe0374027f9169e8b4e453d8174115fe05820c9506a01adf090e467321488148e07c0432a2819967101fa50fd09ff121f50b3a53530dfa038d01c98114e84e644ef0a9f96f90d0783141881828d040bc7c3c339d1d0c0eaf086305ea8673a1c091c0e907d43780379c0d2c0756461707264727a379c0dec0e0703a229c085638578870383a7c1d4e0486570586708324a1a453c1a373a1bbe07061005049484670cba90050119824a41219090aadca20a7040154e0a41d94edc12f814ae141a1a0ea8fd0ead052c3c790bda4673219780bf086e0469f037381a3619261bce072607579aba82ea82cdc862c295c097c1416098420be08448eb20ae4b38a1bce0de641d71076135f0ce7439303a181d5e0a9f486805ea86fbaa6090de0074520ed048656e48485842d8239c09288499114f0bdb438121c150de006f603a281d556af42f6d1bbe8deb437801bd81d4c0e8f5abd04745b530401423b2dab8673a1219090a8468023281251094c094e054fa17a91a2e1762167e416e0b3c82861d4e2d61431206718200a1d591d5e875943780379c0dec070206f301c24090c84854417a23a808ca1252183e181208028ea643aa21d550de00dea037b0377c0e8a0e270382820bd53828422090d0400448723ffc08b408b7077d83c680f1c879007938201c101c048a169d81e215b102d015b0b05c9077ba28dd6804b6015b0240220a34102f0f030b374be70bda56ad019251b9c86e8469f01a881b7406e00376017e10cbc2d70077ba28dc3374379c82742cdc5a9e840142d9216c50ac805d905eba41f41d0c848646f38396c20a688460af10bdb474703a9c0c088671460b06708378074586732346d6abc2b68417c2f6953d08ce64370a1a801b760d1f02d8ad42878ba17716a641bc0381496400bb818c8423b023a843d0125217b6a9c1483b0307c33943c5d0bb8a8d2218e17aa52b227d246590a77029e293d96808b47d54028a77051b828d85a6286ec435101ba14f04b48119ae0c771510819251b9c86e8469f01a881b7e06ee06a781a455a428fff0567a597821c0576832f066c85ed233990bf086e04370a34f80d400d9e06e7037581b760649542aa28dc1deea9f746732335c18f60d1f02d883c5d214405dc05c3823b815d498c84557816683c5428b85402b32618ce064a46e7a1a800db8055a31752ce41664a57bc23128ce646eb21bb11bb4a9e6069f01a881a8c0d9a06dd01ba00da2064945752347c1a3605b115ad0bda42f72a0185ed2339d596a85250293029380f500f9a03eb03eb80fb40a9f434d01c910e4c86f006f381c840e8a0e2616640b32d0bdcb2fa59928c6731732a0017b50bdb451b814685974079a43e0a181132d4899b04758a2685eda18440c08aa01451b814680f3487c14c4f996a82002243917b4ac50443b021dc0878087a076301db01dd6077603bc82018080c069a1643217b85930aa01453d028dc146c051a021c235390d400d6f06bf2c7885ed231dc544206494577215d90dd08aaf02b3018500d440edf459d01bb04be627d203372b14d19642f6958ea2c7702fc21b811a7c0d6e035f037380c92a855453d028d80a34097b137d2a2802ad160e85ed2b1780c948dce4374234f80d440d9a036a81b801a9e06d00376017e158aa0ce64af7819b915d48d1b065f01a38162e2b5a18ce0bda42fc21b811a7c06a606e70192550aa8a37051b0438851b814684bd01d8208028bdb55cba15500aaa0fc703f203f3c08220bf702ff01a6857f02c191610ab03116742c2f08dd07b541e6e8c6705ed217e10dc08d3e06e70192518ec2c31428c285592ee09eec3dcc100117b4869e469fa351d3fbc8d3e035001a9008500dd606cd8371c53ec17e2583e863155690bda4325258391b9c8d3e0370115885ed217b858262c14151d2a2c8318aab3959e83e19581e8c77546511ba079ba2ce8e4a4a8e80c948dce46e7a1ba11a7c06a00351036980db40dbf037001b980ddc06d4036e036f80dc806d003762a5f94f30af850c78056615108a8c80c92857646e72373d560a0d3e0350036980db40dbf037001b980ddc06d4036e036f80dc8a97e574aabc20fef0af2c0c948dce46e7a1ba11a7c06a00351036980db40dbf037001b980ddc06d4036e036f80dc806d054bf0c7b15108192556b08aea46e722bf81a7c0da60af9040045ed22b98159c0565063d8a88454640649440da37391b9e841a069f01a801b4c06da06df81b800dcc06ee036a01b701b7c06e402d0017e154be8606169f0c7b020022f6954422a320324a2bb90aec8dce4567034f8103686e0055b85f885ed2339956868c56062b818b018b40c5b07b301ff80be40c8f434d037391b9e86e8469f01a800d44069e06ab01ae00d8006c40364036681afc0d77036801bb04e140f8f427c8ad8015dc857655b10100116742b5355b30adad10ac085a09d90400440da4fd9083c1031099505180fd7814c4216a2b5a08008ace2b7b04004f6a8ad5556b08428040da1064106c138208008aea441ba9f1859d0ad3c1ef6a8fa452d014d94b14100156900aea441b8206d084c084f09d90400421402b5927ec9faf0995069a153ba18c45568aafa5582ab3c828d2a019591a1001211e0c7a1510819251b9c8d3e06df81b980ddc065e029a01a4556540aea4617220dd2d7c243917b48fff030b02b3c3c5c8947176f0c7715108a8c80c928dce46e7a1ba11a7c06a00351035e80dcc0d7e0376013645614840045ed210a00c28081b433721064106c0a7a137d04004575220dc1036884f54ab040042b3018f054420649457523739106e0d3e14f8a369884dc100117b4aae115108a8c80c928dce46e7a1ba11a7c06a0035101b680dc006dc0376017e1181c06060575219b108502a3b040da10685a7c319d56fc9f482f64100117b485f8437021b850dc48dc7469f01a800d4406a4035f036781bac06b406dd81ac81af60d4708dd0ab090850081b420c820d850aa863e053d013644df4100119cc8aea4557020dc155e081b421281098109c0d1b068f82d981674aa1a54500bda5556015d91b3caa21469f01b814f44100117b4aaa442b48309c54422a320ade8aee820022f690bf086e04370a1b891b8e8d3e035001a880d480d9e06e7037580d6806b206a382bb93ccc0649455702abc156c081b4212810b010ac0b3a142aa28dc121c8ce6542aa150014ee051a068d0346c1a3e066c4252019441234849512ed194785ed2a8e80c948dce46e7a1ba11a7c06a00351036980db40dbf037001b980ddc06d4036e036f80dc806d003760a97c15dcaa2c22b1040045ed2a95015d48ab602ad0206d0bf0884f063b8197861741001121c8bda47ff82b980850081b420c81068106c15b802fc2309c0acc0acf030a02be80b40066e4583816994bb60a7702e82243c9df416b82d041a791a7c0dce3c7f065c229914f117ad0b3a4bb90b3a13e90bd79511869e855782ba918eea8860de00446210104004c58a58390ad256f617b48c0e030302bb953f6a8861a7c0dce543d06d0435101ba00d30192608008ce642b302ba9106e081b42130213c0b18868e185d08af46fba1bf11bf686f00379037a80e0c0756070b01cc41d0e058945eb217b1177c05a90d5c049489a5296882fc2a15447dc1b82209c9115090b0ce64368a35181bb40d1b0cd90bda42f70181815ac8cbe0cd904004324a37391a7c069e036a8206d084c2c5a0948246a18ee17e2184e192642681bb217b68ce743270327c5ab417e118ee1926080286fe03888417c46d426bd12fc085f105f0de707131e5782180b2685edaa72c673c3a99539243de08028de6070381215090c88e720db064e064f06708753a1d551bce06f6074301c1417ae894e090b107609b1105e090d0499024e012190bd890c71c0f151328190401445727c20105e88da042d890786fba37ed0de00dea038303a1d22e4379c753c129424a415c00c802c9a09329d6619cea130086d29628200a22b93e1057020de00df741d718cf17ad1c264242a126841d68ce746fda43991bd40d17228f0400463f07f2939048ab620d30ce752f989f481a0e85de05eb217610e7c8e7e437801bc80e0c06fc201b0ddf0383100b8200a2f6d1bee8dfa43780379c1bbe07450713026bd09b0897f04bf01811099c20be137e84e144bb0110009b095b6115f046905c71c2682a881548575445786e74a154324c1001121c84e244dfa21d826cc8d08153e9e724727211381bd49f3a197419c21bee906850f1075643aca1bc00dec0df703a081c24825c2f691bac86ec469f01a880dc006e803252192518cc7aea08e21432527e2f6a197e08de066da23ed09f8285e17b4a57e4310830fc2fc496b877bca4e909d4a2a65220292a0797a1d941dfe0f4708f109f2c09b089760294824390a888a66029a813e926ec18f80a682914029481001121c8544548e2478908b2045a040382038087211fa1dee0f2e13e5813610ca80976066daa39827f41001121c8877021e09da8200a243917b6855402aa81db00f0c07b9479ba3edd397891e20463019500b8408fb5420a1f7911be937a0de007113caf284f51d1040145eda339d08a208ae46fba37ed0de00dea071b0397c1cce0756072703a1c2010a25e111c044614bf259612d028d6865f84fa824aa87182002580511fca3b242309e0583a0a3a1d0de00dea0383037ed082c2ae80ba2161a0e8217b2121ca8a90797a1d941dfe07b907a3897cc4fa410080fd8237591bae86ec46eda34f80d4006a2035201ac00db406dc06cb8357c23c406541456815110a54091a545882f59173e08c6047da2d3911be16820bb80f77446f8231847dc243914ec0a66029aa83c8200a2f6d19ce84510457237dd1bf686f006f501c181c6c0e5f073381d581c9c0e8708040a2181a0ea89442ab28748673a341d0bbc053903208a1d117aca58b454fa279d50c00afb4289024e8a39ca1e017ac8bbe024a2297909fca15450e28d3e06e703758191c8cde4318819454394339d0baa0d1711a1049482ef01904593c29792b5c243917b48ce7435801b800ddc091a42fc214d41a34065e0348a341d0bb205d517ad0b9a446b1ab88200a2f6d097004b907a3a1144115c9f8a09e50dfa10d6a1118457c2f6919cc8c77068d817e14c5619ba23d01f121424a1db00f0c28381e6f040044872a0bd10ee043c131081b000c7c4f92121c91e202a2214c414ce04fa048d222fc4ff425fc30247ec11bac86ec469f01a880d600d9708f1014d12d54162850448572031f0a09cfd8417b117ae85d221ed0fff037621a880db006e84f9b040044872a05508b2045a045b03bdd11f6853e502f0cde509089fe92d0019504ff4a0491e5ca7bc1eaf25f3080409f484fd0079c53f9818f84c420bda47ff81b800ddc05f849a504d310a68257e432f041c11bae86ec4348a1a800d4405d9036e01b6017ac859845cf816008abc3ffc194e0cde437621a880db006e80838218f80b308c66191d27bc13f22329c4cf8337a0c7c262105ed2339d0dc006ee02fc2197826940d1a029a01a450c928d0742ec82cbc17ac8ba71e750e8753e2237a8113c0dfb115d0c8e4b4006498713298411bce045006fd08ae837004569327c1d051d0e86f006f5037ec115c88af42281b9d88dd189382002100517b6a79044b3812e01d8c0efb07a781ea81ed610c04f2ba16e40b920b870388a1c491c4c8f5743d721bc00de40de7034d031180e0c0e3f06fd022b9115e8450024a21264126e04460f1503d690f4a9e0c4d5621468106c9d8608028bdb53aba15400aa8055502ab01db00f0c07a907cb83f1c1f9c041105fb817f839280f86434d014680ca8277707dba311816f69dda0b9272f24ec28cde44bb037591a7c06ee031f014d04c12865e0348a17640b228e674378037dc0e2208ae426a21128098a78ba0ca80cde46eb2375d1a7c06a003620363933ec24d840e422be4be625fa4804016e40b9405c905c382e384bd089f71314899ad0d0826ec461f09c284e8487a607cb03ebc0d349b820800890e45ed233994e1285f605f70325c0c980c9a064d81de01e4c0fda43fb21a680a34262c46eb2375d1bb48d3e0350035180d3c06b006b3836e81b1c06a8036889c5c09fc89ff429f029d80a540464136da2469103684a202b405b28200225d809a8899a0d6a29b740fe48b2f055782ba915dc8568041b0438828d261f834d0100117b4a7041379a6e0820022f690aa205520202810201f6c851a032a033791bb48d46035401b4408702bae08008bda425a012d4096c096e03b103be8101e8c4a080284d844d7a266835a89adf133c21080115c99164228024dcf7fc9a554d56263d4da7262f447595cd82002243908c808c7040da2469112c04720949051a12cb096804d840cbe03b883c5c0ca804fa066f227fd09fc8dd64232029d81a7c065e3d190bda4653833791bac8dd74376234f80d4006a2036d01b701b7c06e8031f032f820e08c8e478b81680181c0b4f4af0a231d2e8c243919cc852205230291c0a480768048b03e6d0fa0851a032a0198019bca58746eb225d81a7c1168026c256cd0c0a99464d1c851a033721bb10d4406b606cba5e6931e89a281e2e051a4d0b051a134109a194c62993e0f10259612d00195133ec99d00f10259606538968009f458d20dd886a20374018f892d4100509b089af42101010832a81568cd5c22bd35a88df74475822780de00def36430ce74683a29bc0bbc265a44cd06b5135be262f0457211403ce49b9d449b81bc00e7c074138a50bdb426a226bd0c18265143340445149c48de70ebd0bdb4643264185ed22f6d190c06e00373017e1212c06110567830b9098a04d444d7a18300c08862a43a2a1bc03a4425d809a884d8426282668187c1ad44d6f822b90894262a0f17234f81bac98b20802844402231b9e828d066e88a986e0828d26258388a98410de0091b31b31fb0432f037591a7c98261a7c0dd63f610bda46732315c0c580fd7434d031180ca851fe17b4863e04eda1b050d4006e1033105f88388a38990de00de706ef81c181bf4817a17b486e0025e05f88673a341d14de05de06972962d1d7686f00379037dc0de20e0e40bd04014e132416d1bce10534207020fcd6a41d591d5e875943780379c0dec0df706f301c24115ca05920190b8705c71b9f8487233991ffe0a4602448245809587b4e121c8ce6452384fa829b25d783290b4f8200a2f6d0970641e08a2099604f3a545071b42439127c4d7e1ffe05810ba10bda48f783ffc0d4c0d7606db81b781b9c04d10324a10e50ae80b2f2a0b0bda4673235690d5c8d5f469f01a880d4806e003740376c4b1c19ba1d0e2f5e486c86fc48a5a1bc80ba80446460b084f1037040044872116408b423ee0a52151208008bda42fc21b850d4006b9026421329109e5e9a0d8c8d8e469f01a800dc00dd74afd0ca74247051e0f03051e1d9d0566176f06c44362a34f81a8c0dd606e3257e85eba42ac3834346c0cbc123d191d0ce743ab03ae919dc1bc0a0642f691bac8dd7469f01a800dc00d8e02fc2329c27f42f6919bc866e4653819782fc4100117b48967025a812d812dc0762077d01ea40808080f1273a1254147495aa0baa1a32475a852c04f58952c4a9a0f4644872339d1a340536054fa1c910e4a86f003790377c0e420756075b0341d0baa24f0469f01ac023c4091a429a82658477893e6416c11e22e2d0ce6429f029d81a34252b5296a34f81b9c0dd603372346c197c0c8e4324a3d6d0c6a059503d62175019cea53112780341d0eac86f003a0a52e875b21bc80e8405dc17ad053610628f46848722f6d19ce8a9f439221c951c9e86f0037901bd81bbe0715071b01c840e8a0756075b01d101a0e85d51278234f80d600d671062824691e8c8996127ca1bb10d4406e804db8136809e084f14225031d8191c86494318816540d188bd6432d017640c0884a4461b0236c28b410050cdc8cbb065f014591eb684790417a13011dbc33991b9c0dd6066f219b90ca20d1b0346218c4647427ad26fc339d0e4c0eaf11920a9f838f0391813ec289e1474936a0a54246a13f688bf1235051e0f4924b307a32624d486620b61062a47881a7c0dce06eb033790cdc8651121aa16542e2c8528068d082c10c7c0cbe0361232391eb686a20318892e4153e8a6e024a253a80f588b2f470507244727a1bc00dec070603a21856921982439493a8528124f2165449548d3e035824a68673237381bac12a90c930536054fa1c910de00706024a21278ab0418d4647414d92484339948d2248f48f121ac11a7c0dce06eb019b91a360649429b0165439542a7e48b60ce6522001eb148e22484469f01b281bac0544468f066e848721ac00a6c0a9f43922393d0de006f6038301d1009288bd7424f02eec12348f5b4230032f82c0219ba48b48b2f11c1272a80d440a9f46cb814c02a24339d48b60d1a119f01e9114b40d0743ab21d650de006f603a081c2421102f5e0b2a909a21ea8de706f3090f0488007ac5208224390c6a0529052b019290f488dce4374234f80d4406b00376024690cdc849e065f014d809289ca01eb71111024a214e0220a7c8e0a5023ad452d04398482007ac51f9840187a324235062c8eac481ea42907a322cf80f5886350325283186e748dc45edc14d8484a852812081e588200a2f6d153e872443780377c0e0c0715071b01d140928a3ad51dd08edd09b404c1026001811105e899e022904f0831aa3be8200a8fb5435a8de706f30389847fc8538024a21c190de00df70457222bd089c09df0f76882f8200a8eb547b28a5a029408ef90c6a07ac51f821bc01bee08ae4457a1138c4a4339d0eac70462c0419261e8ca0b608f108eb5477e23d9429808f71093c0494438321bc01bee08ae422502759211a1b02121c891a4a6723898200a2f6d153e9761039221c991c9c86f006f3837a81bbe070603a2838981bf604944457222bd1136082f4210020fc22d004d8428423058302414a0b8b419292fd026fe22ca1512132e13c214ae04be029b02a7d0e4c8de70713115f860b05068487237592c028d3e045f9e98919f07a491bc8bdb82ca88da01e8ca377024a2127846fe07ac4673a8e250ae415e7422802ef8115c8df746fd237ed0de00de706f50399c0eac0e7b074388d4c17ac8b9a45d3816101a0e8592429d016d0a39c24391eac85c207ada8cf012348a563a910d4f06bb8134421cc2cbc0c6a0f5642e103d6d3fe246a61c4c0e8e316107064707a1bc01bce0df706f32370825f1f1f8457222bd46d823341ead0401459781eb1113c6252435a8de706f308d34395e8ce7424f014e0113e23424457237dd0de00715071b01d5809b409e64fe1a29680c82341e0b8a0f56459781eb1177c05d117ad234646fba1bc00e0c0494424f08c7d1a141005115c9f080227082f829c0227c153e9f1c115d065404632123919806b086970d07838321c250de006f603a081d65196417081eb6a0b04360234f81bac0cbe0cdd06a01ab71c9319cf08f6118f0868c13d6232342ca813e1189414b8683c13e04200a1ae515522e6852b9fc39188a1538201087564757a1bc01bce070206f308865179e09eb11262100827c230f86e7064a918483d1913d484021d5e1aaf218b093a153f23025182027ac455489321c2c24ee0b2a09eb449922ec0673a14d8153e849a049d0297814b6048643812381d0de00de7038a838d80eac0e86026d0341d0bd4869404cb04f1839221c990de00de706ef8381d10cc8ae845ae07a4516e012150e0486f0038301251093c7f0e08e80494438321bc00e0485220802a2cb4475811d0092887064707a1bc01bce070206f3040a42434339d090a87024703a1bc01bce0706070d01d580e4c0494429c02a7d14b40d0745df8227c254c14680f488996082ca14d820500de70707838b80e380726024a22a7d08e8116f4229191185c381724179e05e402f303d6d44dc2296428d01e91132c0536114c87fe90de00706100304948475811d0226665aa3fe20649463b014d8452021db0f490ce75137812510e0c8e0e4707a1c210e1286f003790379c1bd406f60392038dc1d760e2f03ac82a7d44ea0a57052d086ad09b40d074278a144869741005153e8a57026d02799085c13c60a70801a44a022631132024191c0e8de70393085180f48852c427f08eb44c1051a03d2214b10dac10053fe2064a50ed81e910a580536054fa1c91213087254379038580c6a093b444787ac822f011980f48851a424922025104088790b92213107ab22cbc0f5884510457237dd0df88dfa46fda1bc00de40de706f50377c0e0c0e1a038a838d81cac0e6703a281d581d740e1603988381c1c9c0e871112812514214044602ea0849cd5c412780a700bbe0fe1a71753ed88444230f221c10d1a214848d87a5c384a04014242a121911d60465105f0401487aa379c1bcc0e070242a121911d6082f446781e910a34869a0b72220510d1a16b848d87a5c384a87ce19cea1ae448d887b90b721e9710f9a1c091c0e86f006f381d580e4c10c5480421ea8200a1215090c846510a7082f9098887580f48851a43b7093a02ea90e78200a339d170e1edf0417a1194090c9f074381241f50baa06f005dd1e3d832a033791bae86a006c716348233014b0436a0536054fa1c910e4a8726437801bc81bce0ddf038a838d81c2c0719039481cc41c0e048645c381724171c0f5b4ff8819250c948c760318818d40f5885d4423f08a608650536054fa1c991bce0e070817a17250854868d0cc437e81c1e76ee08028de60703820bd119e241a21ea8de70703a148880421d590eb286f0037b01c080e120494424f080590b72812a42b6216b10c1a7f0d432010f546f38381c827c2e1c0b92217d46f38381c1c4c0e4604cb814d811d60a26426a21408483485cd170e05c90fe1a85f51bce65aa19ce8e0f039303abc09288538100322efc153e8a5a1a0f0401487aa379c1bcc0e070417a1219119e7f0e08028bdb42dc843d51bce0de607038396c1d1c0485424328538105e884605bd87c147ab41278092887064707a1bc01bce0702038881c901bcc214b42dc88534242c11d902442dd811dc3d6e427c07a4428d21468243211790924195019bc8dd743500363809fc8528029b0a9f8200a265809a88536026007fe911d620be0aca0aea436821a880dd00c7b0c93100843ab23abd0eb286f006f381bd81bee0de60384a105822f011980f488654066f227fd1bae86a01b1d0401508a824ed120c888f0224020bd09b4085f042d84f08200a2f6d0932046502c4a20bd158c86100453013a409b4279a0a3407a44233065a911d6241a080288ae4457a1138113e6e6a1e8ca0b342ca88399201087564757a1bc01bce0df703810379841da85c907ab22cbc0f5888ae444f189c8242a1219080288ae4457a216c107e20be4196849e05338833c3d2e1735469f01b1841aa0494487aa1c191bce06f00703837dc0b14822e384c845e023301e910a34065413ff05c907ab22cb82e6c81fe418885c907ab22cb840fe8d3e036020b08487282d812348495087aa379c1c0e0486422f082c10d808d3e0363040bd057c1ac50d4006c141612053103408259056418f8851c1e910a34052a13f7090e505381251092a108e123507064707a1bc01bce0df7101e20a0844708af8200a37381bac0649463f02ce8115ea0700e13220fc829c299c40fc049443832383d0de00de706fb81c081bcc205d0200a2ce8115e88ae42250227813ac882f4360220fc1a7c048646eb20708b9aa34f81b9c0dd60324a31f8167420700f4b8709940b2893606fda62a42f6416e4170e05c905c7081a419bc86543673051a3673100843ab23abd0eb286f006f381bd81bee0de603848816424a4113018fc09d6491986498200a2ce8115c88af444f02218417c12781236204142dc8811920108756437801c08090a88ea05bb0f5b85bd8f56822802ef8167408ae4ea58bd7900b07f0d4070064946e7234f81aac06c0029a160a8200a339d18ec045005df02ce8115c991606fba37e91bf686f006f3837a81cac0e5f073381d581d740e07074382c9d0b28a00a45eb22bed170e05c905d38341d0a7411990fb6210382b8c40210eac8eaf43780379c0e040de6100688028fe1c2e1c0b920bcf3fa704014242a121911ce40a617b68ce74ffa2265808e81ffa437801c840ea005164349030d833541c080e220724048321351140c2a7e132c7fba0ca8052913fd06e84351032f8e29c7f9432d48de7071701c700e4c04f1454fa295c26d4239c132e04520254a279d0e1c8dea1c750bda434f2351d1a7c06a406cf037381b8e0aea4325230382fc434bc1a740548054b02a680a9c0d3705e701794fd6c15943eda489617b68474028a22899187619aa0800890e45ed212d012dc0efa03d301e910a340654066f237591bae8d3e035001ac01b1c091a446389ff832a0cde828c019843374100519ce9f7d0fc3210603f3e0d0743ab21bc01bee07020457222bd094a7c0217b68ce743170317818be063003bb01e400f640fc607f5a1fb1188c09eb0fc481fc5355807be444f822b913cc90c21bef044402c425334457c2f6d3f04860003009f6e8673a341d0eac86f006fb90f985eda339d0c040c06067f01de41e4e0f6a03f302fd817f60fee47eda31183ec804503ed91aa50dd104014457237dd0de00ddf070d020bd11ce12a60802840e020c027ac190c1f370fa803dfd35580fe64222022bd1bee86f0072b0399c0e9805710321011402ca41005190c089f0457237dd0df88dfa437801bc81bce0e56072f8399c0e620e96071301d240ae206390315013610b24842004238162457dc7c21110e0df7437e21bc00de40e1a038a81c643e56889f023a04a984db025f8273443d51bce0e070242a2538094c0bd7454fa1d110dec393e22d004d84f8d09ce8727237a86fdc1828302425385ebc2ba9232c1b4217b68578430c8af785bb07e989de91b786efa37990de00de7038101d041c1e04864f4785ec844388af824324454862c2bdd0af08619315d099b0d9389af841f89068200a20bd1bbe86f14f4ba7b910de006f205c7027dc1bee06fe0f78a7a7046d438180e4a0906450f8a9f821004d486efa37990de00de706fb8383c115e844509291e9745c701724170e058a373f0ce746f3258e91bce0bba070783abc218a9aaf09291cb30801040044371e9b8487233990a44069a0a8905d421ef07024703a1c150de00de7037b01d140eac0e8603aa9e8b83962396d0e5c86f006f3837a80e8a0756074301d50f45c18f02fc43d5d0c52040145eda25bc09700f5744d7217200e228e264713a1bc01bce0dea03ab03a18218a87543d1d0bda430904c9834f2351d1a7c06a406e70371c0d3043ee3c548499115f04341037069e469f06a68358091a86efa37990de00de703810383c218a8486449b04948e388bd784f707b88f42040085eda17200bd88bd74e38a1890189c18120d3c18c7103708fe447fa237cf014319c2fc424390dc086e2469f01a881ab406b23cd706a406e385f8884686e0823102ad8f0242a7d0e488e4e4378037a8373a0dfb115f091a48f10237c47f415a040dc17402d44100115dc85764f3022ad80ad0419e17b48aee42bb21568159e17e217b48622031005f882cd07ac8200a2f6d12de04b809a906983c190d3e0d6105dc08f516020d610de71d1d0ce746efa37990de00de703ad03abcb8bc1c843c5a8ccf144f05dc0bd505dc0b6d046e11fd06a006e781a603254379c757c1d58683c3cb908cc04864f1524264703417280b901e721d5e0d074743184283808391808f414520cca341e0d80407e1bfe0721023d0a268200a2f6d12de04ba0a0b040145eda3ffc0aa0055402aa81558180e076c03c301ea41f2e0f9a03f0a3f1c0fc80fce07e781044104c0bf702ff072501e6e8cd63bff0d3e0ddd0b2f031a82abcb0741bc0f03c2658278437dc0e22773a08dc206e15dc918c11ff04700231109e8567081b834d028dc09f01de3469b840210eac8eae437801bc81bee072c039a03a68115c9de604f581144190c07b94321072e40b228fb742f29cbc861f031180af23ede17b49dcb03dca27a83b348c3e062301884187e0fb742fc215e50dc28e5b472f21a801bce06f60360837e80e2808ae44d7a1128e2a414d8132c1dc3429602a7d1c9c8dea06fd9cab8edc82a7d0e488e4e4378037a80e0c0dfb024a2227c457476bd113e08ae46fba37e90de00de7038a838d81c4c45be190c04944ed2a1c19394086f002e101c440e90062a135f04944383238390de006f2038881c000e4404d4423d01404513432180f729cb907dba72f10b7205c502e101f793a9c1d3b4383238390e108709437801bc81bd406f6037c837dc0dfc0718071f01c900e60074103a501d680e680e9a071781d64115c88af44db011280b141d7045e3016451a34190a19ce8bd642ec817781a0e8a5a054fa14c03ac48445025f011b0139c8d0f0a110fff0ea8a15f8088c05864236018c4229c134c0284265ad12ec0ca6066f258710dd898ad2bdf0fba4224a1254e7d429b83a7e85283a9118a91bf708af4a668b0e829a032f80cdc8dd64376234f80d4406b006cb9564854fa39391bd40dfb21f30ce7464301251092a052c0e8e21bc01bee072403a081d280eb408ae4457a2a7d08940446024e011140a600a6f07dd22f590bb21cfa0683a3ab90de40734074d01908e78c339d190c0715073381d300eac09b60e7082a7d0a600a6f0683a19080baa1cf1437e237ed0de40dea038c81cc41d2c0eb6074382f590bb20b264225073ec1f749cfa4222812f827341118587432180afc0635031d04d300d1892000b0821944e72422b9115e844a0223016451f7485d9031a84d3032d692000b082329823c408df0e5f8cde8673a32180e4a8e4e4727a1bc81bd406f6074b03ad81bf607440457222bd08940446024e011141f74863a05eb218d40bb205de0683a1a312698065109000584119bc91e205338237c1bac84a4469f0d67882da15e11bce396e16fe1ca1421b0219c237493bd2dcf0435043305b9d277a206e092887064378037dc08a222ba0e488e4e4727a1bc01bd406f60383037ec0e88412e31261ee619ce87064384a1bc00dec072403a081d64153e8bd7452d02ee8683c13e0e49444705ebc714438d68474024a21c190e1286f0037b01c900e580ea603ac840200d341c7f0e331c2685970159438c419260900057807dba718d38ec0a9f4c20a1444195e19c219ce8a5a05038341d0cca19c219ce86724338a1a201a4c341e0930246a0d341b23437801c08090a85c902e503edd188c70921b9c8d3e06d301b540af82c5a19ce88ae4254a37ed177e0dea0683a393814b42a7e098a407e0dd819ba0bb02f5a19ce84660296070990b7205c905c383edd0fbc869a0623070e8115e8df7437e237ed0de006f206f501d581c2c0e4e08041ab28220011181f7489eb031a82cbc155e064a46e72373d0dd08d3e035001a881b4c06d4036802c1d15d4856515f50486488a905b8673a321838208474024a21c190e1286f0037b01c440e48074803ac818a8201009af450f82a7d14b40d1a1a0f0c860d99822b9115e844a022801144092887b9438321c2513d406f0037b01be40e040711039201d200eb20906431504020135e84d84262812f8140c05040224a2a7d0a600a6f0a75218c40c7c09db49198c8e85eda339d373e8b9b02e702e781dcc0f1a07af03ef80ff20ff6048f833d819f607ea47f3a1f190d340c46051d813e0378a88eb04cd02278115c8df746fd21bc01bce0def03a283898364204d4426086048200a321832d48de706fb037e80e640735074b83a6c115c88af422881ef113d41ba90417a377d0de286f0037901c440e500e570dd3045a00ae206420b230418022206ab07ef43218097c04c10224a2b180c72161a0dec3a3e0d346e62322c20be08028ddf0383020bd110c125208028bdb4673a28ec36ee864e064f019400d0007ca427c06df432d48de706fd0383c115e88ae422801251110c04990296020bd141c8ddf43780e3e847582278133408ae428aa645c6fbc339d367285250293029380ed20f0607a701f3019ee067e03e721f450f828c46027c06d74115c8df746fd21bc01bce07210cb5223ac1334289a0802889e0228865a91ede8de704f5037e8115e9b44437906cf909001b470417a377d0de00e3e03a701415141c84c1196f0418022206ab07cfc10050de20e3f0417a1080107e14160e440751051321451133619aa361488eb0d95822783632845446fba37e90de00de703830381c120c84663645089e027c06c7cd93422784574186028ac22b91bee86f00383040dca064267c0ae010ca093209064703a379c1bf404f8115d04f804cd022b91bee86f006f7838ec0e4207500219227d8144c851542b8029bc3354100517b699a7462306a8c0f0207a403e103b380f8a87c8027c06b5135be08ae422883db913d41ae20417a377d1bcc991643780379c09320445049b81c081c3c0711039203abc120c9008054fa287c09a889af430604c4820c0111035581f1208028df746fd21bc01bce0ddf03830381c105e8886041f9aae8200a22bd1bee86fc46fda1bc00de40dea06ef81c181c340756070b039381d0e082f480406afc09288a6e023a14098673a11943570893a02ea82a7d14de341e19ce893b45eb2297887b4261c0ac41092153e893b453781754683c241908e812520c6a0b2f0557819292cb486e842b401a880da02baa09f0196a46f3837e81c1e0726073f83a181d2e0eaf075b822b9115e844a022006a2518ac077607e30114008a2049443df2111813d41a7e0fe310080d37069bc34e6076507bd8114013d60494422303dd90c6a0b2f0557819291b9c8dcf469f01a801b4c06d4057d0b07844f814d80928852c153f04510f710bda4275027a8208a1a420d32868790fc405f034c70bda42fb1a3388062100519ce84460443011980a58049c0417a2a7d17ac8ddf4537817640de00d07438106831120c8651046d867e908008bda42a902a9c1f7687dc42d8218d4165e0dba4b01064a820022f69096804b6022801251088c052c03d622a7d0c6a053002702424d24641afa17b48ce6464b8193019dc07780336211401bac8dd7424a234f80d40044606d301b500fe48afa031a82cbc155e2c1e17b48ce64ce90684118ae0c5b0c5f237391b9e8d3e0350058151afc0a7609c30ce74cfd2194433ac840145eda321814b40a9f453701251088c0886024e020bd0d188ddf431d21bc00982060a038884d88200a2f6917b699d7452d018f8153e8a6e024a21118110c04660417a377d1bd686f0037b01c080e220e8f04832287c09a884c10302218440bf086e0469f037381bac0649433622cbc197c633a19ce8d07453782a7d0a58403208028bdb4302832980ab419b8024a229b808e8094f054fa2f5914b405d84222020bd1bbe8deb437801bd80e0407110747824190c088a0622d1040145eda2218105e8ddf46f5a1bc00dec071107478181122d089760633818250dc886a02937040145eda3f681fae0f5607db03e1d0fd804f80cb52379c1bf40e0f039303abc115c88af48040114008a20440024a21ee9088c08860233014b013d407e84417a2a7d0c6a0ddf46f5a1bc00dec07020388838f81d1e0906450f8286c09a889af4507225d809820c3e0328818110c22196b42ae058710c128a7a0372a13890d4435fe2fb22f6a08028bdb4643037981c0e0e26039001d24105e84c004678136122d004d44483218a90a1c0c16141f0ce745cd817381f7e07c642f4a28ec218e40be0802845c045d0241d09f00e0746f3837e8457c15a0575c2f6d3278192d430003bbc0f2407f143d023fad324084f82bc50ce745cd82e781dce0f1b07df81e791fbc8fe743e3216190a380b8703992379c817c6484325007a203b081df0c754649932323b3e31f8879507f32642c7f7428fc86043f3cc7842f6d0c00060103f8a3fad11dc04f832110ef60c7687728378072186efa37990de00de706fb900e8200a40a0090a84d443812130084c423b809f015e20ae694e08200a2f6d12de0efe03d723d7c1e5c84f8051f82e1c20501352080298f00c75211701174077c43c621e090bb8051c05c3841f424243cdd0fbc8f8642ee01470170e632619ce84f80c6726349313810080683a2e9c31ae07c5479da29680d1894ea03ad212510de00a6e023a140c85c381e612bc40a5a0a7504948673a578131380ba71a0f0f3a43f7228fc170e05dc0477041f4242c100117b48ce6436001b800bf09096062d856d04ed42f6919cc8c5703160c8e86530b4f832521ba10d4406ec23130e8e0c090ca7025e161c82b60604887f064a826c245a00c5018120b3086a20db105c5055f857886f50e878396057887ff81ba10dd486a2035201b400db262760ba8452e133404c109a90aeb0b31040143ab23abd0de00de706fb83798115e8444105f0400448722f69305e84aa029e014f830721880440b021dc08780eeb0c42217b893ac58151a7c0dd62c0f06260c0911e2435821ac50d648d3e035001a881b3c0daf06e7037580dac06e20337233792492040045ed233991ffe156d462b834680cbc063e083821a38197c05f842ca83eed0aa20552055301f301f7c07e047e301f9815d60fb642e1185485eba2eec24a4339d1ffe063502cc21f711634844a027c022b91bee8dfb4378037a80eac0e8708040341d174e17b20bbc2f5e19ce8a6e0537812511a0e8709437b075983780756820022f69096a04b603b10203c280e91e2463f042b4358c100117b4982842020203c0be205f42f2f0bda467326004301a18140bfda18b018b60bde02f9032392f728dce4374234f80d4406ae047f223fd117c5eb6080088060203059602f2e8c7a08ae11dc82002243917b48ce6462b85fed10ee043c0403010182cb013e92f2f040045ed21544080a040805f397118200247a011fc88ff4bf6a22f82cb017b9463d04ef410368857021601978af345f0d2faa17e72adb04e24647241a86bf41001121c8bda453b0525c269812e8048d258f40940081b426e020ec2c66063e02fc232392c041b8218ce09bb048722f692f848d3e035801b000dc006ee048d217e1212c0a6702500128813b686150d2317c12f6306ca23a10bda4bdc234f81bac0cde43030118823b817a62dcf090e45ed21ac02f5a891a42f70128093ac2439292e091a42501237848721ac00d8006e0048d2425814ce4cba08008ce644078102019d6040045ed217e123d006e1447f21a8010ae04290360901f820022f691ffe177242a885e142dce84b5025b03b1c0efc0f4e07af01ec10f640f6a0ba9a5d60bbec100117b4840a0775817e123d006e04af508ff820022f691ffe16e7425a812d80efc0f5e03d823da82ec45d4e08008bda47ff85c45096a04b603b103b1c0efc0f4e07af01ec10f640f6a0ba9a5d600a685d661c7c8e3f437801bc80e0c0756039284208a3245b502a24243914ec0496047fa5cd86ad424392e8a0cde46eb2376d1a7c06a4035801b001abe091a447f2299c0940275a121c86510b9d823fd1ab48d3e035801b0012348a672e69045e0b8b214a014ec1733469f01b000c7c275e1b9c090e4673a34680c7c0c8e44eba18c40c6a06c143d621a8029d406b1084102469093c049442ea011181276870a438621bc00dec075603ae040200d18341e0a68063e02a22275d24641b2a0800890e4b852205810ee043c0775927582002243917b496e742a905b7515d68d9e436821b450da48d3e0351035180d4806b0035c01b001b2e06e806af037680d7808fe447fa19b908c0091a4533812800a88863e0925a323909bc269a08008bda46732206d0d3c91b7469f0315c0c580dce191d040045ed21548154c167e4b68a14d02da80a560a890d97435101ab88ddc14d00c7c090e467325aa51a7c0d5a06bb01b281b5e0dce06eb023f90a888c8e433721a38197e0cbe031a81378137609a60b5aa1a880d6406c20b45091a848723ffc0d5806ba047321328094009d746c3a16610d480dae1635090e435801ae00d80091a4b4c055b5191c92e443742128011bc06a2080fa276909948d772ccd090e4b45015111b2e86a20357035dc0dd808fe433721280249689da44dd09a6848723ffc137609da42500113011fc86ae435101b600c6a1662232c1bb22cca108d048721ac00d7006c0048d2299c0c7c1070437421ba50d440d460357035dc0dd806cc047f219b90a8884a00925a276909b8269a121c8534083821ba10dd286a206a301ab80d9808ff424b054482002423c40dc2f690bdc0bde05ef817c00be215fb08ed846dc11fc88ff4b2021001121c84060b1ea12582c840cde437621a881b2e474a17b486062adb04004487249dc40dc1001080c046e2c210ddf46f321bc01bce074107579077829484fe8b12a587c0cdc863e0647237390dd08d3e035101ae00d800d7704d3124b856d05788200233792c388ddb441d01a90b0641bb10d4406e824930cde4304a375d0d401b921ffe0b3a02ce0fd687ff81db9167e1dd2115c95131ccf090e4900091a8577243f43254357c47fc1a8036a4275913ae8c7e1135063e08ee1248836001b80212c276a1a7c373a1bac8ddb469f01a900d600d5f2be1040044872205c08b2045a078f83c989d2c34f80d60478a23be11e508f108ff85ed2303c181c0cde48ad864a869f037580b48337a2b6e569a0cdc8c2e46eb234f8373429b8adfc3298ade41005218a8de706f3020bd088808af46fba37ed0de00dea03ab03a1c861c1bc83804379c836422b9115e8450247505020a2b040142230111028e68a6e024a21c191c1e86f006f3837dc1bcc08ae444f082f848d811e0a39c2ad840dc33791bae86a0036e05a586530609833b0ce6885b0dfa86eb1189821509d785ed235580d8006e002fc2425813b489d744c7018541134866e48ad9225820022f691ffe146342a881548154e0bef076b83b680f0a0f0e03e603ef80fc08fc603f301014081005f005f381ee112cc15314aaf8558c2ada86340abfa34f80d940d9e06db81b7815d6853402a22255c08f854161aac06b0035c01b0023c4053402a22365d0d9886a206a301b400dd806e90575a19b9244a086f24990534031f032391b9c86e9469f035180d6006cc08f105448487226ec292e0a561235049e04ab0299c2a8e89bb031f032391b9c86e8469f01a880d7006c0036801bb015d6866e4437832f824968fbb4225013e00bb850660a8886ca46cba1b311a7c06a206a301ae00d8006d0037601ba415d6866e4437813e0235286310a7021118249695160929090e4a59218c429a8849e04878255814ce151902a221b291b2e8d3e035101ae00d8006d0037602bad15d4866e44378321c197e42ca19cc852803431512822501c19115c86f01bef0d1a031f0541108bc150c4350150884872356c0d82132e11f70fff036e036f80ba0169a19ce852903e1253c0092887064384a53a90de006f6073d01d040eb210080683a2e9c196c0bd642f6217705cd411180ba8093b42c4a385d1bd4399a19ce87064384a1bc00dec075a03ac840201a0e8ba70d1908af46fba1bf10de006f2038301cc4092885d40b130cbf033724548858c2439298086a003588478812348a56299910d10df90534031f015110d9486cc469f035181aac06c0037482769244a226a1aae06b903608367c1b9e0aeb45752489410de0c87044d04fd913b48531099514ae429f0255c28f0478a121c947d453b0525c2934890f04872526d0d4006aa06b7835f8088404e04294825ed246e886f025012e486e791a9848725251092c246a0d608d3e06e711a98a4221a801aae0d5b035c81b041b9e0dd7047fa23ed244a066e44378226813ac850a0995090e435881b701234892f0b4d0c8e48ad8cde829a015110d988d46037491a98358234f80d5206be022104e18200a50310de00df70457a22b908880450044f01251105e8e0f46f38de6869f01af84dfc402054fc100117b48fff09f9212d4096c0762076383be80efc0f4647a703d780f6087b203da03da8101e05f404b304ffc0cdc8cde431f05118191c8dce469f01b00851c243919cc8fff0342814d0197c068e04eba3d6d0d8086c14361236191a7c06a00351035181ab406ca06cf036dc0dbc0dce0358836d80d9c0d6a09128192523c405a0056b0151109f005dc052b024690ba0049e0a072169015d688f7025221128115c8df746fda1bc01bd4070603ab03a1c0928900802ea0bd6847fa15d02d341c181c34049445df01140254c14f012ac11e24358a1a801aae06c1044d102086eb21bb11a7c06a206ab01b000dd01225031f0243909d889d744a3089a820022439268e13e3443b810f00eca8778093ea31e823b88dd6469f01b000a68276a0800890e45ed23ffc2768886709de04cb5277a11ba422c81168116e048a077fa47a018f408fb429e047711bac86ec469f01a881aac06c006dd036fc0ddc06e809128192511340ae704eda18540b640bb70d2311de0d3d0bda46732325c1e4c0cde48dd237591a7c1a7a17b48ce649cd84eb0265a8c97079304e9066f41001121c8bda45f304e7908b20eff48f4047e86eb2376d1a7c06a403580357c9ce4477c23ca11e211fd0400448722f6908b4137c0996a4e251a7c0d5a06cf037580cdc8cde430a0477c15d691e202d208ff834f01ac00ddc11e209af0479411fe890e423002469094204a2032f0691820022f6919cc8c9705f303df919bc8dd64376237691bb68d3e0351035180d48069e0358036680dd006d106af84788244a08ff4230041fd11be046e056b11e78250854482002243917b48c270613019b91bb48ddb46a301a900da20d5f0575a23fd10760460040da11b848d44d2818ee323a0dd086a2037611dc848722f6919cc8c5703160316c1dd60f1f07bda32391b9c86e8469f01a880d3c06b0036001ab8237411e2047f223fd08c0091a4250812804ed449f40eca0eff094824bec19bc8dd64376237691bb68d3e0351035180d48069e0358036681b2e06e803688357c237411e2047f223fd260c0400448722f69191c8649460702cb815d6842c056b2206d11be08be1235040044872339918f6069002a2212581234846e040da20ec9544100117b48ce643030303c0c1012e808dd04b9125cc081b421602bad0da086d14351035180dd00dda25a10ce64969869e82002100896bc339925b08d3e03580478811fc86ae46afa1a880d4806e806ed92d089690ce6867324ae8258812cf469f037381bac12a9191d090e43580366823c4091a42508237c0a888d97435101b408f94339912ae08be047fa1ab90d440d970374015110d20323a121c853e0958a1258125c08ff441f2356d0d401a9619cc929d064721929165c12a8469f037581a3619ba121c8ce6435803668123488df068d82b580cdc8aeb48c58dda8200237391b9e86e8469f01a800d440d7a06bf01ab809b208ff420e04e082002243917b485f8437021b891b8e8d3e035101a901ab406b206a384788237408fe447fa118023d4246a240011e808db81001121c9273443b810f00a68063e24910400448722f6924468459022d0201c101c04880245011f911f6886f029e014f824b28d3e0370017e10c7c125a437421a880dd8123119bd0c67191d0bda46e703758244a066e466f249240bf086e143500355c0d7206c1044d04079197e132a235a2f6a17b489da436021b051a7c06a006e7037580dc20c8e466f218182fc42c7c587437dc457c111824a418f8197c1a460a68063e0647227691b9c8d3e0d810bda4370017e10c0c0608031f032391b9e86a00355035f80884138a18fc0b2e0c930400448722f6923c411ba047f223fd23d88d3e06cd01b800bf092104376237690d440d4606cb81b448fc4100117b4866e466f21818181e063e065f032390dd086a2036802bb915d68b2e02160ad685ed21ac10d648d3e0351037381bac06e2235f11d2048d2237c08dc081b441d82bb915d68b2e15ad0d3e0370032982fc41001239e846e0231081b88f291db840da20ec575c357d0d480ddb23b9090e44ab8255848d41ac11a7c0dd6032f066e85ed2356922bc8bda46afa46b10d48060606ed8cde8487212580a68151208008bda46ad036781bac066e466f246fd0d4406ce0371017e1181e0aee4575a2cb88ca424390d64091a44ab8118047fc100110ce043610370bda434f2351d1a7c06a406e7037581b8e0cde42fc218188d4c1ab90d4406e8031f0c8e848722f691ab40dd6047f2337912ae0ca6048d217e10d6486a20dc50544435721a886cbc2f6d21528c7f22b306a203741070821602d7856b42f6d0ae00432430e059485eda306c8c4435791a8c1b460bf08ca619bd0c1e0d190bdb454fa46050c800594430f09e78200a2f6d19ce860448ba8341d22c6852e02b101368105e885f09e104014320816511a5c843005b58571826a213c1138c136a130e098614bf0c6e04c309cf85eda13610c3413521b2e86a20dd90ce745d3834582c4c1368278c265826a417e11a7c1b82191c90f80dd906600bf10c3a1a5d055a0bf10654046305a883500d9688a80dd7869f0dd686eb234f836441a8036e4186028b4339d190c42aa18de1a321bf690e646f502e9c1d0e17b20802913142ea043150bd88de703a123a1d1bcc0e070379037a81c2c0dfb049da1194105e8454442d848586f38383c24a4449420fa0bd74242a1d051d0e86f006f501c181bf60494425284548673a4468092887064384a1bc00dec074103ac817b1174e43da129e094e022a212151bf48de71c0f0bdb430c030bc6974339d0e0c8709437801bd80e48074103ac82a7d0bd88bd745d390d082540433d153e8ba70727a17b10dec1d120aec86e8435106d082fc231983254114045741a88374441a024a41778683c339d1c1e0726074303abc218a849445eba12a0177e0a9f468b8d0786f381c9854fc436854fc339d1bee8dfb4378037a80e0c07560743812511a0e8bbf17af0de71bf505391a0f040145eda15500aac0fba42ea017b1215c2c3a0de41cc60d2c341e19ce8bbf02540341d153e87564378072486f3872686f38e8685df8d07874303abc201017b20de038da129e125208028bdb44b781d901dfc07a807af813e020b684d446f38e268200221680858285a0994275e0a620a2f142f0558160f109a0e6306a0036089d7837807418687863982ef031fc2ca42ef82ca42f6d0c140c1a0ce5053413af0bda42fc22b5920dc1b8608009005121d10760ce30afe0af906f20e8506f21c7f06f006ef882f85ed233990c58422e08008bda425a812d84eb4423434f41ac11a7c0dce20e10c7a0bf1090e43ea891a85df049482ee0bd785eba17b1177c05d4092904ae02580494838304948487241cc67341c091c0e86f006f381d581d0c100817af0bdb462781894302433bc48d41a640c64192a0d30063e0c9306a01b370468105f0dfa081988af83500dcf844b881b83780706840da371d0d48351e08028bdb426701868105e842209b109360bd90b3a209d0de7075784020827410051c0e0e260829a12190844135208028de60703820bd11d612161bf40e0f0743022bd115c8bd742f62253c0938125214ae04be080ea379c1c1e0e2e038d01c981d5e09b6080401399153e8445053704948417a1c090de0377e088c403e0c181352146c0c47134d040146f30381c090a848644758233c417c1c451c4e86f006f501c180e080494423a048584f509d6829a018f84edc100517b68de6071301c801d1c04d4426c218680c088c1602842233c133420be1bf40e0f04572114024a41251113620be18ce138a2008339e114e84ee09cd100210370d37069d0d078350a1a880d64246a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19225 23320 == pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19225 23320 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b63 : f 63 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b91 : f 91 = true) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 45, 65, 85, 90, 113, 121, 127, 136, 145, 155, 169, 183, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| neg 22 ||| neg 32 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 77 ||| neg 84 ||| neg 91 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 45/2=22 by decide, show 45%2=1 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 183/2=91 by decide, show 183%2=1 by decide] at ek; simp [b91] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b91 : CertH5.Sinz.extAssign p w 91 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (91 : Nat) = CertH5.slot 26 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b42 b45 b56 b60 b63 b68 b72 b77 b84 b91 b96 b103
