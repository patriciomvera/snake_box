import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 1275125763)) (.fork (leaf 4496351235) (.fork (leaf 1275158531) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741))) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (.fork (leaf 12644987756547) (leaf 21441080778755))))) (.fork (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851)))) (.fork (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40134925950983))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 22541666230281)) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 84122371432581) (.fork (leaf 110510650499205) (leaf 110511187370117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187435657) (leaf 118482109776547054372307076)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42334217707533))) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)))))) (.fork (.fork (.fork (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 112711552868493)))) (.fork (.fork (leaf 112711552835717) (.fork (leaf 119690002524450360552145028) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43433863536647) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)) (.fork (leaf 1187857) (.fork (leaf 44531361898505) (leaf 44532435656719))))) (.fork (.fork (.fork (leaf 44532435656713) (leaf 82208726765350394861289480)) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))) (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 79724190736521) (leaf 97316511015053))) (.fork (leaf 88520417992841) (.fork (leaf 97316511015049) (leaf 97316510998665)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 29139004497941) (.fork (leaf 29138736029701) (leaf 83418980732527781374738436))) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1237015) (leaf 30238650343447)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 48930482233365)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))) (.fork (leaf 84122774184073) (.fork (leaf 119307280507029) (leaf 119307280507017)))))) (.fork (.fork (.fork (.fork (leaf 119309428007063) (leaf 119309428007049)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 2080612379) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 1812094987))) (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6107127819) (leaf 698225385127853240133640929290)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 18143888236557) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 1302559) (leaf 18144022454287)))) (.fork (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (leaf 87046200935750735069642768)) (.fork (leaf 106113677910169) (.fork (leaf 123708011454623) (leaf 106113677861009)))) (.fork (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331))) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 125905692565637) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 56628540137479) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910))) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59926403915789) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61026049810471)))) (.fork (.fork (leaf 61026049810447) (.fork (leaf 61026049777679) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))))) (.fork (.fork (.fork (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))) (.fork (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033))) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953))))) (.fork (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 130572843752768134553338000)))) (.fork (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))) (.fork (leaf 1482805) (.fork (leaf 33538661834789) (leaf 29140480991253)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 134702322573461) (.fork (leaf 134702859460757) (leaf 131779851142528144019587220))))) (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 93694038668630720082395158))) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 135802505322647) (leaf 135801968320663)) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953443865)) (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567)))) (.fork (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537))) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 67623924949019) (leaf 67623924883483)) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925))))) (.fork (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)))) (.fork (.fork (leaf 139101174472885) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612))) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))))) (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))) (.fork (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 8657575985)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125908377247941) (leaf 117111747289221)) (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967))))) (.fork (.fork (.fork (leaf 56629748359175) (leaf 56630687948871)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (.fork (leaf 127007083520135) (leaf 127008023109831))) (.fork (leaf 127007486173319) (.fork (leaf 137221566992414602499211398) (leaf 1646665)))))) (.fork (.fork (.fork (.fork (leaf 44535120453701) (leaf 48933703852103)) (.fork (leaf 44535120453641) (.fork (leaf 48933166964745) (leaf 48933703852101)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 48933703852041) (leaf 57729796874249))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 128106595131529) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 44535388872717)) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028331806791) (leaf 52232238784527))) (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414)))))) (.fork (.fork (.fork (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131405532717255) (leaf 122609439662223)))) (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366))))) (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 62127843434573)) (.fork (leaf 62127843434569) (.fork (leaf 62127843434513) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 101553310987325458780586000))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972254741) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 121510330671253) (leaf 134705007206549))))) (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775721031) (leaf 65426915254343))) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089448598) (leaf 1777753))) (.fork (leaf 48934106603593) (.fork (leaf 48934106505241) (leaf 103972048137830297449857048))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 136904298930391)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 136903762026649) (leaf 136904298930377))) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))))) (.fork (.fork (.fork (leaf 68725718491165) (leaf 105180088500219139439820828)) (.fork (leaf 105181121531399715726983196) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 139103322218701) (leaf 139103053717709))) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 105785658228184424664121374)))))) (.fork (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699579599) (leaf 122609976598687))) (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))))) (.fork (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)))) (.fork (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))) (.fork (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))))) (.fork (.fork (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328477483107)))) (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 134705544192197) (leaf 134705544192165))) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65428391780451))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))))) (.fork (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 135805190037703) (.fork (leaf 127008828350631) (leaf 1908841)))) (.fork (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835915977)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 147497805479605312215908520)) (.fork (leaf 1925227) (.fork (leaf 61030211084387) (leaf 67627280851043)))) (.fork (.fork (leaf 67627415068771) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026732)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856913489))) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))))) (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771)))) (.fork (.fork (leaf 67627817787491) (.fork (leaf 67627952005219) (leaf 67627683438675))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))))) (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727329300533) (leaf 68727329169461)))) (.fork (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905641205941) (leaf 136905641074869)) (.fork (leaf 139104664461493) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 136905775554793) (leaf 152334099125940578825207992))) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))))) (.fork (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))) (.fork (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411))))) (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))))) (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415)))) (.fork (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 141304358969537))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224751809)) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 4210947)))) (.fork (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))) (.fork (.fork (leaf 4276489) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4325657) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4292897))))) (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4276517) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4243773))) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4292929)))))) (.fork (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4227409) (.fork (leaf 4260177) (leaf 4292945))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4325717) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4292957) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))) (.fork (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4309349))) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))))) (.fork (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4292973) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4211067)))) (.fork (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755))) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292989) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4440453) (.fork (leaf 4424073) (leaf 4473225)))) (.fork (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))) (.fork (leaf 4407695) (.fork (leaf 4424081) (leaf 4456849)))))) (.fork (.fork (.fork (.fork (leaf 4489617) (leaf 4506001)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4522399))) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473255) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059))) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4489677))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538829) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4407775)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))) (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169)))) (.fork (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4440557))) (.fork (leaf 4407791) (.fork (leaf 4407799) (leaf 4456951))))) (.fork (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959)))) (.fork (.fork (leaf 4489727) (leaf 4522495)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))) (.fork (leaf 11678081070) (.fork (leaf 12080021515) (leaf 12080734260)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 745483) (leaf 1794059)))) (.fork (.fork (leaf 1138779) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (leaf 9663832080)) (.fork (leaf 9866182672) (.fork (leaf 9663963152) (leaf 10939924496))))) (.fork (.fork (.fork (leaf 94567664025616) (leaf 95667175669776)) (.fork (leaf 98965710602256) (.fork (leaf 100065222246416) (leaf 9664159760)))) (.fork (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))) (.fork (leaf 109960827043856) (.fork (leaf 112159850332176) (leaf 9664421904)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 286739) (leaf 1335315))) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11543928876) (leaf 11677319187)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 1531923))) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))) (.fork (.fork (.fork (leaf 1990819) (leaf 95669054717996)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996)))))) (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 13087653934) (leaf 109962840309806))) (.fork (leaf 112161863598126) (.fork (leaf 11677687854) (leaf 14698266670))))) (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 12080341044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698315828) (leaf 123157382692916)) (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 12214558774) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683)))))) (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307))))) (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 1925315)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))) (.fork (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))) (.fork (leaf 16309092424) (.fork (leaf 13690953804) (leaf 14698512460)))))) (.fork (.fork (.fork (.fork (leaf 123158993305676) (leaf 13691084876)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635))) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))))) (.fork (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x85a9b14c2ca43b2a28310fbd4a8a63f260ccb04ed85b4c194a1f25054c490a616520d41067d8c0a616760d3a9014c2dac141617cb056c4df263ef61efb05948af263cba0a3104b448f26169217b905dc876a43ba125c984f987bca739309f30f6d4a7262da60a0b05ed4872613e6092a9f64c5c8c159a0a629b64c2d242ed21d6906144ab262fe60a9a9964c7774462208a314444b3263bba085312a485c5419f209d911a4829f470920c330ace85f0c3d1a15fd0f5948d263bba0ca30fa685a0c2af125498eee876545c920ca30fa685a0c12f12e498eee8214c14fa384906198b6242b4a0a3504ec8350410c20c789c24c2a8c3e9a15730630859b42f692f898fe185a643e712789840082fcc3b962fe10f4048e263cb20d449ec4c573443112d8984298567415661e8c9cc4c226c167929898bc188622631317cd06564862652c230e115708da261516158b04f98282c11361edb0fad8904259131e8b18b8823d249130b3d1c44c27cc113528898541855ca611317f30f454822610a61ea315884bc2610461eb29b84c5fcc4e131dcb066c4ec2618f62eb10f9d856747a1317a704ee4b4265c1209e105f08350452130d3b18f88842616763e09867d82ca25c132809125087b74129215a70bd3858ec3e761f7b063d8902616521fa906384a02610a63df1059487dec2df6163b065d8569c3fce33f184ee8567440e13df18b34831a418e20949043d8a7c616761d7a98f8c214c14760d3b0b1d82cec2b4e0be710188874265e31ddd05818340c2ae52cf1842987dec2df6163b065d8311c2b4e1fe70eca827743dba159d19184adc63cd222310eca85674128e09dd065d87e9a72e308f514b8c2d6c62e317f30eb5485c63cba09689f38c2cf42d8616629b38c2b642cc63a718ee585fcc16b5327194c08569a44e30b290fbd85bec2c760cbb0ad387f9c3dba20718b2e830ca7f630853067d8591c174e0be710e882ca43dba1e6904ae876544b6316b306194e6c6117209dd18d8cdf84120d21b1859d8591c3b292eb1842985eec18f6163b0f9d87dec2bce17a70594830cc12ba1edc9c58c23d451630cd905b58282c2f953f318b6c87ee25e630b3b043d4dcc66da20b3b10e84ecc613ba389106464ccc6127617c69198c5f041a813d31842989f4413ba1edd0ace888c416521f7b0b7d858ec19760c470ff387654646309730619488c610a6095d0f34830cc3b2a15e71418c58ec188d3031859d82e9a40631edd0ace8bf4612ba0c329be8c7a7449a127d18ad385e9c3f4e163b0f9d832ec3ef60c7b04a382ca42ce20a690eca48746174e0be71768cb00413b936d18eee8299c2dce0a7d1968c764c160617929e68c29e43c0e34d18b1d82c1a49a316f310684e34610f60cfb1868cc4042ce120d18eee827742b4e1da705d3858ec12760b3b04338229c2dce17930ec982c0c14fa0a5504aa832b27ca3080105a487a04185216a105b487ac264a315dd0fff82df416aa3051064e83144194a17329828c2d2411520ca90b994be463f260a050f71878cc75212b918aee8a6446b2217750bbe82b626b231dad0ad6821ca73230b5505864a6462bba1fff059e8780c2eea0b6d054e8ea462e1a1ed49548c2004169216110f0882ac259231f9311e08bb842cc538919bf085f1a51231edb04f98272c11b13f118ac8830a25e230a9b0bf98576a4e2315e71d88c58ec2b4d2b118f998308a66231799048148c462cba08a30fa64b44614660c329a88c27cc4a2309cb066c4e4462bba1f930f798e84461c13e118aee87e4c189629611d08c27cc3c8609431840488463bba08fd0f7e85e4a68230a6505dc49046478233e09c08c200468020b489808c5fcc17e5201184008258454812fe185cc833626fc3093b0ed349f8612761e869df0c58ec57c30a3b06a04cf862bba1f931cf08250c6dc22bc10b694e7862bba1f9304318298c3c862ee18bb985b4a6dc315dd0fc98250c50c12ae1840082d245ac21e810468825843d6222a10fb4830a261c315dd0fc987bcc17e60c0b04f985fcc1416155b0aed87a6c78c12d6185a485d84594222a106144a5862bba1f9306258592c129609f30bf98282c2ab60a9b05ed8f186478216d30bb98af0414c62861849182cf260c309b10b6082b627f43085d0f6e4be863dba37a18f2e82ca24f4316e905944ee86169215dd0fc98968418521d7f0b29886824b4315dd0fc98757c3ca621a1859e8248c10c60a63040a826c42d221e9105e148a8616d20ad10f584b2863ed20a9104d84928612f61d7b0b1d82cec2bce0ba71790cb0043db937218ff1829f24e43080105a4857743f2632210f408234412c21eb105b487da4102a166305318590c12460b3d0ba987d4c18513221840082d242bba16110f0885f5c146e16b1059e8205412460a6297e0c2d243f260bc90be485b4a5783177305618598a47830b7305918298a5b830801064d87a6c3be60a0b050d8302c64821e809760c57742ec216911ba089904167a089b04f982a2c1456155b0558826c4102a15e50531826e46c0137418aee825ac3ad609f30bf98226c3d160b5b059e826c43d8608150b314c50612920d4904448b9062fe20d409b20c7a7413b926418bb08335419e92a418bb087a02648308010f9a85eb42e4208f49a20c77cc3ab524418ae887a027083163b0fbd4a106167a30418f4087a6c14160c0a97c0c5b0c1219378185a08fa0416760d3b0ebd8350412921fa10684879c42f7629818b1d8c6063ef60b2890c0c5b0c10c53e8185f38b00465013681869d875ec1a821f0904a44ca0610f60cfb05d38b2063ce21edd0b3482ca27103156505944a2062c760a3a9840c556c10c520818f9285d1418292f01869d875ec12920d490f848cc0617e20d409180c2de43b713d01853282c8c10f135018ae18329412713901867d8a4063ce23101851882ca242030b290be8835025c031ec3049c4d8062ef20c389300c33ec2c8e0be71600888063b2a3c0185b282ca25803300104294d0063d020c2905f985fcc2c953001847982bcc1865) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cb054d8911415b121158ae1828e27c2b08010f408e0446d8a1ef29d0acd4443de52a158f1182cf2642b09b104c888c12782b15db135c4b0561516098b04f98202c3db6086b135c830527fcb1f23056187e8a6fcb0c03053149f962bba1ef305f98302c13e617f305058272c2ab615db0f4d82b644d720b3d0ebe8598a6dcb1ef305f98302c13e617f305058556c2bb61e9b135c8f9c271cb15dd05458b01413e616c31cc44bd9660c21e809bb2c250c10c52765858c85a446bf20ad899b2c7774117622a5065d8210c3f0639658b33829f252cb17830ae68a2c42ee93e658b8c828e25ccb1df30ad54d99674ca35a49332c75843d013a658eee8214c18321e190bf682ca43ef608fb0b7d858ec12760cbb04bd85a1c2b4e167b0ff382524110a1edd054485f8c6c7135a592148bf14618939a5840087bcc524a17210f404fa962bba09cb1f1289114167a17190fac4ca9642120d3a9152c28ec1a7633690b1d82cec19ce0be717ac88742414b3725045b833e4196d3725857c85be4195d3b2584d5856ac13e61df304e58326c488a0cd89292c3364565229258b95826ac13f21d849f12ca89410012e25853b82be419dd26259ea282002744b21c904e54a8961936169b0f4d877cc10160a0b0ad5822ac181609f90f40878243b092fc594c0825ea6f8b0b290fbd823ec19f616fb0b1d824ec16760cbb04bd85a1c3b0e0d3b0ff38fd14618a0d409b62c27cc132238f89d62c26843d012ac58b4988e22658b1ddd0ef6827743dba2f591262c7e0c10860a7c9462c204c14f930c58bf682fc41a913f458eee8214c18320a190f0c822142c8a17e315dc4f5163de635190f404d5161896164b04f985fcc13960bf31f22c33645c8b08010aee85e645fc23c19059e4c9162d260a7c9122c58b4125a1e330b4e4d1163d860b3c9222c57742b0632789422c20042bba15610fb087a044ed20c0b0ac182e0c141623858f4d82cf27b0b0a0b0f4d4b6163f26089b054d827cc2fe6155b0aed88f0465d22c909b42c2c643d0126858aee8b8144d720cf5047a8598c2afa3e049a42c7cd43d0124858ef98286c3f5928858400833d411ea3905046a87cd4608127058abe8ec1610060b3c9582c86245ff22e049182c7ac4136222a1046885a44702139058aee833d411ea1f551f02c5cd416792e058aee8760c13060b3c9d02c7d4418512a058ec882b84136208151c5c4b0161516158b04f98282c3db61f5b113c480162fc61eb29ffcc5b443d612ff9844d82a6c3d3609f30bf98282c1516164b06058ab826bf31dcb1844826c273f31ddd0f5185a4c51f20a7d0bf18219c2f26163b0f338310a65f315cb0ef9858aa79f30cd90b698e724139524f984f98e3e6151609b0947cc777410a60c930b498bde618660a7d05f382cec14cd2b79842e82b7266f33d3910e848de62bba1dc30ec8826c41516158b04f98282c11361edb0fad89ae418c616630bfe8c9e617060b3c913cc9ae42cc53c7984298874413ba0b3b0ad38db442c7617e30af3830ca5f7327e10abd4dee617ce0c3305d38b7a257730c9306194cee612561edb1e8085b4a5b731ddd060c878643e0939b9842982ca42cd2095d0638830cc2b3a0b50935cc7e4c16e62ee0955cc7b6c2bb609f30bf98272c4f120b19056c4e2e63d9a1dc30eaa8dea24173163b0613835325e73227104294dce63d3a088c939cc77b466713b39859a87a0256732019063d4cce67d021ef51e9cc2cec158d2d3986238791c128e163b0f9d832ec3ef60c7b0fd38b2026c730c5d0619498e62fda3bd91f6c8c8e63d46097b0ebd82dec2ef624a10b1d82cec3e760cbb0af3887442ace09e710ec4ef663d461f7b0b7d858ec197615a70f338339c3fce1edd04ee8876618862f589f6cca16412912ed98ee18598a6db333f10f6e49b663b860b5b0b314ab663fe23d58996cc23844ed122d99c6c876546bd208450bf18764a71b3085304d285c1418660c930ec94bd6610a6179305c9822cc56b30a7306194cd663b2a090505224f5663dda2d5986a48a7c47d012559938c8350272b30a3b0b1d85a1a62b30a130be187aca7cb30cfb0afd885c41651265984b885eec2c761f7b0f7d82ca42aca0b0915e4491663d320a3504904a16616120b28982cc30c41651205993548598a7f330853048e83474107e0c9f040f833742d8a303117804b66645320b489accc579c17ce1fe70b1d82cec1976097b069d85bec1a820b2905f882c242c9122998fb482da418512c99978082cec19f60ba705f382ca458021e5d0f6e4bc6612f637198b1d8561a4e330a3b069d858ec167617bb1c804f4662b3a0c32968cc9284129135198400857743f26092b044d82cf46dc20d43129487ee24c3315dd0fc98790c12861fa2910cc30b42da93c19999487a0258330d3b19b482cec3cba3e08940cc27cc12d530199cb88598a40331f3b0bd34ffa62bce0be70b1d82cec2f760d3b04b888fa62ca20d409ef4c7a7451d12de98b2e87b726bd308530ab28759416520c3310f4c5bec19761fe69774c58ec2bcd36e98fc987f2c3db616d91974c570c2da522e9849c87e8c59d334410b154d3a619421e809274c5b4c13861ed49474c2bb413aa29689074c5fcc3b960ad897b4c30a418ca0c1493b4c200472221e8095b4c77e43c893369851d834ec2c760b3b0ad382f9c5e4139698b6c88c0252d3266913d08874416760b2706538b1a24cd31f7b067d858ec16761f2705938b1a62f9a0aac9a34c7ab47e521f271434ce1044f413069850587d6a40d309f311944fea63d9a16c31bd4c33d452e216629dd4c7b3419ea2f810ab58f6a63be60aea96d4c76e4177217230ee84e6a63f260b231b708bc442da53ea984958226c6dc21fb89354c27cc2ab53aa990e882cec1a760d410b28825c42f760c7b0b1d87cec2bce17a717684fca643a21ead1b94c2cec194d272984188350276530d3b06a04aca613e609ca9994c326415b1232984e582b627a5308010b50826843b712529855082ee2725316a10ee84a4a62fb216d905e187f2c13e6) (ReplayFast.packedGroup 6 0xb3d04d88200c2b16306905314b2f6667a0a629a5ec57743db615db04f985fcc2ab60a9b1f384bcf612620c789b9ec797415b9273d859e8588c14c52b3d8f76888f2667b15dd0fc98348c3c4616d315e082cf2727b0859059e4a4f6793a0b290fbd85bec2c760cbb0ad387f9c13ba2ddd0f6e488f63bba35dd0b2a87954117e0cbd04de877147f620b3b0ebd8252477b20b29063487ea447bb1edd105c8569a5bbb39ad04294d7763b8a31dc92eec5614182939dd8f4e830d4155931dd8eee87a8c4cba2a5d0ef4828642c320a970ebb8233c2d9e1fcf049787cbc115e0abd0ade87cdc7f6208f90ae682cec3af6096704738252453123bd906218593c16520b93058485c2450593e5d863082d325cbb1ddd1a4e8214a4cbb0ce71c4e8a60254bb369d195282ca43ef608fb067d858ec12760b3b04bd8569c19ce1f6704a48352413ba1edd0bf887cb41a8236810444896763bba08530bc98764c16061f6305398264a6d3b1ddd04298e274793a0b3b1a4e8fec2793b0d3b0ebd89ad2693b17630fb18764a713b16e704f382cec19760ba70bbd87b7418d209489d8ec214c3e260c730eac825e27a3b3f2d0b694b4761376097b0f038569c19ce094906a4827743dba0c69195282ca411f60cfb049d82cec3ece37ed0f9c858841a8236810f96822245fdb09930ec94dfb618421e9d0ea84efb614761f7b06a082ca41a1209490ebd82cec2c8e0ba70eca879a43db93eed8f038241c2c76093b0fbd855ec148e0b29156a8252259db1dc512764d3b63c420c8c9276c777410a6336d163685d8c3ec616f30bf68ca043b260b3b0b734cdb63bba0bbd0bde85bcc2fda3281059d834ec3af6094906a48f6d42f760c7b0b1d87cec3ef617a71e36c935416512c6d842985bcc2dda3e8119168b56416761d7b0b738b43412921e710fd482ca43ef6163b0ad3827743dba39ad84ce87cb418660a730ec94fab67b6a09489756cfa0416760d3b0ebd8b56412922d0d1eda4f2b63f520b289656c2ed419460b4c9256c79c456aa27289456c79743eca3d190b6e4fcb6138616629796cb56412923db51d96c214c18f62eb10f9d85acc7a112d2d8fe1829f26a5b0a3b0fbd88402725b17950fca82dd2625b080105a4824e4147216110f6c498b679ea36289d16c77743e061d589916c579c3fce163b065d85eec2b4e16fb16404a0b61326302d842985d9418e60a73053c87b74779b3b1105834af3613e617f3044d82d6c2cc60a630b618a852739b0aed0edf4a73615da1ede98e6c579c3fce163b065d85eec2df623b49d66c79443b492acd868c82f0a659b09d51b9c48b362b4e09dc9e66c59741546174c9a66c7774143216190b27858c43ce228350b3c4bd3619861eb29ba6cb55411320ad89da6c7c643d012b4d8fc9824ac3db616d30591829943f71254d96008e53613ba1edd18a6c267440e1214d840082d243ae2177105024993610ba08ed0f6e4a9362b4e17a70b1d87cec18f61e7105188c602709b1eed1f4082cec3af6094905848ae34165221e916004ae3616521f7b0b1d8bce42b4e3ff49ac6c219c2c761e669cc6c59444ab1298d99dc87e4a631b2d591f4082cec6d020c21132c49a362bce1fe70b1d832ec2f7616fb14804b23616921f930412857e2711b1edd052e82ca2611b084d0f91482363dba3f0d9d8887dea5e1b1f790fac4dc3610a615e70b0b8e3d2561b32a5052e8cda2461b328118148abd25a1b0c7b175887cec133a3d089486c2cec6c19310d84298591c17ce2e750eca4d836150e0b870efc85912541b0c330fb287652441b0ba5060a4f03610a60c4704a3858ec197615e70fd38803618663ff584ce827725feb2cf1059482d9456e221d495fac56cc14c533f58fc9824ac3db629b496fac7b6c2da535f58ee18bbd24beb1e7104b887f4447d131f58f6d887d64d520a629f7ace6d43db52ef58b318b3a4147126f58f328305275eb083111f44abd63ce22b550fe88350279eb0b650618876544daa1e709c7ac55cc186528f58fbd85bec2c760cbb0ad387f9c4eeb36d904294edd63f2625550fac8272c2b9609f30ef9824ac3db6162b18da85b4c194a2114973ac5694186536758aad8598a4ceb162b1a208598a54eb0b3b067d4c9d61a761d7b1e3accb541a812c758f848350268eb1ddd0429879e42cf20a150bb28256418660a7d0ace8c562776b1df305554aed610c21fa104bc48ed660b21e709edac79c412e21fa1061083502736b09f306554a6d62da631b585918d042436b1e5104b84fad63f260c15112a82ee24d6b094906a4834245c8132b584a4835241a123300965ac214c10d21f6504a4825ec3af6163b059d8579c174e273586198267415b92b358ffe82cf2666b08010aad82d6c3eb609f30bf98282c3de60c4b0eb58562c78692e358b698d8d65e220b3c931ac2a843d613a3596cc87ac2546b157d059e4c8d616120968911ac24c412d13c358f40880445b322435847a85a843d6128359a6885eea606b1e710bdd858ec14761efb06a08342412d12bd58ad58ec943be615f3142a4b7567f620b3b0ebd8252418d2086910eac7b743b2a1fa7065d8251a4dab1e470f9d831ea55ab08690eca4cb562fe20d48916ac77742bea38d5047e829f249ab0c690f6e4e3563bba1ef50b81857d241ab0b4906258a95415a20c2893aac5b4c16461fb895aac294412e1335586a48a7c443a13d559b7087e8a5aab08010470899924aab17370b7c8213a52ab0b170b7c8265a42ab08010aee85e543f2a1edf05708a59254ab1fcb04958e5a244ab0b23055285b4a58ab0d370b7c87dda48ab1eb70b7c82aba50ab08010f3082d843d013f959be28d9925f2b3d8512224de5612f61d7b0bbd858ec16760cbb04338579c174e09e719624e65610020b490f798312c7d2b3a050f404ba562bba2445056c8b01414c60cd9114ac75f4792b0c03059e4b25610ca16d29a4ac231c158e16c70b1d82cec3e7608670af382e9c3dce32c49d8ac30243f4a1d84998ac5e0c2ee923158ae687b7a7a2b0c4b0b25827cc2fe6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f8b063b494ae3ffe16f30eff4a4ae10a61fff1d1582f4c3bfe17ed1315c99745cb93a2b8af68214c3ffe34cb040e824741a3a1ed70417855fc5b260add0ad382e9c2c760b3b051d875ec1a9235cb182982ff44f8535cb8400857744f8628a305fe85afc167a17f1044d835043e8a09f306908272c12d630730f404d32e3bba1f930fff8d22c14321e19054b87f3c145e2d931bc582d3c1a26354b0b694f52e14c63a7111914d52e162615dd0fc982cf411360a9b1649827cc2fe61dcf04e585eac2ab6164b1d848598c166615c30fa28313c436a1f371fc5cb6644bba23229bc5c7e4c2d0a298b18298784c2da60a3312c58d7a42c89258b85c382cec4315298b84a48bc641289218b867d8a1627d17080111918a154118a09b1046c87ac42d82399504c882a6269170b490aee87e4c3ffe319316f983074143a161d0f0e85b5c12fe1653055f8982c17fa1ffd05018f94c14c609490aad8202413e60c1b0bd64982e2bba0b3d044d82a6c13e617f30515825ac19d6085b0aad820ac49062dc10b3187fbc7c461ed90b6c8de0417b22ec10fdb4b7ce3f261fff16c989d4c1a2616d305198decc75e61dd7167682c5a75e715dd0fff8cdcc1a923e5305fe82cf411362c9304f98272c12d6155b05318edcc68e61ebe9db9cb9cc5ab20bb699b9cc5cc7ce60bb719408e5f45d623973859d834ec7b6931738fff87afc7ce70b131739c5774167a089b1649827cc1396096b0aad8298c68e71f4516aa8c1cc510a3dbc9839c200411c20cf50ae082b626f6708010aee8fccc11f60cfb0b7d824ec16760cbb0f0b89f0c3fce0bfd059e8226c153609f30bf982a2c1396164b10598b66471661e810fa28898a71670801142a87d1460c120b39e9987d5a7e6715dd169987d5c16260b3d044d827cc15163d3385708aa425a6715dd0fff8c0cc3d7e3d891b1987ff41406377d12a94d8ce2bba0b3d044d8326c13e61df304b58556c3cb625530531824d43e4530338aee8f34c6fa624d306a44df4e47a6094904bd858ec14762e4091e9c2c4c2bba0b3d044d827cc2ab60a63051182ca410d20c691b86858ec2b4e0ce7056e87cb43b253cd39a698d04c129134d38aee8934e12f63e530b1d82ff42bce1617059e87d146dc52753982982ff44f860b3b067d8894c7ca6215304a44954e3ffe1dd70f5f8804411e921539a098f1d27ca71ddd04bd85dec2c760cbb04338279c678522538eee828ec1176163b065d8339c2cce33c29829c57743f260b3d044d8326c13e61df30aad85b6c14c615b30b894b64e2bba0c0b1e7e8282c3ffa238498c9c7ffc51463b63059d833ec17ce09171df1825247f621dd717894b24e2bba1f93068982c4c2da60b3d04e18816411352f1384008a04c48263e1314898350416821e8105948f3f410d20c6918094a44e3ffe1f091fd882a7a7c2715dd130982c4c16792613840087a6c14160c0b0f4082d0458270d411a09c3424165124138fff8fec412fd281386908f1d260271f9304298288c2b661573168885b4a77c7177b16f1832ec3f0609e705c94b78e3bba097b0bbd858ec1976086704f3829f410860b929b71c226c153609f30bf985eac2ab6164b0b318298c144639629c71c57743db615db04f985fcc2ab60a9b159a8298a76c71ddd051d822ec2c760cbb06738599c498a0b929cb1c7e4c10a616d316cc828cc16660c33060a82e942ae6095d05944898e100215dd0fc98214c167a089b064d82a6c13e61df30bf982a2c2f56155b0f758796c2c961f6b0aed8598c14c62d990b6982ccc13860a231e918305414661df50f5882e942f4a0c330450855cc3e460b9d04264a28e2dce27c30fc182e4a7e4717a5043c4bc8e2bce1fe70b1d832ec12f616fb189148c8e50aa0cd89e91c334411a21f229a91c58ec1676097b067d8c48e660609489091c5a4418713e2384008c88c19ea174104608343468453223840087b042b8217551a11c2f0c164a0c389c11c2cec650128239ac18c08e196a086c9011c5eb4173a27c3181887b724f871ddd053385b9c67870a7d05c9833f43b252dc3853e8d70e2c76086692e1c26d41a8139c38aee8eb0c2cc6155b04f98306c11362c83059e4eb0e2bba32431fa18c30c13b615db0ef985fcc14360a9b17214c30e3f2623430b694fd0e2bba1f930b1182ecc167a2485064d4cd0e10ba370291a1c270c121e1e9d19aa8874416760d3b0ebd82b1c6c8609489721cd40c1679364384ea85fc43dea2a43863083502648715dd0fc987ff42b660b3d054d85fcc2bb616d304e18243c3d3a09dd10e88569c57070b3b0b1d8f27463013d838fda85bcc5a0535838fce87eb24b071f9304878ea0c2da60b330b19828142dee1e9d1c7e4ea0e72061f929541c7e4c1a6616330f164f20e1a4629029641c200c74f934838b098920e18261ff10ec98352413ce0cbb0bbd4bc0e2c76097a9b81c8234760527038570834da7607085d168c8cc0e2e120b289181c7ffc2d3a25029681cb3b4567935038401821b24a071e2d0f6a4e40e17661fac9481c270c2da531038aed85b4a420708010aee8ddf479fa0a63067a823d42ab60b3504f987a0411360cd5059e4e00e10022d99199a87b0413613ffd8f288b4225ffb17f305f98b5524ffb2a4d04ee4eff63db615db04f985fcc12d6155b054d897f664fa0a629cfec7bcc17e609f30bf98556c65f92efd900885d8417e633350bf98cbf6782a1662917eca9343db93cfd8f798a3f417e534fd8f098240a49fb3e05047a4e3f63fe23354947ec27cc2fe6155b0aed8f5f25efb1735047a4ddf612d61d6b04f985fcc3db60b5b1ebec9ae414c52d7d859087a026afb09f30f798b55272fb328114f88252262fb0b3d1c44825aa7cfb1e2306918a9f26cfb17a90614499f664a235009d3ec7ff410d92a7d9a5e85b4a64fb15dd067a89c1411e92c7d8aee82a2c18d6096b04d8833d42afa160d0f6a4bef610020cf518de87b0449f2089a99dec2cf42c4616d29edec577419ea08f50f6a8200c49120c6a98dec20042bba0cf5047a899043d82) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e91fab8f35c16760d3b0ebd85b9c3b8a29d69aebca89c1a92307b04a44a75e41ae160f1173827cc1396155b1d8d857742cc2289716cb48b5e5df617929e6bc214c19f60ba705f3887443dba099d1dc34835e544e2c669fabc57743ffe0b73135c8276c3b8a1df3050d87c6c68ad2d578aee87ffc674e09e9142b82dcc4d7209db0aed877143be617f3050d87c6c15360b3d05fe8d15e59ce340705018d60a50af15dd198b859843b8a359705fe8989c512e22e704f98272c2ab62d979bf2833626b2f15dd059e8226c13e609cb0635825ac2fd6091b042d8556c11b60ad913138a25c2cc60cf515418755452cd28978ae687b341a6e090f05f08278451ea0d4118f882ca2662f15dd0fc987ffc3b8a2c670b078eb9c167a089b064d82a6c13e61df30bf982a2c195617eb048d8556c14361f1b0aed8cf9c159a1ecd17f3821d444892fe78fc987ffc10da17ad0ed987e7267cf1f931ec18298c2cc62a831cd48bf0419ee15b3057c833e44b060d37150287dda75cf0bfd1a73827cc45cf0c1b0b9a8b39e700e086c9a73c577413960c6b04b585fac1236085b0aad8236c62ce0cd9056c8300c3c061fa3053187dd455061ecd14b3cde9c460531678fc987ffc15c20d371533825d43d9a22449533cf60c14c60af90491833da58cf37951a4a8931c12920b3b067d82e9c78d93fa7853e87f541a8137a795668578a4f4f0cd90b018780c10d933a78aee82f742cfa15dd0eee8bb1c13d23b270bbe87d5416fa0ad5056c8583c121e15cb1623877cc14fa0aab0ff5858143c5a16f70f8e8271443a23c79059d87c4c51453b278aee8d21c3b8a2427104387fac3be615cb0ead82b643afa17190b3187ddc444e26278b078cd94544f1de10ff083502444f1ecd0ae68243c7ffa0d369213c57743b8a20870ff5877cc2b961d5b056c875f42e32166312e38583c2b9a0d37162a8b3b24b8f1fb51a4a8a31c1676265d05338b7ea5d8f166104f48ae1c3f6a3c471b2387714690e28c71a63c2cec498f0a670b738b7ea518f0ba710e887b743e3a0b9d0b168b81c2fd61feb1623827cc3be6090f0b358306c3ab616c30bd687e8c2cc6158d055a4d91e3bba1555056a8e354121e2c47053e4f11e3b8a34949623c214c10ce0a670b1d82cec2b4e0cfb05f3887443dba27878ace8ee1e5fa20b2895c3c583c15c21f55069b8d21c450e0b3b0ee28821c6da2081b05718202c3b362a87162a893b2550f17190f6187df2450f3281138387b0c58a93487935c87b6c3b8a09f30bf58821e2c5a092d0f8e82b8c6e61270785d3887443dba1f1d05ce858b42fd61feb04f9877cc18361d5b0bd6829d42cc52e078eee829f45df638d504fa855543c6a162d1dad85eb2680f0cb518118e01e2c2620229403cbbec13e930078ae1878e2400f0a7d0fea8970a5ff71f990f404dfee66ca27fb8af085f841a812bfb8f8c8226447f71e81062c82cf25bf71ddd177d8a28c73f7179304fa857d4150615fd053e4bbee498a1ddc9b7dc20042ac21f610f404abee14fa1de3061948bee63360b289e7dc2edc3d9a17b69a7dcdc2416b524fb8fbd833ec2c760b3b04bd835243fe217f11b4087bba76f71f410f404adee7f62397d16ac8ec2472e52d7b9f408b56472fa0b3b069d875ec7b6a3e7b979685eec5baa2980933dcf48c3d613a7b840088c8c50aa1f9917b24f1ee13e617f304e582fcc15362f3a943dc29641205307b8bf88f2741a820b29063087dec3dea163b0b9688b3247770b0904b28d8a25b773cfd1ea54d6ee776a15ca92ddc2d243f2616d304ed82f6c3be60a0b05a58252c6cf93abb90088ffe25577168f0b7b885347dea2fc0965dc20042bba374d16aa82cf419b20ad9062c8ed325e7715dd12ed88c8c50aa0c59056c8226416793d3b857e85e4a5a770b4913b4827441851393b8fc985b4c735231f4909dc25943ab21678971dc788c1a6a1f8c931dc2f5414f93a3b84338d48c14cd323b8bfa8233244770cab0555827cc3be61ef30ae58976a50772fc506a44c0ee3f0a2e6504ed4ff6e5b86097a97edcdb942bb937db859d8da024fb708010aee8a1543d0225db19948787c143e0b3c92edc200450aa1e810f8c82b6243b70b490fc9830743c3a17bf17cd82eba55b71de3110887aca45b71ddd0b4982e4c3e060944926dc5f8c150938db85458272c15b21f191c0882da47ff1375b9968877724eb73b11051d4ed6e183609f30bf54cd6e100215dd044c87c645081355b8b398264a4ab71fff04cc832e43f5e09d905928346449361e05051182aac68820a62912dc7e4c17e63cfd0bf98348c6205385b8eee8ef8c648a1de3042185e4a5f371dc30b3188e6c2e193b9b92fe8598a57371663058688e6e7b521d5a9ecdc28342cc52d9b8fbe878143b36080b0f554a66e7cfa1f9298cdc214c3ef616fb0b1d832ec2b4e1fe70f6e827742cba25b09e4dc310c17252c9b8bb2834c269370be306194926e3e1208610b3c8239261370d4917dc832127e373fb1178dc997416761d7b1d8dca4f41a912b1b84298591c17ce2a0c9e8dc218415112d1b8f2e87b742b4e0ba70b1d82cec184e1d7b0ba687ea41291261b8eee8214c3ffe16130ee28e38c54d61dbd0bde87f4c16fe09ff1d7587a7c2fda16f312f582cec19f60ba705948b24c14fe1e9d1b9e497ae793a0b290fbd8b24c2c760a7f0ad38d9026dd717f1160949bae7dda17389d75c5fb42de63f6b059d833ec2c8e28eb1275ce2043b2938eb99b6859da51d70a1511b58862c6ed53f6b8ebd8cb546d01376b84a4825ec2c760c870ac38ada246d72f01059d833ec16520b0904a4825ec2ef6163b065d8561c13ce1e4506828764a54d71fff1495894ac68d616f304bf4d1ae3ffe2d93183585bcc2afd306b8af685bcc5f553fab995a82ca25f571fff0eeb8214c3ffe0cf30fb9830cc2bce1fe70b1d832ec2f76097b0b7d825244d560b131b55ca164153d26ab8aee87e4c3ffe0b3d18298226c15360d131649827cc2fe616d3043f8272c2f56155b0b258598c166615c30fd787d14436a) (ReplayFast.packedGroup 6 0x50418400857042d820d0cbfc0cb11c95015f818ee58cca44f114f818f6185c646ce1578185708b5543f6e1ef3060585be415f209f3050582ebc2ede155b0f4d9b6062cc60a630f618db82ab030d35171d823d4503216eaacc0c200411361e9b04f98282c1396096b060583364dd0308f518398eb12ed0315dd1b7082cf414c617991a7d56a06172678810bc952a066c823cd70ad382cec2c7616e70af39b20617264c81b84085e4ae9030b3b05d382f9c4ee944818ee182432f1031ddd04298224c15262afab840c777410a61fe305f1829f43e260c32b780c777414ce16e705c985e4c15263720bd80c214c79ae264d059d8569c2dce163b05c985e4c2bce08931a4d5340610020b49044085844122217d7051b8265c19ae1dc30f1c828ac2c5609f30ef98226c3ab62e050b31558062ab60b5b04f985fcc11361dcb165d528061692089b054d827cc2fe617ab0b258db245ed14c0192228346411360a9b04f985fcc1456155b04158c4b42e460c62b000c598c14c609c314cd4bffe559224449bffc777414aa16550edb89ce413bd23ff9cff87de41a9e3f3f04b28293a73ff08010aee82fa42fd208190fbc8c2fa6dff0b490fc982b842eea096b0ab5875ac16d6377d04f9877cc2fe60a0b0ad98312c13561dab0f4587eac2f960c2916cc87ac4182a0ad90ad485a942ff22eee98bfc226c3d3609f3050582a2c13960c0b189f4a9fe10ba1db50f36489fe462a15b69e3fc312c2c9609f30bf98272c17e60a9b135f481fe10a60b290b7d832ec3fce0c3315dfc2f8c133a0cac91dfc33ec3e0e0b2905b2830c43cf139bf86738279c2c760cbb0fbd85dec624536bf9e008c4324d7f15dd1b7d8aafe19b2393d115fc200419b2332917fd4d2fe1896365f04f985b0c6ce930bf8fa28dcfc3eb13f3f91e089aa45abd373f8fc98272c3b9609f30bf9826ac16b62bf505c24d4fe3b221dc315cd4e4fe3b5e0cf905b74c4fe5b323a7a909fc7e847cb93e3f8f2e828c45a3224a10684835243dba33690bd3835043e760c21063d831c2507f15dd0aad82d6c13e617f30f798226c3b962d55059e8216419b13ddf8ee58bcea5bbf1d990fc24d77e580225df85f387f9c16760cbb0b7d8fb7e793a0b28976fcaed45c8136df9be7875ea4dbf158b1c728282c2c461f5b05314f37e478226a915a64d37e2e6e0af905274e37e10022323142a898d42cb13f5f84b288eec3b2a094914f88591a56bf2f1b1e6b4cd7e58be080091afc2fa42fd21f5896afc20042bba17e90ff48cfd252bf0853152689a344c5a25b104ee4d97e2bba0c4b0b25827cc2fe6155b054d89cf258bf09031c948a63248bf080104d885ac416420bd0902fc7a4c4f853f9f840082d242dca16650614858443c2216b091cfc200416920c810540875c416e217710fb8877243aee080f0b00834043e9216c91a4f8344c3c263052964fc23a41311349f8aee87e4c743e0a6311e08348c17661623059e8226c193609f30ef98272c3d9615ab0f358286c5dde16591f0f8598419b13e1f9de7829b4156a1675066c4e87e2bba155b0ead82d6c3eb609f30ef985fcc14161f0b04d58306c11360b9b05558336c3b961d6b0f0d8562c167a0bfd0b118bbbc63dd39ef9e6b8d254698d31ef8b448dbbc53ee3bce9777c21942f0936ef84fb8aebc2dee3e6f0fe68adbc2c1e173504f18240c140a0d25059287ddc2f320cf704b2833e4781a1d9495b7cb064544d336f842982e9c17ce0c3304ce8ade24adf3cd7160c8a5be1676316f8ebd82b1c6bad3e6f8fe687ffc13c61f6d0b02828142e6a15e50592829b412061f7705ce85e742f320b59067b82f4419f21eb1117e834da575f085315578bc04671e0b3b067d82f9c142e2859061982524134a177b065d8279c133a2ada9557c59844c5e392f0b0785cd43fe20c130bba85554565e164905848f8241676272f85938329c4a5d2b2f84bd855ec2c76093b04938229c4a5f17cd0b564e4be691e2a2704098210c147617931b17c58ec19cd262f864487a4c7ca6225313e18592416760bf1067d857ec16520d410ab2829745f9f15a104b44df3e16763cd693e7c7de4779f16f317278e63c70ee08c50fa285bdc13ee2f01059d82f9c6d9e334f16338583a6d9f15dd0fc98214c167a3053044d8326c153609f30ef985fcc2ab60a1b0aed8298c750616d30519830cc1926248299a7c2ff45e1e09f3060d85cd4461e3e53112982524618a2c749f27c2f6417712e4f8b3e8993a6c9f278704294993e509e3877046287d142dee09f71c278583c691e2c669c27ca25c5931284f9cc78e1dc118a1f450b7b827dc4b1e338e9dc7c58ec2b0e0d4499c7c77743fe2248306a485a4c7fb5258f8b308a63a731f17e51f074a63e70ee08c50fa285bdc13ee348f0b078ca3c7f52228e9947c2d54451f090f0f4e8304c41a1348f8eee8a89c11763b63065d85a4c72c93f0f8f9682b725e1f15dd0aad8298c738608031e878583a461f161304364f43e12d6155b047a8a99c4e05390f859d825241a920cfb1b754f83e2bba1fff05b985dcc3dca1de5135c87b6c13b615db04f9877cc2fe609cb0655825ac11b615ab050d87c6c153621f7059e8a7dc3f9a09e3155d8920c2c26282294fbc57742cc227a690fbc59f472ee3777040285bdc3fe2248306a48584c12f6177b0bc2858ec197609f704338279c51f2385b1cfc4ddde123208990b8c85bdc3eee1ff1060987a941a922fb905424e5de2bba1661056c824642efa08990b8c833d42dee1f770b0787fc418261ea515138e564150938778aee8b55c5fae09e91e6b82cec1a761d7b0b738c6dc4d7215db0ee285fcc76360a9b0b308b0dc167931b78ee28f2da436f1ddd177d89adc4c7615f4935bce3545df617d504fa88ade2b6a0d409e5bc57743f2620d70b078ec6c2cc22897161b82cf411360c9b054d827cc3be617f304e5831ac12d6155b0f65856ac2bb60cd9067a8598c14c61ed504e18bf04735215b30bd985e142cb12c378b3e8db4415c60c130b7b822642c0a35bb056c4bf5e17fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7680b7f8c577413961dcb04f985fcc11360b5b3d1082cf2d7e30be718e682cec2fc215e11d9450fc62bba0ac30ebe85b0c15b20cd704e58772c13e617f315a687a2c3b2e2a91067c82c5c2bd21e510b18859c42de63b08bb78c57743f6a417127c08265caae21d6d2c7882b0c3afa0ad904e58772c13e617f315a687a2c3b2e20b3067c918c4162d58f18b318b0143ab60b5b1059877cc2fe60b1714aa82bac3b9615e91cc882b6419ae08990f2885e5c138a2d0916008579c17ce163b059d85eec1a764d6104b8555c62bba49710b318dea416b6177d1074525c62bba157d0ebe880a419e94171b9188265c2dda7870b738c5774cce2080306018e2c2cce315dd05318ddf416b608f50bf98780c4e1152718aee8598c6032155b05ad827cc2fe6089b0ee582cf43c060cd8bc38c57743f2616f3209896cc414c6377d0aad8756c16b6175b0fad827cc3be617f304058282c2e560bab044d87b6c17160ccb0555829ac15d61dcb04358562ced020cd9056c882cc3b2e15990f018216415320b1714aa85dd411ea2c8d042b82fe42bd209650b1885b14996244b104d985b4c54521e6517c883054105a1e890ef8532c63f264f310b69826cc8963310d059d8b064150e0b870efc8a57c148a2d0d0ed0859c414a20d40a798c7e4c1666163304e182814105a1ed4ad98c57743f26080306018588c19b209cb0ae58772c2f9609f30ef985fcc14161edb053582d6c16d616d30b3185dd413866540a098c5774167a089b04f982a2c41660b1714aa918c62bd26a30bd18c2774b463364f0f6e5a8c658324d6116765c8c63bb217ed22e883454132a2c010ef385f9c12761f3b0b838581c13b26bd10aad82d6c3eb609f30bf98282c11361dcb0ac59da0419b220b30ecb85664162e1631063c5af462bba166305319e8842b860a231cd482cf43b2e089b053c827cc2b322510a2e8c57743f2660d13f68927462cc60a633d108570c17662e34bf68c57743f261fff0aad8756c16b609f30ef985fcc2dd6171b044d830ec14d60aeb068d8772c3ad60b3d066c8780c180608f50bba831343f3a0c530fd9995043b862b90b068d1f04a2a277510b2b87f5c2c6e4f90bba8d6784e14273512fd08598c14c615c30ee190d42e6a31e63056f85ffca6214351a88891544f4420bc50f2b8233c16be0cdf27b051546100215dd059e8226c3d3652a12cc054546100215dd042987ffc123a0d1d0b8e87b5c2e1e165f0abf82bfcbf42166305319e884198615c30ee18e6a4167a27e50fdf8226c193609f30ef98272c12d61ecb066c9d1842cb209a10bba8555411ba3891044653e4610020b490aee87e4c3ffe53110b80858441a221fc9051b82804120208c90f64992442cc60a633d108570c73520b3d044d8326c1536169b04f9877cc2fe6080b054585d2c139617ab0f65856ac2bb608ab10598336415b216d30b2c834643fb215b30bd9827e4182a17850504833a2c92315dd0fff8556c3ab60b5b04f9877cc2fe6089b05358346c3b961d6b059e833643c06177532a087fd45f361d55268083294153953118fff96784e1426d110aff95442da2355110f1b87cbc9ec15511afd08598c14c60cc30ae18770c14465e112888c20042bba1fff04af91f82bc2308010aee93f84162217110f88822443cae0ad73d108e6a44fca0b3d05cb8226c193609f30ef98272c12d61ecb066c9d1842b320c570b2c82594134215790bba82c1c2aaa163b05e382a329fc308010aee93d84119e47e1bd108e6a44fca0b3d044d8326cb30209f30ef98272c18d6096b0f658336415b27461058c912842cb159e18aee87e4c2ae208f1067882bc417ee178f2fd08598c14c67a210ae18e6a44fca0b3d057b8226c153609f30bf98272c2f5615db066c82b64e8c216d30acc834643fb215f70bd987bdc158a0965060a829142ad215870b1d825ec2c914f618aee87e4c13d270a13c308258c2ac61d6305b19f1843c3e6161066c82b641632756127305358613c24260bab0c20043b8616630aad827cc3de60c1b0f4087a8413420a6cb0b0c772c2fe60b5b0b318770c9cc3167f0ae29598618261e9d0ff89e98649a208351a345a98619ea1555060987a743fe23468a130c2f841a817c61868c82c9415b235bb06025d18610020cd9056c87e646d0978618aee97e842cc60a633bd096604167a327d06018a2c2bf4315dd0aad91504491177a185a4857743f26166305318770cf5427a2106018200c2f8a0c2506648272419b209cb0ae58772c2f9609f30ef985fcc1416089b0b15829ac3e960b6b2e1085dd43ffe176d067482db43daa0b1910915ea86100215dd059e8226c3d3652a184f98282c13960c6b04b58302c19b20ad9058c87a04894309a10bba82db43da968a18f62857143ddd70a1840082d243f260b710bb887dc417921d8f06809a48411360c9b054d8b61413e61df30bf98272c2ab61ecb0ad58576c19b2166305319e8842b86165917e0856cc5ddd69218aee82cf4f442155b05ad827cc2fe60c1b0ee5833642c061e030536598865f8209b311cf5e8862bba1f930b318298c2b860c030b118f3e284431f0306098d832b84315dd059e915042cc60a630ae191086169215dd0fc982cf42c460c03066c8272c3b9609f30bf987b6c3f5616d30be287f14182947c185a4857743f261fff040e830743c3a0ad30b6b8275c161e1f0f0fe78797c3fbe097f05bf823fc19fe15c90b298554cbc827681059e85dbc8a82166305318770c14460c030f118200c2f7e0cd904e58572c3b9617cb04f9877cc2fe60a0b0f8587f2c2c560a6b062d87a2c16d61ed90bba827a4588e36410ad38769c2c76093b051d8301c160e15e7060b82764ca820801060082d0464461ec105e8835043fde0ab10f1887edc15f23474b2a0c7f343da9454184008556c16b609f30bf987bcc3b960cd9056c831646d095e4184008577411360c9b0f4d827cc3be60a0b04e5833ac10b6155b0f758796c18160cd9056c8598c14c60c032c2087a041632504105e15610610020aa104d082e646119) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80105a4857743f261fc50612827243aa67c39067a823d42eaa723904f98556c2cc60a63193e8200c19361e9b0ef98282c1a561e5b060587c8c7a521e80b91cc20042bba1ef3044d90462f87308010aee87ffc12d6156b0eb582dac13e61df30bf98282c2f160c1b0b8d8226c19960b5b0be587e74167a166305318770c10061ffd06018336411b20cc50fa28231415320c010484831b2dbb308010aee82dcc2ee617e5040a9b164e9b25981059e9cb6412d61d6b05b5827cc2fe60a0b0f7987a2c2f960cd9056c831643d0216c104d897d62e5b308010aee833d411ea1755045a8780c742a1e80ba6cc20042bba1f930b69913a43db615db04f985fcc12d60a9b067a9846411e95f598aee82f143cae0bf704678767c2cbe0b5f066f87adcb30215e90bf687714167a4559057c891543cde1dc322a0995666dc20862a2accbdf42bba096b0eb582dac13e617f3050587bcc16b617cb165d8336413de2e450601821643cde0863048f8770c155e1ea5130082cec1a764d6117805b166100215dd05ee85b0c16aa5999067a825ac2ad61d6b05b5827cc3be617f3050587bcc2d960c1b044d8596c15b60b0b057582d6c2f960863066c88afc15b23329172285c4c2cb2171925f487c8c3d4209a105c6831b2b3330801354c833d4102a096b0eb5827cc2fe61ef30b2d87a2c16b609b10f588218c3d223d230f405aa6616aa3fa8a54cc5774b9d2096b15e6875aa85331631298c5f2663dda27ceae4cc2fd49f520b3ca64cc5eec5706087aaa4cd946410a564998b1d82cec3e760a3b0ebd831ece1333ead06a4542665a1a1e7105188ae32fe3316130ec957c6616ea15dd049a85cd417ea4be9059e51c662c760b3b051d9cc62d6331eed1f6f52c665dd217bab98cc75ec628153198f1d834ec12760b3b0513833ec2b8e17f51e668dafaca333ccd100651466174e2fa0bc8cc217412d959198429828942c4a1d94b88cc267417c61eacb08cc5d5482330b3d045a87a02bc33094d1d888309a9c330801047c913a4402262193db49f7a419ea08f50baa948662d421e80b10cc20544d721edb05ed827cc14160a8b04b58252c136208f50ac887a447ca1481984658272c2ab608d90b318770c15315fe9840082d243ae20b710bb887dc41a021f490b64967a2d7d31d55067a52fa6169216c317c08e64419521f90bef4d07a45b320c4b0b25827cc2fe6096b0aad82a6c773559e98bf68b93c731e52711dfe8270ccc4141e9ac3487ac2fdd36ee916aa9cba2ddd3225b05618e7f2edd3096b0eb58ddf413e617f3044d87b6c16b6333cb974c200419ea08f5066a8ece2f9d355712c74573a6100215dd067a823d416aa17552ab4513a673fa09c33874563a62bba6e712cc082cf2e1d31f9305f98bf6c79fa17f30b118c40aded315dd067a82dd45aaa2fdb04018f3f2f6d315dd0fc9825ac3ad6377d04f985fcc11361edb05ad9b5a62cc616c304e18cef2aad30b35069a8a1028ad3080105a487ffc2e021f010440828442c221e110488834443f921f17054b8595c3aae1ed70eeb87f5c2c6e0a010480823243d921f7933d45f1a63ca257a8ae34c57743f260b3d04018588c49d21774a234c270c4dbe16d2ac34c2a2c3d16158b1602827cc2fe60a0b044d875ac3eb625fca7d4c5b0c161977a98bdd95ea62c621670b3d4d5f242cc250a904f485fb4f5521d730f7287794102a26b90f6d8276c13e61df30545828ac1a5616b1058b9faa452aa0af9061c8765c16b21db8bf54cfa0416760d3b0ebd87714e4121f571f3d96aa2f5535729395456aa615c20b171f568b562e5531dc52e5482b84162e6ca91756572a64ade1f56b654c2cc415f229550ecb9a2a479be393abc54c2b1c14ce21b6b454c3294600e15c3133a542a62cfa4729058b82b843eae09e905f699ca4ae5316951aef59ca63b8a2c66a394c2cc42bd217ed3414954a42cc61d5b0ef9858acea5229552094934a64d1a2c00ba94c5c642c7155298eb9877944d7241290f6d8a55413e60a2b0f1c544a613e61edb135c504a63bba3e81059d82b1c14ce0a7d291489ae43db609f3067587714f05272090fab548a62cc61d5b0ef982bac3b8a78290fab8e3542aaa0b0d04ea8335af053399115bd8335ad0531ec30b618265c52aa0cd70f28825c42f76163b0af38b004761157c98aee98524168a17e50572827943e8a08c50bcb85bcc13d217ed2e6482f74ad922a91058b93b24132e295524e485b0cdd9149c98b318756c3be60aeb21c487d5c73226ec99ffe8335a9d931ec30b8c8bbd2ad9315dd054587a2c580a09f30bf9875f4158616cb0ee582364569a1658ae64c57743f264b49058b8aa441516168b0f458562c580a09f30ef985fcc1416089b0f6d8332c3b961f5b059e8298c2c460c030b69823642b860a98a5a4c2cc4d2922955057c8765c5b0a3ea91b70887d29a9315dd0aad82d6c13e617f3044d875ac49f969499e6b8ab64e2930b3b069d93582c29315dd2f44875cc4d721edb0aed827cc2fe60a8b04658272c18d6096b06758556c15362a91066c82b64162e15990af49f624167a179906018780c10b21d9704318215c15f209650f62858c487121f570bba823d43ada5b8904cb8770cca815b898eec82a6417f244b106498a43479ad43898ef69c822fb1315dd0b8c875f42efa089904cb8a554161a1797066b87a942b8a1e511e98875b43bda0cf50fab57a26ede21f5721048aa44162e15e9324493e04132e2955057685bcc87e2166305ad85fcc3b960ad9044c85e5c2b8a7208b244c57743f2660090b7994c2413961dcb37f8827cc2fe60997044d87b6c16b61ded059e9da042cc60a630b118765c2da66bf13c0454c262bba0cd9056c856643bda72090b0a857143d8a1797042b834643b32085904cb8765c167a089b04f98556c14c60a230b18825e4160e17070b1d824ec2f761e3b13fd88c32e41337fb1a4a8d31c65014209854587a2c2b1609f30bf98282c11361dcb0fad8ba52f013163104e18335c3ca22775159c859c2c0132955057c8765c5b0a) (ReplayFast.packedGroup 6 0x1dc30f1c82fb42f2225bb061482e742d521edd0ad382e9c2c760b3b0fbd875ec12920cf1059459656100215dd3b4a82b6450aa1f210f40833042e826e950bcc9ef94b9316e958f6c830e44149769585ac901945c8a6c6510525ea5610a6091d068e8575c111e082f041f87dfc2dfe1ded364ac27a43b8a0add0ad398454174d4495b63282b62f12b5d150620829041622171104948225c186e09370ef68771413d24b150b8b8a15446462379056c8b914d8c94b158408859c4692a2f31126350c566df64915066c574569c2a17f7066785e7c3ebe16df0ef6827a43b8a71152c8c52456d0ca0ad8b88ac311c2c8e61158b1d82cec14760ac715138931a9c2b080105a491b942cc21dc53c0a855c43ae20b710bb887dc43aee080f0f4782e3c2c020d010fa485b2413d20bed13e75e05650aa09e905f69bf942c821e410478833c42b1e1f8f2a725bf9671d665e53ef287d646ffe73e524f25ef962bba17990b9188604167973e5bf729c8243b32384d05a75f79610020b59046087a04164271e52cf2597965cba09771c1185b9ab3cb37ff3f72927963e6e2c66b8f2c21e43b7236e10b8c85b62fdcb59650b18879c42f763b2d0b1d8f3d4630146e5866c82b6480ca091904f487714c9ca16410f20823c419e2158f0fc7877b4a9cb37950b245939617da60e533b287a3c5c8a6c650b3b8204466d960e585c78b9745c8a6c650b73825dc16760811194059d9610020b493eb2875c416e217710fb8875dc101e16c91cc75f5965c8a6c652ab2876dc102237feaab2d659492ca0c4f3904822dab2cb164f3904832da92cb1ddd2332858643e6e08111a66858c414461e7104318ecb4198626eaa332c835c14760d3b045d858ec16760cbb0ad38339c17ce166719625b196100215dd04d88e9ec5e7638df0b6082f74153168658400856243b121ea104e087a0280cb15dd0ee185c64792a0862a7d2c20042bba45250b30936942fca1fe5135c87b6c13e609cb04b597694725a6d84aed2c200446be15dca6d2c20042bba70a536c2877a417d217e90ff485a5c16ee1f4f056785f3c3ef20ae10b9b857a4a94a0b4504f287d14118a35f506a78793c109e25550b7985fb45e021ea5059d833ec2c8e24eaaa52c7d643b9617f305ad8598c3b86255516765c296100215dd0fc985e543f2a0c5505ba87de412d61d6b1bbe827cc2fe60c1b0f6d82d6cb44a1662a992c7ffc2e9e159f36c28257aba4b1fff0647830bc187e2d550fbc913a28a4b08010aee9f0942f2a1f95062a8567c17be0cf504b5827cc18361edb135c87de43f2630191bbe96896138616d305d9856cc175952258fa2823142cb249f8be12c20042bba1fff3ca2877a417d217e90ff485a5c2aee0b770ba787d3c159e0bcf0be7830bc3c5e172f0f1e90f143af26bc50bf293b1476ea34deb5e2c23643b9655c50bf989b644aa943c5a46285cdc11f24ec52ae282362eb8b15a905e85571613961dcb0be5827cc2fe60a0b062587a2c16b60b6b16cc826c42cc6160d067a53b1616920b73040a89ae43db609db05ed827cc3be60a0b0545825ac2ab61e5b04a5826c43d620cf50ac885834185208630b6888a843e4548c58af487714fe8a1fe5144889ae2fe8b1f930fbc8236413961dcb04f985fcc3db60b5b0b318298c3b8609c304278b57c2da60a4f04d985ecc47fe16f30b768a57c85324d60bca2c7ffcdb0a0c8f04af825fcac8a0b55067a825ac13e61edb135c87de4d5315645b12287de4c08a7b6904f9833d4b88a155b1ecd9de12c48b0b730bb987f94e9b15c458aee833d411ea5ce92fc28203417ea09f30fb58556c2fe617a3054d8ec12c08b1edb135c9eda4bf0b0cf5047a85d54e4717785840087de4950a44e90bf282314f6d20cf5047a85d54e4721e8104f98268490316d8585a487e4ca6f2081d060e828742c3a1e1d05698275c161e1f0f0fe78797c3fbe0b7f067f82b242b9265050eb985f943fca6d05284292a16100215dd2cc082cf4e5b2096b0ab582dac13e61df3050587bcc15d617cb066c82b6418b250410f40542162cc27f0504f498c12fe0b0ae10fdb85be415f20baf0bb78b5543b861ef30605827cc1416155b0f4d99562c60b0ae10fdb85fb43b8a2d7ab682c2d5477522f811abe833aaca0b09e90fbc904142d860b551dd48598c5aaa25c90aad504162bba5c050b3095e045aaa1ef30af98302c4c3609f30ef98282c2ab60a1b0f4d8298c167a080305d657016aef268f905a282f943e8a08c5044f85bcc2fda6cf90eec9c7e48ff21fb718c69ffe69ac25ff9851d834ec2c760b3b0ad3833ec5f4147f9840097be412d6156b0eb582dacadf209f30ef985fcc14161f0b066587a2c2f96245f0f5887a4417a20aa124fcc2a6411b171f98b7c833e43f6e176f2b7c97be65f7a0cf5047a87554f6f156f984b5855ac3ad609f30ef985fcc3de60c4b044d8316c3d160b5b1dd089c82d9f30baf10ed8770c17221663180c8556c13e67238b47cc57743ef25981059e9cb643ad60b6b0bf98282c16b617cb16cb55de62bba558118be973a2f6f3723904f98556c58fa1662b9bcc5becd63153798fbc90de2c6f30913143d50de610020b493c3c855c43ae20b710bb887dc4179208970ebb877dc101e170f0f4782e3c2c020d010fa485b2413d244790b309a9e43ae617e50ee297fa2d4f36a993db4935243f26166305318270c77fa327d17e08326c176615b31242511e63b8a7c98bc3cc2d243f2667390b309b6e49b7216c305aa8b55415c208e137b487bcc17e60c0b0be28309413e617f305058342c14560ceb0fb587a6c7cca5f18b6dccd5f412d54db985a4857743f261fff2b9c82f142f8a1fc506128795c17ee08cf0ecf8597c16be0cdf0664827245aaa0ae10b70875843de615f3060587adc13e61df30505857a42e9617ab0445834ac3d360ce9059e9c2e415f21e6f0bcc8b6a2e1737f390eb985fb43b8a2eacbf9cc3054168a1f45048f85fb463195739a2748b552ce73080136ec9aa6495327d3922749eda419ea08f50baa8d212fa73))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39b0a336c777487aa0b3b053385b9c51462efb0bc99e1b414fa15fd0efe87f0c3e720a8d0683832ec104d786d8eee8214c3e2608830f5a830cc169a1de7049d8289abf5b1ddd32d6859543caa179f069f822fc3bbe1dc52b6693b348c9a09af0f58855bc2ea20cf917fa8c66c16521e5d11ee596b63bba08532f56821f42fa649ad8ee28b97419ce163b051d8a89c4cb95eadb9568333c3ebe1dc5388a96464b55a56cd0b5756ab619f2096f276691932e55b1dc50eee95cb41432161906978773cad9a4ecd23268313c3d62164f0ba8833e4c15a70ad863c828545fe960ad858385c1c2c76093b0ad3823ec3bce7a30ab96c777410a6466505a185d0c3e8608c30b5e8574c14fe712d1513877843c76093b2b6693b348c9a1ffb0b83831bc3d624a2d05775c4b6c45a09810eea978b4ad9a0c6eaf16c2544151a0bc72766919342c761eb1057785fec160e4a2d8ba8833e442761e78b116d3b343d6217512b66831bc8c9a0aef067c8b4742c760b071df6828543cf1482d8aee8298c2cc616231a22500b61a420d41168d8ca92df9b30c50eea855ec66620a8cb3e6c576c17b617f3050582fcc12964e4cb9e6c7a9411721e070483858ec12760a3b0fbd855ec544e708cb2e6c77148cc945cd8f6d8276c2bb609f30ef985fcc119609cb0f6582fcc15362445224a53b3615165129210455b36d99a26b90f6d8576c17b609f30bf98282c15160bf304a59f33613624e4d0f585b336841209b10f589e334488a4f812e105e33615361e9b0bf98282c2c960c0b2726583363f26494d135c85b4c841209b10f589e93451ea5d4d0ba88593c189e0cf905948797416ca1edd1de6831e2ba9b0b253826826441a3209f31e8a85eacdf19794d840083364154225daa4a6c7b6c2bb609f30bf98272c17e60a9b12228bcea9c9b080105a4826442d223e94a326c7ac4f49b0b49115082344b89a24451aa2989364ed22ca106145f1362d720c14ae26c200416920a9b0f4d85fcc1416164b0605830a459421e80a426c5a447c29704d84d887ac4132216911cca5fe361002558d0aee5be367f3e0c14a7c6c777410a61fe305f18bde28f1b1e9d04ea827742bea4b8d9e9c82e9ae71b2c473f3a90a3416760ac733865763610a6179305c982f8c56b1558d8bca87e5410aa0c550f0082c042c7a530cb8c6c20d41959518d8f4e827541959418d8429833cc3ee60c32b746c277471221e8cbb46c2004488a4209044d87a6c3d6209f3050587e2c181634e904c450a361a763369059d833ec17ce364f10e8552362d8a3ed8b246c27542dea16b504da88cc47bd1488da84699c32e11b09c51fd5542363bba1e9d04ea87bd471aa16b5053e85f3419fa0cacb386c77742bea09f50aea87754456e0a7cb986c28241311530da186977545b31430db9fa87fd4c7ea1edf210685f942f06331504b5855ac3ad60b6b1bbe827cc3be617f3050587c2c189616cb05d58306c15b60b0b066587a2c3f560b5b0be5826c43d6264f50b3150836f7ea1783198a825ac2ad61d6b05b58ddf413e61df30bf98282c3e160c4b0b6582c2c19960aab0f4587eac16b617cb04d887ac4a7ea1662bdfac9ae43db609f304b58cc52e7eb57b50aef54fd6d5ea6774b1faca424544d43f58f6f85dd412d6156b0eb582dac6efa09f30ef985fcc14161f0b062585b2c3db60b0b066582aac3d161fab05ad85f2c4d7209b10f588598c9eea6af585a487e4c7d9216d1289a830a4154a16330ae187ca4a44a4975066c593d616924f751f648348c2da25135061482a942b865375291285c4c4bba0cd8a7bad9dd4118a56610ef759dd616920cd9056c856e410720bd10ba483142a6eb0b491f648348c2da2178d289a830a4154a15c329128305419b21e6504c2829b292eb0c15056c859643d0a0a05054c5f9d619f60ba705f3968c443a17675ae3a859849a6a16f90f578770cd66a166305ad85fcc3ad61775040887b7ab8eb6b35269a82d242df21eaf0ee18ae6c2cc60c910b948556c3ab609f30ef98312c15d60c29224085aa43e3a68b4abdac2d243ffe5d35219a9c6d42ee626b90f6d827cc19d6091b3cda85be43d5e1dc3224082c3419521fcd054e5e6d62b6e4c35211a913543dbd71b585a49ccd42df21eaf0ee19acd42cc62b9b0aad8756c16b60c910bc8827cc3be617f3062582bac3ad60c29224085aa43e3a21d1059d834ecd16a166113fd85dd43dbd68b584ee88744668615a70bd382cec2c761f3b0f3d875ec3ef60c7b04a48fb6418e2083105445acd62f0647550f6f5ccd62b6e423512b787b7a866b1d6d389a8a732ba6b46350adb934d62fda7ff916bd554d63f2616eb0f75827cc3be6155b04ed9f0d2e26b178327d2544d63f261783198a825ac6efa09f306918b7d2ec6b085305d382f9c4e6946358f76988d4a46a3fb1059d9c8d6158e24c6a91ac5984986962358f6f908d615c24c34be1ac298c79061662b61ac22742e654c35beea85f943e8a08c5058f877bce7aa1edf0bc18cc546a7e096b0ab5875ac16d609f30ef985fcc14160c4b0b658332c3d1617cb3baa94892e7ab392f163354f5676c63be31fd550f566f720852beeadd754bbab0c4b04f9825acb3a975d584c6927543d1617f30eb596756662a46650f6f5275616921f930f58826c4eeaa1d910ac8830a43b5246650f6f885542f06177504b58ddf413e616cb0b2d87b6c2cb21f23135c8314c6dfd4cd5869d82cec7f6154d58ee29935613d24664a26ac598413d26728ac6ac569c174e48d58b1d82cec3ef66b18b06ac200416921eb104d887a442b223e94bbaac2d2445423f1104d851d56692a37fb12639ad5616764b55867d91462e6ab08013d4a9e2543d2a0c9528aa969543bee659511918bc3419b209b7046082be43d027a5504b7545561002089732ca88c8c5e1a0cd90b8b8230415f21e8105cb9e956164271e4ad2ac2004169244550ab8875c416e217710fb8875dc101e1e8f05c785b2417da398ea22ac20041692659511918bc3419b208c10b3087a041642172138f287b64414a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e438ef68a01a9c872efb33865d90ec88632ccab21c7a7413ba15a70ed382e9c2c76093b059d828ec124e0867045382b1c4ff6488ca621c21a41651744393fd8bbec98f964438be39110e6fc209dcbc21c2be44be958438f4e82bb413aa0aad1b9488742c0870ac7287e5010e18260c84bfc1c5d341a9a0bb50b5153e0eff020d4104189ae0cb70637a10fa656e0e18c237c8b5c1c777410a61ea306819660c4f85438384008577466520ad9066c82cf42b821e030fba5160e3d9a4524bcc1c794418455983863985a8ad307163138565260e51ea2fa0b8c1c77743d461e9d0b7690a34588e09dd147a949741a8215a70418876842f42163b05b382ca46f921e5d0b0a87d943e9a4a81068185a8ae90709dd1d548569c2f4e163b0f9d87dec18f670838f3885f44165160838ad39bc0c2c761da115f05bc0e2b4e163b0fbd82ca416ca37c8a381d440c3bb97b038ace82ca418660b6519648e1246f916303856682cd411e97d038400878e42d820a38a681c79443d4a0b38aa81c25c43ce208311cc65e40e19da3fa0ac81c33b47119690386a08a2042d757103864185ed2a2070c19050c858642c9e0c4f0f289580c84061f7aab01df1a42f761fbb0b1d824ec160e0907059c8285460b20c78a101c58ecef517c0384ce90f52b8077ffd04295b00e10a60b110b88824a41a520937063887bb42f760c7b0b1d87cec2bce17a712a65fff64ffa314d117e5bff62b9a09cd065f5dff62f4a2ddeabfec79343db967fd8aee87bcc181609f305058272c3d360ad9066c8226472797dfd8b7d8a3d419761fe716005d7f6164a0d190f02597f62f4a1d991f5a88352b3fb2e4511915a7f6851a4d60a4fec214c19f60ba713d0824741a3a08dcaf7ec57d413ea1dd512e15dbf613e617f3044d87b6c16b66d6905315abf610021d990fac8fc8c11822440a17ec33643f3225daae7ec214c123a171d04ee8569c3b4e163b049d8275410ce17c7116a82232a1fb1e9d04ee8569c3b4e163b049d8249c10ce08a7244659df6508a7b7ca3becb664d9997b7d96c294df2b6fb36891f0893ef4f49a3a34a9becaae44d724f813b405f5f616760d3b18b75b5f619f62d1b05945d5f63dba0c691952595f6174e3640a2bec226c3db6333cacbec5b0415421e80a4bec312c2c96094b04f985fcc141609cb0aad82fcc15360bdb233e599f63c863764a33ec9ae414c616630aee8f454452a2322a93ec5bf41971627d859d909f6174e0be7160089dd2d8fb0be737de531f6e71a428d16008579c17ce163b059d8231c14ce670cb83ec7bd4118e0ac70b1d82cec2bce6fbd96009f9d29f7b285506058be54722167bd842985bccd9da5b3d05e2828942c4a165704ab85fdc199e0b9f0bcf8797c2ebe1f5f056f85b7c13d21dc5388a87654a57a28550f7982fcc181609f30bf98282c2ab615db0f4d89ae4488a24110b31825bcc07a48bca95ed97b417ca17e5385e82a2c2b1609f305058226c3eb624451b449d67412de48bd867c85abae17b09b10f589f47412de0cf90b579c134f19a67cd04f9891142ab67b3db01e8598ab67b1ddd3e9e87ef410fa09370fc7827a493597d3d8eee8214cdeba0bbd0bde8290c168617430fa18230c3fae0c370ac782d7c3c7e0b7f0bff85af42ba60a7f04f487714807a1661142a8798416c21ef305f98302c13e617f305058556c2bb61e9b135c891144ed239fd05778b46cc07a0c6f067c8a6045a39603dba0e87e4a807b7edd37ee97f76bff22a26b7eed9f742c3e4bdd046297ab2cfbb41dd25ee87ac4e7ba579d057752f7617ca65ecb9eec5d44cbda1f4505f287a7c13622f0104b28324416766fcd067d87c1c805a1e79067c831bc165216a92426507763d06478cbf6ec2a2c2b1609f305058312c11361edb0fad8b6644d725ead12228da2415de759d0637833e43e8a08c53c6e87a7c2c3e1de10f528fd7af1bb1f45046287a7c2c3e09650f529cf343b2a09511df08311adebb1ddd3d4e82e5414aa16550f2a831f43aae175705078767c3fbe093f0f9f8777c13d21dc53f3a982b416760ac70f7a85bd42cc21e8332f682f942fca1f45046285c7c17de579d0ab7931742b160a0b0fad8298c144628f5292e9c976983a0b4ca92ec309c144e163b049d8569c3bce2774a62ec26c43d620c910ba891e74e0ba09d9342ec7a9419f22ff4b82ec301c2c0e163b0f9d82f1c2b4e0afb0bf3968c41919579d9b449f4743d61479d84b2956741516158b04f98282c11361f5b05318288c3cf20cf904d79d676905a6becaacec7e4c13621eb12f4e833e4135e704d33e69e33413e6155b3a0e8598abd3b2ff50f3c87a94144609af053189aa4e0997a9d84f487774f6da581d050c858643c320a970f4b8233c2d9e1fcf049787cbc2f021dcf3f3a982b43b8a0b3b04c382e1cf43a65ed05f287d14118a0b4f04a7964743d6217513e8e8593c12ca0c79328e829142e2a0b091be25f476169222a1046897134488a3e1131265947612ca0c79330e82912b23b0a8b0ac5827cc1416089b0f6d87d6c488a24110b278259451ea441d0522598762e2a0b8916dc5e87650aa0c0b050587a6c488a39111e7e8593c144628f52a0e9307612620b28ba0ed20b465d1541d8b3c878542af1441d8fa29e07650b20b4eac0ed973414221e5705ab82b5c13ae08370f1b87714efda166138b65dfb6cbda1f4504628315c3f2e748121f65afb63f260a8b1602827cc2b862df4a1f6c777414ce16e714518bbec2d2628c50bc9597b62bba48ed040a8b66418960a4b0b258252c7a2a09f30ef985fcc141609cb0aad8796c17e60a9b05ed891146a8a23230b318298c3afa333d06018d97c3e456ced8429824741a3a15d70447820bc107e1f7f0b7f9b25291db09e93db69f5b414220a970b2b8755c3fae163722b48335cc7ea1e8339c65edb62c821e410478833c42c52158f0fc787714a9c97d6dafd68310414820b110b8887c4411220929056b830dc126e1dc528b65c5b6e9027234a8b6d5b349d9a464d0acb82e5c19f2466d0411856742b4a) (ReplayFast.packedGroup 6 0x4d7391f4831c2eae71da105d083512cae71e93153f8817af2e71ddd0b2a879549f454973850887c5c152e16570eab87b5c3fae16370b7985fb4e3c55673a39190a34fe454673be39828443e2e0a970b2b8755c3dae1fd70b1b9f8caf8e74fb33d59823c419e216290f148563c3f1e6872bc39c23dc3ca24072b439c5fb484fa0b3b0ebd981ce3b8a1648a039c58c4ff6775b30b3857ece2c92627d0ebd53ece18820a41058885c44112209290694830dc126e6ac32f59832542df216ed2ed9d09f4167616e734d95d6ce2f760c7b0b1d87cec2bce17a713ba5a6cea366093b0ed38d902a36717c70eb39e18c3d3a168caf59c59c42f760c7b0b1d87cec2bce17a72e195eace3ef25cb2ad59c58ec12760c27043385f1c2e9a168d06518b4b2b96708533499824741a3a171d0417820fc3efe09d30ee99d4cc2dba50b38ad38769c2c76093b051d8309c16ce17c70eb39eccc9ac24032bd99c77743d460af90b7c9f4cc191a168d04fe8308afa671ea30b28876c4ff060d40ba99c26548a6640333c99514ceb26679338f7683372b26751a30ad35a4ced8660bc504678767c16be0cdf3f19de8ccd4655e33acd19358adc671ddd062e8224c3cda0b930b8189f0af4674d610f7690a32d467623304ca832543dda71e2b119dee8c4d1a2c012e19c7bb44ee96c338b799ef4a986715e70ff38ffa42c760cbb0bdd85bece10568338b1d82cec2f760d3b26b09540a806715a70bd3858ec3e760a3b063d9df0aafa71ea306469e60c11197bd3aee987f3c3cbe1fdf05bf833fc3dda428d28299fc8abba740530b3087bb4a1a61df7066785e7c3ebe16df3469875845aaa1ef30af982fcc181609f30ef985fcc141609cb04cd8556c11160d2b0aed87a6c4d721dc534d182be42df2096f0b578e44412ea58d30b3e8aa1c15c637d0ac69d408c2bb968d385669dba481a615dca869c7774fb265f52a069cb554fdd25752afa9c777410a65b530bde9978aaea70c0b1e7e91d4e14161e2311c256d4e2bba1ddd0f519814cf0a60a190b0c822bc157a15bd363e982b4167609670b738b55418861ef30af98302c13e61df305058266c2f361e9b24c19f7f43b8a17a70bc982e4c3e760ae30b09831ec520263e30b7c8593c189e3911053a825d4550e0b3d1b708cc42f0a770532f918325490a779e3172e5c14ebe465053864a9c78ac0a71d7729d15014eef261d770efb8203c2fda53a2bbc9c5a24fdc67392b3c9c57742e46391110819cba46c6a26b8b9c9c7bb43bba5ff93ac99f64e2caa1e55069f822fc9f4575938eee87a8c87c60c19050c858641a5e08af0bc082af42b7a60ad292e9b1f493061dc5059d8569c3b4e1fa7191c87d1c12ce16e70b1d824ec19760c430af38241c128e179305c982b8c2c2663e30b2799f8c4d725d130b7c8313c86c608530ae5877cc15560c132ec69ec0417c6094f0bda830cc164a0d190f02831cc3de21f4d0bd883522ba27085330098272c2b961dcb04f9877cc2fe61fcb0495826ac1136162b0fa587eacfc274e130eca859cc69354e1385a487e4c10a61fff0692832cc186609b30b2e831cc11260c930b6985ed4169e1f4d0ecc85e942ea21f85060a8a954e3ca1609067485ca42b860938b009c336415b22fe10bcc99f0c66b60c4f26818253acfc71edb0aed827cc2fe609cb04b582a6c87062788b1f1c2be4d30543e3bf918777410a60c953cf18b974e3c665e385a187d0cdd4579e38673858ec14764d61132e5c78e851a7dfd26b08f8fc16517ee3866785e7c2fda1dc534d182be42df2096f0b5796b8e6c8215a705d385e9c2c760b3b0f9d828ec3af60c7b26b0825241a9208090ff885fc42bde368106a082c941a320d1f041882b643b3217a506388272c2b963b250fc28324413e61df3068994f0c2c5636e9049c50d8e19b20ad917f085e64cf854d63afd197c8aeac7428d363e9f7f49306525d059d8569c3b4e17a70b73858ec12761f3b05b38759c18f67c62bb31c77743f2608530ace8d93c186609b3196485b4c14fa15c30b3e8f552f8c71e9d27c19d18c2ca26862ba31cb9749f0616511880831c2f0c7221110448db42d0c72e5d27c1820842f826e8d1a348884441115fa3b8c18594461a14fa3befe94974af470b290518879741a997ba38ad385e9c2c761f3b063d9a70aa747080105a4875c416e217710fb887a3c171e1601068087d242d923876acd1c58c49b8569a3ac8c9868c188e51a3944093582c347591906238591cc9321e46b751c7a7413ba15a70ed382e9c2f4e163b049d82cec3e760a3b0fbd85f1c18f64d6104469ac64186a0c951a96879c2c9471ff104a75128e3bba0a550f2a82554197a088d0646832b43ca22088bf91d3584be475503117e85eec3cba2980ab91d15a43d9a0cd6a391d888caa062a4d134685eec3f760c7b0b1d824ec3e761f7b060382d1c184e08670b0b82aec120e1f870f238c4049f861ddd042987d742b3a79c3061982ca42bb21f651be48cb24606a08490bc4829f42ca248230eca5888e9ac21f89051d834ec2c760b3b0ad3833ec17ce3101042982ca4515a3e58a411cbe2448b21da4a811c2cf46dc217990fd188f2417b22f0ca7e1cde842db977c38f388ebd412e167c38400857741632171914205af0e2f620a3104188fe52a7870b25068c82b6465f20c38aee1c324c1a896dc384d28936a9b8717a7304187cec2ca20c7b0b385e70e10a61f5d3d815a70e3ce209710b288d4b2a3871ff522c15870e3f260c15045282a942db22754a761c7b34a6f176c384b285912ad87165d055187d328d87093b05735eb0e18f234d12a615ab0e132a2c01258c859c2a587085d3c8185ad4bc317cc3aa61858ec3ef60c271bd083532a9870c470ad3876543dba319b1bd05a30e2c621e710bdd831ec2c761f3b0f638309c2bce17a70bfa95262ae870b510638820c41a820a3b045d858ec197608c70ad38599caffa6e42aea1c5eec10f6163b059d828ec10ce0ac710db5e50e102a26b90f6d8576c13e617f30fc58272c17e64314af21c3334c001))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc95057c85be481d608ef0fd787fd4b536529b0b309358413c2760b051d878ec1a7608bb0b1d824ec16760cbb06738205c3ff61d870f0b833ec17ce166705a4857743f267b9b37ad8aae42bda5fa1386d8336413961dcb04f985fcc3e16089b05cd830ec3f5636e1059e87e8c17fa15c3112985b4c67ea161305328a4a410e6335f04d483052e1b715dd0bcc82e64167a67c310348226adeb715dd0fc98214c3ffe0ae50fa282314153e0c1f252d9c56c2f320b3d044d82a6c13e617f30aad8576c3f460cc30ae185b4c13660c330ece88012e2b7405b046c82c64d8b6155b04f982e6c4c4a723905fe8240c2ab2161306a287e2444a54a5b84298288c73520a3306198324cc5561572b62dc57743f261fa305318570cf1360d2b0595877cc2fe60c9b04ed87e6ce695405b8aee8272c3b9609f30bf9824ac11360b9b05ad9326af7371ddd0fff859f43d861719053e9366c118a0c1f0af68304c6eb54d9b8fc98aae415b25f810af68572c2fe6375b0ef985c2c3c560b1b05ad820ec15c6159b0fd187df416460cd50faa899f42da55a9b8bf289ae42bb62ffd33f154a6e3ffe689b214dc7d14118a0a9f2c4d8307a993736e1059e87e8c1772634b1b745e26e2b463e4eac4dc57b49c35689b8fc99246c5aaa1d610f79857cc17e60c0b1870827cc3be617f3050582b3412ea09cb05158266c2ab6088b06958576c3d3658d30f6185c64550e1fa3178682c8c3d7216d30499828e292372ab93b0587ffc2bda4c1b060f9a86c153e4e1b8ff88ce3c1826248306a4820d43d262b2eb50dc5e943b320cd91d928272c13e6172b04fc8d20c17094c1b840082d243ffe0b25068c82b64139615cb0ee5827cc3be617f30f8585cac11360b9b0585858ac15561fab05ad9dbac153e17a50ecc830548bd615c31a8087e8c2e5236e10428833542dc60ac116cd517ae10020b490aee87e4c67ea298d0b6987aa43ba209b90b5087e8cc6f23444bb75c77742d0a2c8d3e308201415c61ef106a4825ec2ef6163b065d8219c13ce375b0ec985e4c14fa1e932275c2bf4565d78ebbb359c3aab1d70ca30f81825e291d7174117005c3ae9ad61dc50f749fdaa81d71fff22b55fdae3ffe676b16aa96dac10fe1ecd227459dae3ffe51c3043f96daeaa0617bb043d90d2c2c760b3b0fbd875ec2bda6d6ba621825229ad71fff058a87c54d2d6456b843f9160c3d9a5d24b4b5d540c2f76087b0b1d82cec3ef61d7b0af68252468263274bb35c7ffc2cc251c3043f9bf2c11de760b34959f2ac3dd24d61051d878ec1a76173b045d858ec12760b3b0f9d832ec2f0e0c4705e387c9c19ce09fb0f0b833ec17ce17270b33906343b8a1ddd042987654cd5656ab0af6926acf1020a93044985e4c14fa0c33057e888442d661e8d0594856c43aba170904b4526ae3bba17cd38408dd6c14fa0835065685ab43b3a1ff10ed255aae2bda46aab355c794471a146ab84298894c17261d930659830cc65e262ab85ae82ca285571fc105425f2ae174a0a150b0a824541a2a67e3135c998ac10021f930fff879443f5e4d61069d82cec19f60b290b548559456360a9f0519876642da60cd905918272c3b9609f30bf987c2c1736298d05ad877443f460c010b5087b0cc6f22624ac95c2a0c3e99692b85a2938ac3ffe4d61069d87d1416760a9f067d8e2029c575a2b05d8856c4cc574d61069d82cec71a15a2b842987ffc118a1f45060f82a7c3dd24d61051d878ec1a76163b049d82cec188e09fb067d82f9c831a1d9505948269416120c3305ae825a2df9708530fff9bb2c168a08c50fa28307c153e1ee926b08259414761e3b069d858ec12760b3b0623827ec19f60a0705f39063460b21d9504d287a94186609d911df82ca43ce63234b765c58c43dd215dd0eee87e4c10a64d61051d878ec1a7608bb0b1d824ec16760cbb0bdd85c1c19f60a0705f38599c2ce21e5104ec82ca4477e0b6505118328c15460c79053e830cc2b32167d051983364139609f3044d82e6c3db6734b859e85b4cc69717351a7e50d2e2f760c7b0b1d87cec2bce1e472aa5d06343b29654b8b3885eec18f6163b0f9d87dec3df617fb05838579c2c2e1e473725cf0049c97085320c6876542b4a0b29061982d74154609690ab9825e4576a0c451d8e5f12e14761e3b069d858ec12760b3b0bdd8311c2e0e0cfb043882ca416ca310d0eca82a8c1a721e78afc5c57a4d916428b394595c8c9d861ddf0f3f8773c14be0a7f0fdf82b5cc717658b064a85a54eb16268d0f769700aeb174d61062497fe2cb17498b04ca9a62c2fda2b5eb4c5c7bb4fff1498ba7459ea2ae317394d04295462e2bce1fe70b1d832ec2b4e16fb17d053a2ecd162c0138a482f9acd174d610f7693352f51716f3354556a2e2fda2d7ab545c5bb4a1314a8b843d8e402e51716d70bdf87b34db09428b8f8b87c3c9d860d0eb645d19cc168a5d0b0b208790411e20cf10578858a43c52158f0fc78214c3e8a15f70b7985fb42c92097b0ebd85dec2c760b3b065d8561c2bce21d104f388b6c2b3a2bb91f295742ecc160957066785e7ce21616f326b0828ec2c7615a70bf68d902e21716f3046287d142bde0d1f0bf68bc049c170b3b32be5d82e159a76e92a055982e3bba08532c0582ef42f7a1fd3061b9102c2de608c50fa28587c3d3e17ed3a05dad545e01540bb3c9834d411e9440b8b7985fb4fff1580b8eee8214cdfe61fbd043e82f4c126e16f30bf69214adfe716f304299b7cc123a0d1d0aeb820bc107e16dd0ad3858ec14764d61046287d142fda3f98b6f9c23143e8a7ef321b987bb4d8fa0b3b0ebd85b9c89e63b1b0eee82af42b7a7af2bf79c31043f2e17ed0f4e87fc4182624d1041a8fca2f5e7263905a756bce2bba1f930ae182f6417720d2b0595877cc2fe60c9b04ed87e6c167a34fd0b69513ce13c20be10eee8214c3d465373055e856f4129e0b4f0bf69b1f4167609670b738310c2f260b930bf18324c18665d730af354dce1a826223214650dce2fda7972beb9caa1c16795d738b1d8569c9305) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3faaad0bda05c102a2d9906258292c2c9609f30ef985fcc1396096b0aad8796c14c67f272ddd9b8ec3e456817a5f397f9c2f965fa70505859fc16d66a60aff3c200415b20cd93df387a2c2fe61d6b37405ef9e100209b12cbe87ac297cf1dbf31f397e9ccf7963e7840082b6419b2091924f387a0415421ea104d087ac4151609f3060d821b293cf0b19053787a9418261ff1054285a1c3d0e163b049d828ec2af62a2706a45eb9e10020b490f79857cc17e609f30ef985fcc151608cb04e587b2c2b56164b056c833645b3240a704d887ac42d820aa1054c8c854909a16590ad4876a42f097767840082fe4f8c24a670f79857cc17e609f30ef985fcc1a160a8b0ec58272c1956096b0aad8796c2c960ad9066c8b6643e3240a704d887ac415426e6705029199cfe4d6e678ef285c9414c638db0adc87c8a8ccf0b490f94877c48f760c50a533c2d24814e77a70ef282054fe4e7fa704e58572c3b9609f30ef985fcc15561e8b06028281413621eb10f8c87ca473297fa7a7d38976abf4f09cb31e38772a9f4f4aa704005de9e934e15e516cc87da4189609f305458762c13960cab0bf58216c2ab60ad93ca6828142cc61f190558877c417861e0d0b06828b2934f7f272cc091a9c4fb615cb0ee5957143be617f3062d82d6c17861662a353c2004180242a72ae292a9e19b2794d04d08b2243d6142a7840087a04666a0a630b3182f0c10b60c5b04f9877cc2cb6168b133d5229e1a8236810f8482e84148940a78ae69fc9e8cca1dbeaf93c344c2da56f27b6e38bb629e4f1ef30605827cc1416096b0aad87a6c77356b278fc9913a4aa4e09f305458556cc1aa166304a58d2fc138629c8aa93c312c3db64bc6a293c302c79fa6ee923a95a49e5b320c4b0b258252c13e617f305058556c15360bdb165e5d89e8afa0a62ab13c7e7ca64a0c5ea313c7a9444017a27853385b9c45ad6a278aee82cf4e4721e031a885889e2bba1ffd0b018d3ec14c56c27b94582afa984f3b2505c25d09e2f8242aaaa13c22cc87a964278f6094862884f0c4b0b25827cc2fe609cb3813c2a6ce1f5502796cc98352c04f6b5505635009e16920c2905488b284196216cd05e855f1e10020b490f5087a042d8275c5065852f1e3f2660d522348b012c78f09f30bf98312c3d1660d4b6e3c556c3eb609f305058562ce09945c78b6687b446d121eb0b4e3c777414aa16550f7a8277ac38f15f5287d827d2fd8f0cf9062757b1e15460a78b763c27343b9e4983363e8569c1676163b04c382e1c2bce3f44b963c77741662647b377d8250414321e190ebb8233c3f9e092f0f97856042f0209cf25a382d14a18f08110fa282314169e094f132e91d1c3c2a17153483987ea8e8f2d3919168b56445b2397ca5a3c7de42d12081136a394262868f2b8d168687ea43ce16d478400878542e2a0c95057c85be42c9e0c4f2ffd9311c3dca26b90f6d8276c2bb61ddb155c827cc3be617f304058272c19560d2b05f987cac15360c2b26fd876645e1a5c47858c8b5f4e3c94c47840085774a60e0d1905929fc1cdb02498705a79a41c8f0e09f30f058272c14562f0d056c82e642f3279870f7051e1e100215dd0f7985cac591a5987055585aac3be617f30ae5878ac5e1a0ad905cc85e643d027987a47582cf2b30f08050f788a0ea930f15dd0bd2876645e1a09cb0ae58772c13e61df30bf987c2c12560b9b0f6d830ec2c56159b0fd5877ac182a58870b9187e8c7e460bb90f618dba43b1a0b3d0489821cab10f1fff0ee6917ac3b864a7b0fd185b8c6dc17f07844d85a6c3d3609f304058282c13960cab04558302c5e1a0ad90ecc937eaa60f094f1fca9a41c169e17a50ecc9641c113609f304e58bc3416323e24ac83d241cdb0169078584907ea920f1fff0bd287664f80e6bc30f2e87b745a321da70bd38202412761f3b1492856ec18f609f30638827ac16a21ff50ee65f01e2bba17232f2187e8c3b9e1ec3363e82cf416761d7b04a482024524a09f3065a8272cb5e62f0caffdc556c3ab60b5b04f9877cc2fe61ef30b958226c15561dcb1f22937ec2f4a1d99178682c641a3239a4a6fdc2004169e2c8d20fd82c24c3f60d1905928bc34100a0b991dbd587ee6f8a094ea0fdc25245e320a44af7dc58c4f5856efb8eee963ec14aa16550ec091bee13be7afb840887bd4667208c7066382b1c2df2163b049d82cec3ef615e70add821ec174e21d11cdc87b72b1f71dc52cbd5a3ee11361dcb387dcaafc2bb950fb8eee87ad4400d40fb866c82b643f32085919ad53dee3bba6e43177d87ad4136a3fa70afa56dee13960bf325bdc2a6c7c89737b8aad82d6c13e617f3044d8772c7c896d7b840082c8411420a4caabdd3e04bf41657b8400833042e821f0cacbdd7fe496aa4d61059d945eea316718b1f869ac62fcf736fb1f22579ee2bba1f930ee18270c2d8616d90b6982cf42f3231b4b53ddf5f479ad4a7b8fc98770c3f460b231b7085b4c550e17190652830341271547b9be7834eac8f71fff0fda936ec3cc61e370bc787cbc15be1f3f057f85ffc2bfe15e931c553eeefff22b5ebbddcb424d8fa16511bed51eee3d9a6be8bdddc559457195bbb84008312c2c9609f30bf98272c12d60bf3183998c0c3d014dbb8aee87e4c3ffe6a3b05218790c12860d4304698334c2fae08370b478263c125e175f049f85dfc17fe17dd061e87bfc2bd21f79325d8b894997552bb8b4a8b00417ce1fe7059d832ece6f14cbb8b79877149a6954bbbffc96a2ac9775d3b0eb987b942fca4b3b305d85fb486764f3ab05dc7b142d3e1d99066c8e89417714f3b84318556c16b609f30bf9898943b961d6b183952cee3b8a17ed16aa8e44486771ecd3e9ddc78c18fd5d3b930c8556c3ab60b5b04f9877cc2fe61ef30b158772c5aaa763b043785be42de617ed0ee2938eadc77307313c4538eefff224ecbb1dd18ec4f120ae51312518ee16327d0304f282b62d4771fff2fc5827fc3bfe1dd705eb8323c151e0a2f04af8557c147e097f0abf87de4f1d61e9504ca878542e2a) (ReplayFast.packedGroup 6 0xa8705c387714d35e081527a79433c13e61ef32ff38772c2f9617f3050587a2c16d644aeb4d7d55c49e4e527124c19f7f42b4e1fa70b1d832ec3df609472feb8227ce1f6283f0be58298c14160b6b193e54abe1896164b04a5827cc2fe60a0b04b58556c15360bdb1342512be19ea6717047a562beb25e0b730bb982054815e65cd3b97502be3f264ecd2dbe85b4cad9a45ccbb97c200416920cc92b1387e7c3fea598127a79433c13e61ef32ff39cd3c3b9617cb0bf98282c3d160b6b04d887b0419e9592f85a4857743f261dc523329e0bc3f8a08252b1387e7c851a6c7d2cc0955c416760b3d0ebd82a1c170e622724c19f7f42b4e1fa70b1d832ec3df609472feb8247c10b24c26bc17df3a492fa794f2dbe8b6643ade15af3593833e4197e4cd51fd89260ca4ba7dfd1623982b4167615a70ed387e9c3d761d7b040382a1c170e1f470b73858ec12760cbb30fb87bec180e15e70b0b85f1c3ace0c1704a398f5afd9f15dd0fc98790c128608d3066985a3c14ee664f0431826fc2ab61f5b31fa827cc14160c7f0f798312c2b165026ba67c771456bd54cf8bd587eac13e617f30f798226c3b9628551f225433e1a160a8b04e5825ac13623073062853d3e4eca734f0f79827cc1396096b056c823d42e326a26b9a7c2004bfce1e810ee585f2c2fe60a0b0f4582dac4869554f8f4e8fb7c7e1a09dcbca7d253c50aa497d23be5253e3de60bf306058e7f413e617f305058556c2bb61e9b301e5593e89d22854b327c57743f261e4304a185a3c14ee08630aad82d6c3eb6333504f985fcc141617610625875ac2b163803067a5613e43120ae124be8b664f9d24ecd2b66917344d715f8fa5aa82cec1a761ebb0ebd8201c150e098705c387d1c158e0b2706538299c2dce1f793047876dc3e6e508f1e7d94974fbfa49830ad3858ec17761efb05b38579c2c2e620f0ee287a749502428f0be082e241a820b290bd0856843cba1f4d04b482d94d705428f8eee8214cc0e67a610ed09c20417c627c3061985c0c2cba2311197887ea45935508f951399ca2c11f16cd04e685734ba1e570f0ebb87f3caa1d570fb9879ac3caa1e1fdf151382afad61f080f15138583ae61f69c73e879543cce52160ebe87d9ca4157d5d0f84678767c3f3e50f7062f5543e841e166134e39883c139e1dcf3efe87714129228550404857cc3fe61df304058286c3e360beb0fe682754179a1ef50594878d42d522fe6b107c77147635420fb87b8205417ca2d9906258592c13e617f304e58556c17e60a9b130c96bdc3b8a57f7056c833645c8a4427179d824648fed57f7b7fe8777c8cc947f78eee8214cc3ee16550f2a87e04137a69c70b8f82fbc2ade525d3efe9260c2b4e163b05b38579cd4ee6dc324fbc30cc2cba0aa304a6587de41ae1f1f3efe9260ca91a4ef78ad387e9c2c760cbb0f7d8251cbfad5af78eee828643c321dcf24c18569c2c7615e70ee2833645c8a4427179d8593c169e094f04b29dadc45f63f44b87bc7714c1ed50f7951392232c1ef1ddd3a3b859543caa0c7d0fc0826f43bbe69c723bbd4974fbfa49830ad3858ec16ce4677273b90dde17120b29042987a8c3cba094d06a68288c2ea209310534855bc2ab216a30639835142e3e1d99066c8e8947e454e778b2482ca43cba1fa906a6519de3e8a171f242b9a9de3d460b890594879742aca094d06a6824c42ab25dc30b515d1de3bba4637060c828642c321e1904978273c3b9e7dfd24c1982b42b4e163b0af399edcef6f1f45275b82d3acf6f58b72d5b89ae49d6e0b4f059485aa4c9460b4933fe90bf4884e09cb0ae58772c185209f30ef985fcc2e4a1fcb0b1587eac182a0ba50bd28593c3db209313b1b53ade165276b7858485594148966b79c6c82ca42aca3f44ad5bc7b6c2bb6494d2e2b827cc2fe6094f05a78272c17e60a9b1c6c967f416523f4505b28593ab16f16490404982dc4d725c573c0e582de10a6663705a79715ca66e094f16dc9b70c2e2a0a15061997b1c2c9e17a50ecc89492a66f0b4933fe90bf4884e09cb0ae58772c13e61df30bf987f2c2c561fab059485aa43f520869061485c94182a17a50b2787b64ec6f0c79222b9fb1acc6f0c891ef4518deb46e6a7b04df568de8cca0cbf305694974fbfa49830ad38769c3f4e163b049d832ec3df60c070af38585c2f8e1d67060b8251c76365fd70f8f87d14a7ad5fd7b42b835043e120ba10ad08592497ae705705948785442e14bd78efc9eeec914d53d78f8f98f5eb8ae26b930eb87bcccffa09f30bf78272c15b20cd90ecc87e6410b21d6f33e19a1742b5d61d784009fd5c2c921da1060882d04178208210f4087e6419b209cb0ee5827cc2fe6089b05ad9635c3bb2786337468d93c16521fa904348b324ecc61d6eac6bc56bcfaae1d6f067c82ca416ca1fa927255fd5e100208530be0835041a4215a10bd087a04d2ae15af3eab875bcad860cf90619856945fe97d578ecc8336413961dcb04f985fcc3f96092b0fd585b64cbf969578fc98214c3bb274610b4882c64f0c615cb0ee5877cc2fe6162b0fd58d4042da609b30432830cc182a159d069282c94400a17eeae2bc7b6c2bb609f30bf98272c17e67026a22bc7e4c164a0d19282b5a15e2f824857942c85922e0af388119ac5415e182a2115164a5015e2bba1f9304b18558c3ac60b6305a985d4c3ea61d8f0f9787cfc3fba0a3d05298254c3cee08f92c4b82d1417ca17e520539e25c118a1e1f3f9382004892e55c5379396a5cb62e17f30565875ac19ea08f50baa87a04153209a1046c56a5e3de615f305f9827cc3be617f30545825ac2ab61e5b0b25826c43d624097067a5125eacc2167ebc4bc5984e12d5897b04b859843b8a709785708b19c3b7d60978ee29245a812f0b493baa856442c1a0c29043185b443e4567178400826c4c84e1eb0ad8bc200419161e8b0b258296c12b60b5b04d887ac455c260d5272682f0c10c63d230f9187a0475764026a48bddd9c3c3e7ae72d0b92d54139a15cd059d859fc3b7e0d3b0ebd8a3d4c7ea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb1061985d44ad85ef018eee8214c2caa1e55063e832f42ade525d28c58834417c649f6c380d467c4022619edd80c77145cba4e0b0b737ac06bf160976d580d4974a3165ff910e88b11c16760b27065385f35b2020d410eee8214c3b8a4a817c80945ec19fa0be30ad085e8414fa2311061979406169208290beb828dc8ad1f901b8c68db437203093b047d764062fe239dccc80c569417c62f09040b8285c2c760b3b04938329c6da217cd38c6704069ac2275b04ee7f8063bba085305de82d0c3e866ea30b3b7380744020976c700c5d442b421eb106088b0141782082106619ba330c0347030f289cdec3e720cc30b317a806929ebc00d500c7b6c2bb65c5704f985fccb6f6166ec900c33ec174e5902d100c777410a617630fb1a700378032d552d1f77006888608a6ce00c7715c00209955800b60041a92b8016a00c28ec1a76163b059d85eec19f63cad0f386e00699323db4ec00c25ec3af6163b059d821ec3ce21fa918c06c00612921d7b059d92a2bc003265d0ec9680062f763db5285f85be4aa7d5fff851d8ec44eaf94fff947a9bff2efff1fff0eff8775c191e6dff397f56ffe12f6163b051d90afae7ff1fff0ae68b55418ee3e45057c823badbff1fff0fa282314153e0c1f257f8bc0416760cfb05f38fb643ffe097b0bbd858ec1976086704f39ebfc3d7e1ecd2c4d821faf5ff08531c2d8aee4a7a94aff8fff98bfae5ff1fff367f98bfe3ada1fed0f5f85734c27d6cff840082d2410a61fff04d6956fc3d7e1ecd0ae6821fc18ee0af90b7c991ec11de1faf0aba879d486c609cb0ae59326413e61df30f798312c1356160b0b1582aacbf7e527f04a4825ec2af6163b049d87dec3df615e7060b8c40418e20c910b2882ca41a8216a904b48348418520b5d0f408229418660b19049c82f8c3b3a2f4ca93fdd1fc1a92097b0b1d87dec6826310126b95d1fe10021fff0f7885fc43fe20d41060f834843f420d190f40831c419221dc0afdfc7ffc14760d3b0b1d82cec12f60ce7067d825241a9208090f7887fc416520c1f05849d7f4153e0ae33f8c9dff2ab7f1fff391a82cec10f60cfb0ae38589c134e60bf043f85fd4139a0c770b7c9aafc1476163b04bd825241a9250bf2a9f5aafe857e094906a4992fca17e0d40a15fc25ec16f6163b0f9d8219c2d8e2efb30e3592fe10a60c610fd083424427e0d4d0f3985d72a17f0c211204582febe7e433f319f82522be7f1ddd051d822ec76c6163b065d8231c2cce2efb0afa827d42baa0a83053e58cfe42a6433f84bd82dec2c761f3b043385b1c9c85553fb89f858ec13760b510638820c43f522428b89fc28ec3ef62c12b09fd91ec18ed413fa98f913a440215e3f8ae687b3414ee0c7f2baf9c78acc7f0bc30eec98342f47f737b396f568fe2bba1f930eec955ec9f0249d13068508fe5b0a6d80be1fc8294a63e393eb61fd9f7c2bb94c3fa95d9e0fae87f172305318556cd9be0b5abc1fc77145e364b54b41fc770caaf61662b81fc7b145fe9503f84008577418061e03062c8f3f46efa17750ae087a02cfbf1ef31e7e89f9413e60c03128852f7e2bba09cb0ee5827cc2fe6089b05ad8986416794ddfa2749d77e50aa531eaaefc5bccd3bd65df8f52886c487d979df856c9f37c19b169dfa5aa97fe416760ac7053393dea83bf09c1110c5fb7ed23e1f92af6fc556c15360bdb3d9e5db7e16921f9306728319414ca0c29361a85b4a95bf285528135cb7e2cc623c10b618270c72757cdf84008afec2bb96cdf84f985fcc1256089b0ee59dd7a89bf08011f2285c8cbcf66d7b32bd87a02a1bf0d19059287d64f89a2ef4afafc5fe413f16f5fa14682cecc085775fb57e9c3eaaebf0995269459d7e46467be7056c5ed7e2de61ddd396385a2480ae5f8f352f9487c143216190ebb8233c3f9e092f0f9b823e4e2be564f0ee7982b4f439715fa98f8773cc15a5a5f1ec49987cb0d27de927938593c2ea252af39cf95072b4bf67bd04e75a97e3bba0a550b2a87954101e1d9f0fef824fc3b6e08f93ccf8777ca4ba28f5363e9260c167615a70ed382b1c2c76093b0af385f1c873e579f33de8277aaf3f661f2c349f7a49e4e1751295782d34e73f2d9905118ddf4895d439f8b309a71c40222efd1e7e9d67e19860a2304468d93c1299799fa70c94c7c13be1661301387bd2a33f45270aee5867ed13e46ef3493820042bba45c70f58833442da25c4d324f827cc2ab60a63199e8788c13b60bdb059e877cc14166ee904458252ce63d649f840087bcc3e160c4b398f5a27e10021773040a89ae444b645c70f6d8276c17b609f30ef98282c1516088b04a587ac419a216d1398fd009c3d01531fa2749147c102a26b90f6d82f6c13e60a0b05458252cc1a9451f8fc99ac9c5b32691f86258252c697e09f305058556c17b63d1caf0fc2f943e8a58eea70fc5f94102a772f330fc20544d721edb0aed827cc2fe60bf322775487e2bba1f793a6785984fd9e4def0f5b834dc3f6e5fdd05db9470c2f6e428d363e82cec3af60a8705c394fbc2fca26b92cc087b6c13e609cb04b582b6460e60cf5047a85df4d44d53efbe7482d143e8a16b724c19f7f49ded4defb43782d1417ca17e52ab79cbbc3e8a61ef28f799734157d51efb593907bac3df46650fcf507be8cca0cbf21469b1f416761d7b054382e1cc3ed46ef85458562c13e60a0b0fad9d89ae5df1fb528e193c9c3e8a08c53a779b09cacc21feeba77d63bc18be566104f7513be1516096b2257563be100215dd2bce9f7a4b0d244af04b5855ac3ad60b6b1bbe827cc3be617f3050585b2c11360ccb05ad85f2c2cc64d6f05ee875f411b20aa10b2c535be2bba3c951f45555be10020b490eb882dc42ee21f7105e485f242c020d010fa485b245c9e08c523328583ca386586904d8991bc13e60d0b0635825ac2fd6091b0aad8236c18a20cf50b318570c2bc62302b237c577411360b3d05fe88b9ad0df0b49303782f242f9253a2b037c2d24b15e0ac927d797f74157d4fafb9459470cb302428d363e82cec3af6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xadd1b688569c3b4e0afd0b1d824ece2321f7b0f7d8305c2fe23303156d82ca583420a1517e76a7862bce1fe70b1d832ec2b4e16fb056e82ca42e1260730bf882cb5834217a13c8c67b8611260c5d67706bb86561a4d60e770fdb8416769200fb70c77742d4e16e737809b8cc4f861d930b81834b42ada0add0b848c9c3d5c31dc50b79b2b8610a6d9215750b5e8541c2c9a10f698f824167616e7427085fc41652c1a10fbd823ec15f617a10ad0858ec12761f3b0ad38289c3b8ec860c270c79ec3af60b27065385b9c2c9217cd0ed0b9e859d42c1a1147c875941042a7a0d070c777410a6fc6105c48768410d21fa960d082085c6c27635059d8329c2dce272f388c93e3418661de70bf3824ec3e760a270ee385fd5a6c20b93068185c0c1199d3618eee8220ddd41e3618429a99842c761f270f338339d7cc2d9610ff1b3a844e5e1d930be682cec18e60d270ae38589c127617f50ba385ed41199d9618eee8214c3d460a7d06218319c14ce0b93049d82cec18e6174705138571c2f6a323adf30c77743e2608a305c9855cc2e061e17068b824ec3e7609c70f138c8eb4cc30b470f638309c124e08670b0b85fd42f9a1ddd0429afa8414fa17b50ff1823342d5a0c73045391b0c3b25fc61ee3089284c0e5dc61842985fc43fe2c1a105d085e842b4290610fb2825a43df609fb0efd858ec12761f3b0ad38339c138e1e276430c2b742fea1f2d0466831cc3b25906184299d8d416760a8705c38239c2dce1df93b5bade8417c61f2d061989c4415b9b7a19bad8bfb3af431e5d0b2ebae83cf431da1054469e863bba1e7b0b7389cbc4f860a89211082e4bd743085376d08db7cc0e61da160d0a068417c60c330ef387f9c12760cbb0b3d85bed3b43285905447b6863bba17f1059487dec19f616fb0b1d82cec19760d470f938339c164e1fe72ec685f3440fe0afd0b1a7268610a60b290fbd85bec2c760cbb0ad387f9c4e69c1a1b48183043034308211be789cbb7d431ddd0451855cddd430a8304666ba86a8f64d60e750c77743fc63d3b0b566da863bba0853052187a3c3c5e0b5f05bf85ffc3e7a16bd0ae985bcc3b8a09ad6c90829fdc142b4a10b3b9358414761e3b069d858ec12760b3b04bd8569c3cce0ce70fb3833edd141b4a1a09f8b81411360a9b0f4d827cc2fe60a0b05458592c1816e920f450c7a8c18860b930bc98264d61432859303987cb413b9e0a1ac6a85e0c827e167704eea74859642163b0fbd85d9c1652d72119b6878546f91d7218f519c4fc161217f104c98352416f6177b0f9d832ec2ace09e71e4d72c8612f60ce704a4835242fe21f2d06a08764c3e120d0904c982ca572021f66ce90c28ec3c760d3b0b1d824ec1676097b067387d9c19f6094906a482ca43e5a0b0917f6764863fea1e9d40907a48640225026d490d7e2c2cedc921afc5826db12431ddd042982d0c3e860833196682f1c91aa1fc6c090e08843d069e210bc1bc5033c438e210588822442f06e5c0c710ed8842f06cc40db10c7775b4420a550b2a85e7c107eba217d10c5e0c13bdba2199bc85bd3b44317835910b2884d9da16bee510e0d0410be1dc53fc06c8863bd21d7704e791e34102267bd0f9b6088610a6e50169e0820741a3a0b1d0b8e8575c2e1e17cf04178597c2fbe083f0bbf87dfc15fe16ff04e982b742b4e1da705d3858ec12760b3b051d8309c10ce15bb0be38229c3ace1d7b0563b64041a82b3c10b5f87775b7820b3110c487dbc3c622cad053e820d4191a088d0fe185543b7830877608087715f2020d490ff1822b4afa5b3c19513973f3a783eac1062082904162217110f8882244125208970b4b8795c16ae09d7041b830dc3c6e093762e0b970611ae09d51d98717070382171704ee887443b4e17a7059d824ec3e7616e70ee285f1c3ace0c7b0b46859c42df27862c0e0c777443120b971b209497443a215a70ed382cec2c76093b053382c1c2f8e168d0646827f414fa0ca305a685a0ca839eac18429a5504178a0a250b12824943bee1f4f066782e7c2f3e1e5f0baf87d7c15be16df41a08217c3bba09dd0ad38769c174e1fa70b1d824ec16760cbb051d82c1c124e08670453875ec128e17cd6c80835041a428f41608085684174209b710c4825bca83a0c790651832546e42f900c7a0fad04136e1dc57c808765418260af90b7c857bc118a096f0b578cb64b5c5eb418eee8862412de1e310ee2be40412921fe30430829f41946541cc1a0c27742b4e1da705d3858ec12760b3b051d8249c10ce08a70563943db2a831ddd4a20b3105e282c141052a85954101e0acf04ef9c1f4102267bd0edb7c5063bba08530bb18238c177edc0128c6705077c821de9762087b3b7c831ddd5580875dc2b020abd04e78275413ba21d10ad38769c1676163b049d82c9c194e1f7b0be38759c2f9a0cad0594a71043e6e08113d7d91e343cba1dc50ac982f8c596a370d0b2695f4b38830b312d2f7b106c7ea6f5f10e8731063bba085305a187d0cec8615beca20c777410a61fb543c0876f4177a17bd052185d0c3e8608c30f47878bc16be1e3f05bf85ffdfc02218905778d904bff215a70ed3858ec12760b0706138249c114e17cd6c80835043c62541d053082d330f039b810ef482b3c2e5eab00cdc0c5775ab020b950ffb85b3c2b3e0bdf0b1f82cfc2e7e083d56c0856dc3b8aed8110e882cecaa9ded818b309fe335b036c7d608082cece9060c952aa775607760285815cc087cbc3e7eab00c2c0c24bc127eab00dcc0eca043b8aa1810edb9b1f413ba0b3b0ed38329c127617c70eb39128b43031ddd042987a8d56021781055e856f43e6e6c7d04ee82cec2b4e1f4704b385b9c18863bd90b1d85ed42f260b9306138579c17c65d8d0619831cc62021f4cd940ef2043b8a82815580875dc3f9e9c80c140c203c3fbe9c80de40c233c3b3eab00ce40c777410a61ea310c482b85de02ab01050c878642f020abd0ade8593c51ea525d28c58874416760b870fa38259c2dce17b53bdb8310c9d9a497d0bc98b66417c6) (ReplayFast.packedGroup 6 0xbc6cc38dd5cce84e0d40d438c2f9c60522a26c438c577417ba3fe4d838f9404ae4615cd364582c5b40e3647b069b701c617221e80c038c5e0c3f3dffb1840a9d9d37f6317931badbeec33f631edb04ed8576c13e61df30bf98272c3d960a9b056c833645c8ad5310b2c7eec63bba1ea3053e8d6341885ebb185d08350357631ee5181d89ae3176308f106a47cec70e2209bed9d8ca25d95c1d3b1c958a4ec61a761ebb0ebd8201c150e0b870fa38299c2dced2b10fcfafac4dffa4fff30fb982b42d0a1f4524c1949742b4e1da70fd3858ec12760cbb0f7d8301c2bce16170be38759c182e094729eb8b6642c96301122136fac6a63e0cbf24c19f7f4a4ba61f730568569c3b4e1fa70b4287d142c76093b065d925f43df60c070af38585c2f8e1d67060b8251c5b3253d6e958c57350e2192b18fff8207413ae1f0f0fe78797c17be1fdf04bf82dfc19fee331545882afbe96316f332e66d2c610021e81062882a841961a4b18b8c82c6447f584b184e58772c13e617f305d587eac4de9a8b18ef685bcd3e6188b1b91a82cec93f9b0b184f49ed7ba1631f7b067d85bec2c760b3b065d8339c14ce1fe72d4067cc78e620a9513d0927f42df60b3b065d8299c51467a270ff39c2038e63547b15b78f35c167678a8ed98c57a536633cd7059d834ec158e0a6713fd886db6663428d151374cc65df6648cc998c208c1119e3318fda827a53a621fb7047caf4c62b9add318f76a1c433a6317ed0b7987715ea621f7943887d4c63d9a71e30bdf754c6100215dd04d0831642eea177d059e7e4c619422c9edc98c20059c620b48cc98c20bc107ed130d498db71cf67a759d0f5899f341361d1318eee8214c123a0d1d0b8e87dbc2f5e08dd0ad396acc3b4dee31ac75877735c630aa30ab9738c618520c510ad482b04593dd631867da68c32c6349fd363e798c62de61d93067385b9c2c760b3b0fbda68c6174e49fd17d06a8c63bba0a550b2a820fc1a7e1ddf383e8277bc4630ae90594688c62f56086b04f98202c11361edb0bad9ecf3d8631fff0ee2a83443d7ebcd172186d0c62bea09f50f108a90bc8631fff4ae8a60c411de5b7d27de82f94af3998318fffb2f4450aa75df6c48821fce22a72352f9f82cec857e0cfb0afd87c1c17ce091704a49c23466060c1f04629e53c8412497d0fd78b66419f21eb136b585d45dda24e4b177d87fec12760c66e5e8c7ffc89d239fd1e7e821fc13460a2324a79c8d4be7e1faf059d90afc19f20cfb0f83825241a926d6b176f6d746c33e519f142a657463ffe1e831222b9c4411360a9b0f4d827cc2fe60a0b05458592c18162d99142a9835413621eb1043f85d44fa3a4e4d047787ebc19f2eed18eee9c454e46a5f3f059d90afcbdfa0cfb0afd87c1c2c4e09a705f38245c129208c70b63858ec3e7617fb0bb387b9c9c960b930bb282114132699910651964ab79a31fff20c68579c17ce163b059d8231c1a760a67177db4344488a089b054d87a6c13e617f3050582a2c2c960c0b16cc8a154c1aa5efd043f743463ffe5efd26ef821fb41a31fff0fdabbc4569420ab9043f85e0d0e028f5112ef906331ea31fff0570b62457322ae511791b9c45d6a21f45054f832243d26096562487ad4616921fff24be9b0fdd4024ecd16cc87ebc13621eb1067c85d4542a209490b848222419120b29054f823ec19f63a7b049d82cec13961dcb0ffd85c1c1a7609f30bf98e8b41a821fab05ad82d0414c639950511822a4441a0978d0a8c25ec3af6163b059d87dec3df617fb0583a09435ca31fff05b6be64492fa6c3f750093b345b321faf22e6826c43d620cf9064885d4578a2094904bd875ec2c760b3b0fbd87bec2ff60b070af3a09462c2e164737256f146100215dd0fffa5644153e3a7b18bf8272c2b961dcb0be5827cc3be617f305058596c14d60c5b0fd582d6c16d60a630b318288c1986cf91059d833ec165216a905b29927c621a0c0104d9971a417ba1f22e7c8c2d242bba1fff0f3d875ec17f63c9d05448f46c1a920b290690826043de21ff10fbd823ec15f6649f060f858ec12761f3b0fd282ea43c0e170704238581c182a2081331f825e41a4a167d04be85d944ab59591858487c2416520cfb059d8c9d3f3231fff214d6e646b09e4f272f0f6664610a60a73063485d73932315dd4d4885f74187a17830400b80442ab61d5b05ad87d6c13e61df30bf98282c3de60c4b0b658332c3b96158b10088b6647d161eb13df382a8415b21f450b2c66a4755220aff43886aa4610a6b4a14388824741a3a171d0fdf833742b4e1da705d3858ec12760b3b051d8309c2f8e1d7b04a483525c9220d4106108d3b3c9231fa1063083533892309491f29825ec6e322ac4ec48c2dcc2ee617e5040a902bb912308530fff82f4c3bfe16f31315642462de658d505708cc5412d609f306258b6646c8273f4f788c7ffc3dfe15ff06478ac1411ddb7118fff87bfc2bfeb4a0f388cbc8c747639bf2d4061c477622178372806ec4610a6f81105e2828942c4a1e250efb87d3c3cbe175f0faf82b7c2de61dc54b08859842f06e11104dbad28443120a5f04b7b64846c8215a705d387e9c2c760b3b065d828ec2b0e1d7b43f08251c1a3e1d950fa29715c19f226b9750085abbc2234d61051d858ec2d0e0c470eca82be42df2096f0b578b614a6fa08c50af787fc4808596118bc1ac8442bdeba11052f823155421ba11ec908d9042b4e471905d36a847694244e904db8b5552421b2118ff88304c613592118aeea90444d721edb0aed9715c13e617f3068f8272c15360ad9066c8b2eca07e15ef059e859f4671da411bd1f9a0fc6e4a61a2fc08eda858fc24c3eec08c7774118a1f4557f085bdc13ee1ff119c78352415fac010f008c5774ccfa1f92e008c25ec2ef6163b065d8219c2bce09e736406bf86118a1f45127d85bdc13ee28590ff88304c565e0948e3f0c26b5d5c187e186449229c2fe21648edf0c5bcc3b8a1ddd0429a7b855dc2336f059d875ec194e16a70b739bc0410baa9e106198267417c6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8f95a506f8a610a6725d0551830cc2b3a9330e714c20545b320c4b0b25827cc2fe6155b054d8b81414c6759f0b316e8a63ffe1de90b4b82ddc3e9e0acf0be7830bc3c5e172f0b7987de413d21dc50bf6a1c442b9a1ecd0b9b9c78c2b9dac29b4fe8adeb98531ecd066e942cc3f7db4298eae85c24446994298ad382e9c2c760b3b0fbd875ec6245b829859897e2bb053ae71053f660a6199e179f052f877b502e188298fffb292418ee3d890ae6a1c0411deb711043f87715c3920be55be487ebc19f2dbc90f5282314183db7c9a4a7880455262089b054d827cc2fe60a8b0b259f333b7931fff58e482b8573221f450462875b4153e0c1f4ee482cec164e0ca70b73bc1251b92159550686772619f6164705f3b88c4aa958dc9869d8261c170e0b27065385b9de092159520c6833cd13920c130ff889cbd30e20835147c627263d2675731acc6c7263ffe09650fa282a7bc393c1c90eb69613b8393f8c9068a82254132a159520c68579c3bce0be70b1d824ec16761e070b83834ed7591a6c9dc9885d243e52f931324f6eb263ffea0d10b309e53c92fa4ecd361f87ebc5b321eb104d885d441922b4c94164c556c3ab60b5b04f9877cc2fe616cb044d8332c3b964494da64c598c14c60cc30511832e412f21fc175d87e32751921569048a87c543d2aabf0d464c7ffc15c2794f24be93b34d87e1faf16cc87ac413620cf922e685d4541a208530fff87f34135ac9f154a4830cc2bce1de705f387f9c2c76093b059d832ec188e1707069d85bec8c4e0c1f2b009e5342cc60a6304e58572c3b9617cb0511827cc3be617f305058226c14d61fab05b58f0043f261d9504bc8349417420c1506a085ecc168240af15e0971a352930b490fff826cc2eca89f1205782c1c2e0e163b049d8311c11f61d95231383494183e0b292b009e5342d52166305318af042b9617cb0614a12c43be60a0b05488c5fc14d60b6b2e34729263ffe0b31323d875b50612087f0ee2ace257892418d0f74b5123789315e705f387f9c2c760b3b065d825ec1a7616fb52847512770921fff0fa282314153e0c1f26b09626b70930a3b0b9d858ec3e761f27067385c9de0931fff0fa282314153e0c1f060987fc43b26bfb10f49b7823bf131ddd0f4983225cf124d6104a4b9c4412f63e530f818ee3bcf131ddd051d878ec44a6163b049d85cf412f60ce70ec3afec42c920b05116d6ce263ffefb090aba831d43cea1ee970c4826543c2a1715057c85be411de1faf21b18272c2b9609f30ef98226c1736159b0aee9dffd9a124d61051d822ec2c760cbb06738599d49121d9373848894bc313fe8920c682f9ce2924c32ff44f5c243ffecd097b84828ec3c760d3b0b9d822ec2c76093b059d87cec197617bb0bc38311c3e4e0ce704fd87fec2e0e1e17050385c9c2cce550304f0ba22411de38d10fff879443f5e0b2921b18272c13e6089b05cda92243b260be306098eb345635a4898b099c2057f62167d5c44cdb8497be70db04817a2263bba08530b188f0049c961d9504ec91aac477e0c790441831cce1020a7d0eac830cc2f260afd4004876746311f709a6b0932645201d7098fbd9a0cc19f5e70985fe82b8cfae5c7098f28858c4ca95fb098f7487ffd9a12418d63f8a4c249ac20d3b059dba804cd561faec984c7ffc9932ea0110da87ebb06131ecd3db4913a43b8ac5090aca906359a130be70ff382cec19760d3b0b7d935847dbda509a6b0b8dc38a131fff04d6aefc51c121f45046282a7c183e0c130ff8a78249ac20a3b0b9d858ec3e761f27067385c9d7f62de098be6b3a833c131ddd06a48ce3c89d6c010c704f1fc43ffe5d2575009e8fc3f5e08ef0b18b08249ac20a3b0f1d834ec2c76093b059d8311c13f61ffb0b838785c19f60be737257082610024c993e25821c414a20d41069087a042eaa17750b9abe02416523c9d068482cec12920be750a87e0263ffe1f7b067d858ec1676097b1b4083524153e1ff1060f9580481f616630b6192f7b00131e930644825959fe24d611bb588dac7ebdcff18f1d8894c12761d87156275fc62bba1f930b0d9dbf43c35c7f18fff85be5d4021faeddf8c7ffc3d7e1ecd5b88a6dc357e315cd1ec4bbc4410a61fff711887dec11f60cfb0b7d858ec12760b3b065d8781c2e0e1e17053387f9cb09e0ae13ca793b343f5e45cd0f58826c42ea20c914d7882db513e20c3364f8c7675320189f184008577413660aa32057825e42b322dbb066c8272c2b961dcb0be5827cc3be617f305058226c2cb60a6b05ad82dad10e21f230b31971a410061ec114b266bc63bba08536858a4bc5dc620c33053e8208ca4f992f18449b2dc3c5e3fcf15678b0bc63ffe8b71043f7f3c63fea09ad4e78773c66b862eface78f7dc599e2acf184f49577b99e31dc5215fafdc43ffe094906a4a13c418ee09cd7618613c7c1e22efb30e38231c158e163b059d87dec3d8e0c270f53821ed21e317f5355f783c610ce0a670b1d82cec19f6a000dfb8c5655a2e1df71851d822ec2c760cbb04638599c3bba2efb04fa857d43d6a263ad3b8c2a241491c77184e69377b0ee31ddd177d9063473f63b62cdb8c7ba418edeb7186258f1ec2c95cb718aaeab8c316e3dd7120c6a4dc4152ab570c9b8fc5c532e1e3718fffb88c4e11a0949060f85d146d55dd718af382f9c2c760b3b0463834ec14ce4e42dab8c771532e1d571840082d242be209f10f40830a43f323b150ffc85d6332e35f3f391a90cfc721dc971bbfe8766457a9f1718aca82a55a2e37235059d833edc461a171854aa22c382e309e9353d605c613d216f30ee29382ce4699e71859283464930dae718eee8214c3ffe0b430fa187f4c106609ff753889e843ef6163b05e38cb33b4e316cd5ae8669c63d3acc40f538c77151241aa71851d8bc0c12925fff04cab5003a4e30cdd0aca82373c4e315a75138c58ec14762a26c138c21742d6a0cdd25c687bd338e309e959987b1c63d3a09d5064682f1c2f8e1fc70b1d824ec1676092704338331c194e508d0afa761c62c76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbe70b339320361b31fb55e9874366100215dd74aca2564172a17950fca821542aae1ff70b678567c2c7e1e010580820f42c7a92b10fbca4d642b6e72090f6faad642bbe1ecd7fd895ed356b349833efe97c8c2f4e1f3b063d978cb26b30b315aac8577d1ed292b10f6f889fc2f060ae10bba825ac13e60c4b16cc90fd36ab392b10ffa82734af6a2d990625827cc12d664d50f6f82b846629e9598ef482b3c8ccad528c4acc7de5e2b31ddd6fd4a166414aa16550f2a8255418fa1d570407824fc3b021f81065e826f5a8b23fb1059d875ec100e0b870563b69642b9a1ecd5bcc876dbb4b392b104ef9a71c2dea16610f41af1658ee21db728c59c62c2b4e163b0fbd8309caf45bc598eef9260cfbfa525d0ad3858ec16ce467721bb9610ba8b3d599582c8277d90b292b11fd89ebec16761db7056394c7c2cc269c6e42cea8c410227d3d0edb6c16725621fb54fcc82cc4560a156f1fd8b76a416761ebb060867e663d461db77bcc8310cd6aa0966fbccf5e656f3379730eef75e67256244e916aa826b577320b9335aa85b9b7733085371cc85c7c3e8ad4690ab792d542c620b3b3e618239c6ab5e39984298324d12522bbf06198579c3fce163b065d825ec2b4e0ce70b7dac2842f25d5998f418fec416760ac70b7abe8830b331ddd54f483064143216190f0c82a5c3aee092f0ac085e04157a15bd40cc786663d461e6706738f26b03333fb1059d87aec3cf61d7b04c382e1c3e8e0967047385b9c2d12bc98cb4cc324c3aca1644d34cc592c55923544c34ce4ac42bca36c90bb492804488a3544d54cc7a0c488a0b93044d85a6c2c2609f304058272c2f5608ab5d0c7f266a3160c32de4ce88659432ac990408bcea3593392b10f9b827343b9e60ad3efe9260cef6e15a70ed3858ec127615e70483ad4650e321661142a85cc411620b610f3082525c35215f305f9826b42c9e1df30bf99533c1a56082b0aed89ae53b4292b10b549dadc70220b4f0bd29870b0e3392b1758c820544d725ab72c5b7ac66169292b1059485aa4ed6ef51905a7aa8042c9ebba90ecc85e9419b209cb04f98312c5b320c29060a82294faadf51985b28bcf36a330853495887a0c488a0ba305c985e4c11360c9b054d85a6c3d36161304f9877cc2fe6080b05058272c145617ab0ad58592c105615db04558302c5b322855275b82d3d7432164f0f6c8c0b4186617e3620c8253c88ae0c4edd0cc76642f4a0b850bac97d7c1829ca19c958ac8641022e218d90ce4ac412924347710ce06a43e6da219c9588273df0321f370ae68ac142c9e0c114ed46b0672562b7c916cc8312c2c96094b04f985fcc14165edee20cc569410461738fc0cc7a8d25620b310bc18310c77b20b930bc98584d77d277b77ff4859845aaa39116c948593bffd392b1361fb71a525625a3f0627a4ac50fd21dcf3d1f8593cbdf6302d04b2826b4132587e9c3008c6c49305bbe98429a4ac43d9aa0690ee7982b49306525d0ad38769c3f4e163b049d832ec2bce090704a39dedcd306164f30098272c2b961dcb04f9877cc2fe61fcb0495826ac11361edb0b1587d2c3f5626b93f096a7a7f8d2e8e91fd882cec1a761d7b053385b9d7dd220d705db935847e35bee98598827358f521f570b07826fc197ed6e90b308fc6badd392b13fc087a0d27623b1ae374c2004169215dd495887b943bca0ba3135c8b0543db609db0aed827cc3be617f3068587e2c1396088b05f982a6c19b20ad97c7495f1c593e09c10f4082a8418b20cb1059e87ca42e32b4b0fc74c200416921d7105b88b27bd1d3fe694bd4bc5a391d3080105a4857743f2692b1060a8319414ca76df061485b4c3cfa1791044e8d404155241df0f8663da6588e3fb1177d82cecf44e28a30eee87f8c3d3a09d5053e82a0d74419b69eab89cc33d6d30b494958a0ca419c24ecd04d887ac4ad9a45cd135cb55a4488a089b054d827cc2fe60d0b0fc58592d72622ca10f949da33aad3080105a4a4ac492fa6c3f33af8272c2b960bcb04f9877cc10160b0b0425a9b23e2d31f570b07826fc176e92b104d6b648506520cbeff34dc8243eae09bf0b44b34243ffe92b10fe6be9a43d067b5f561487db4197e161b2894b5fc3f4d3c01157509635412920d490bf89c4fc2c760ce70bc9976347e1d9269c9588298c2cc616c304e191083f8d31fb54c34b74c3b8d326b90f6d9715c13e609cb04b58336568d3d869056c751a725627a3f135c87b6c2bb609f30bf98272c96f5d869a81fa7ec330d315cd0f668fec416760d3b1f8d935842f6edbe17034c7a755601a069c958875d42aea7b5f0bebac1c3bf5308cf0ecfa5ea43f3ebd310f5bb74c43d9a5673062f65ea67f620b3b0533b1ea6f44e28a328c59c203775317ab0fd5827cc2fe61ef3347d72ea72562c328c5d4c20443e6df3a9a1a382523675392b10b728b66414961e4b0ef98202c1a560c2b1f98776a725629da98aeea96a4127a092f049f82ffcc9aa09bf2f1f87de5ba61a5a9dc94b22443bbaa0a90ef4828642c320a970ebb85b3c157a15bd0f9b823e50552e1a9cb5487a0dfd5281a9c19499ef3fd534b5504e68997416761dcf0ebd82b1c11ce498304a489c45955196a9e3b88773c96aa60ad147a82cec3af60949059482d943f520c78e554c214c2f260b9304fa8c0b42cda0c3304c9832cce07d82a9842987a8c139e15cd7f148773c51ea3fb1132e9260c167615a70bc182b843af609670b1d8310c129215e70bc982e4c883a302d24be830cc5b320a330bf198334129da0a98eee8ad7c172a0a550b2a879543aae080f0567876dc11f2e32904ef85735fc521ddf292e8a3d4930615a70ed3858ec127615e70be3b38a57c5209af0bc182b85b122b7c8f194c7ed55462c32984e6a0ca78ee22445044d82a6c3d3609f30bf98282c1516164b060592b7baa5308010b40be4a3ca53097b6e78b00438a533a3b177db9c43f253ba290f676e4a791225098ec94c7de4d1861e9d6c90a50a413b989298f938229c194e163b049d82cec2bce0ae72ec69d8d3fc53) (ReplayFast.packedGroup 6 0xb5b0ef985fcc15d6090b0ee5995ec3dc21f210fac78616100292b10b9193005a8d2553511749b5ed80e1ee8584f4a6a15e9620cbf21469b1f416761d7b0b7385bcc3b8a2b5f0b3093585add20bb6cd42f2ea5950a2b6f2aef72a16176e16f32c7d7ca163bba1fff052a859543caa179f041f828fc3b021f8104de8277c13d2e88565d48777d54626c7d0b3082cec3af6080705c382b1c2dea16f30ee287a0c8eede8858edb91bec10220995199c7c21725628a38d842c214c123a0d1d69387821725621d730bf2820544d721edb0aed827cc2fe609cb04b58586c17e60a9b6b82c777410a6850505de82d0c2e861f43046189115860a1661142a8b55413d216770adf8771554e22d1b14b78f823860b3e45387d9e77c15b20cd9057787a7c2c3e09190accab01412ca0c6f067c87a9479a21738e282ca154cebd85058eee8214d2c0a1fbd0fb18338d420a15e90ee2bc4165cba0ce70b1d828ec9ac2a200d082c25dc3b8a2e5d0673858ec2b0e2445142a967f4464670fb0b7785664ed86099ecb02c9115180a9c051b7d9f9ec4d7e79df056c83364d142ac055e02a0814414a0bb70edb85adc156e9839153a90fb3040b92b170ecb6243780b15e91b92b4363380b92b10bb69e50b580b0801525885773180b08010aeeb201413d22d5553fc8b2ece1f60ad9066c8f9142b9a68a1686ca92c44149c80584f487ffcf6be1fcd0fb6740163bba1fff04a083064143216190f0c87a5c2eee0ccf0417828bc1a5e08af0ac085e04157a15bd0bf6aefe34ff392b116aa83364e1f6b468ddfcc77142de6f3f90ebc823e5a1b215e90f9b7cfe775f209cf0bc1bf7e413d23bd9711c82e1cef6dfdf98f51a4ac51df21f372fc5857a5033216f9057c8313c2c9e9ef9063a879d42aea4363155c92d54139615cb135c82cec13e61df304b385b9c11360b9b0acd8310c2f260b9305718584c550eb888cf7ce4ac472222d8516aa94df31df392b10ae68ac1415c2d8912d1f8593c189e09e9067ca066375f31fb56a5c87fd52c620b3b0ebd8261c170e08e70b73827a5033260ad0f0a85c559af216616a7c823143e8a50c704a782d3c3e6e6ec7691c753e7eef2164f057c833e4fbfa49830ad38769c2c76093b0f7d8579c2b76b0f956bc82d3b61f308530b4282ca42aa2b42904989507415460c3304c9ade842b3a1f3305c982bd4dd19f779855cb6de43bb28ba90f5182cc43df208870f9d85e9c9305db79c9588313c2df21f37691c9f7f55af20b4f0ecc8af557af2a69955008b6644d727d56debcc768c1746aa990f98acea35af328590522735e6131a7dfd24c18569c2f4e163b0f9d8579c110e77b7633c8313c19f216f90b2787cdc83ba54cf04a48202450b20b4f0bd28766592e22bd50ec2a39e413f2252504558a15410161ff2c73cc7e4d2562494d75b889ae45b3220812f93719e63ffe1ea30eeca36e415721ef90598b89e43b26d2b90b09877341292080979dc789e6100292b1057191e343d0615930b2282d3c2f4a1d9904a4835257f725ffb040487bc5e0f22d8529be890443db609f304e5832ac16261f593afe823047d49f0798fffa4ac43b9a09eb04f98226c3db62925135ca79c37f731fff04a48352410121ef179dc87735d7722445044d8326c13e61df30655856acebfa77fd04a799adc169debb9c95897fec5b0a8cb929be7cee613d615eb0ef5827cc3be617f30f7985cac1356089b05558772ceffa244526fd90d8b1b73164f057c87cdd2562094906a487bc55d721793044287a0c129e0b2524a6badc5b9b226b916cc83054f03a1f930429a4ac410ca16d30519830cc16520aa30498950735d730853057191e343d06fab904a78fe542fc60931061982a8ca839fab9bafe832ac1556223b04f9877cc3cc21ef3044d8572cf3bdd2b9c9588764c2f2608850b0987a0c129e2d85046294df412925ffb0404a32e6847e24117d9ca18e3a9731dcf65d487cdc2bd281990f0a85c542df20af906278593c3b860811132e9431d7672a239495892d55b2720b3b0f3d875ec170e0ac704a4835241012e5390ec985e4c2c261e836a3497fec592286390b31bece63b32abb0dd9ce4ac496aa0b3b0f3d875ec130e0b870563825241a9208096c9cb94e43b26179304428584c3d06094f0592b84e44d7209db155c877cd0c7215ab3bfe794e6115a15f53d7d8564c2d6a16450544764e614621e5d0f6e8769c2f4e093b0f9d856ec18f60b510638784e63f2692b10bc9822143d06094f2ffd834643f467f0705919261c169e9699531c85b4d0c722ab8d31cc214c1466fc98c31cc7b6c2bb609f30bf98272c19560bf30f95937eb14730c636474832947351d2398598b2ea4deb9e239859dacb63447392b106058be5489d1fc398b258bffc78fddc39844d8326c15361e9b04f9877cc2fe60a0b0fc58272c2b56164b0605be0e30873089743887e0e725629b68dc1cc23a419c2d2d8cc1cc9e85a1b1e8398478833c4c0e5c8399b17828eb107308f106788792360731fff7eec82c442e220891049485a5c16ae0bd70b798204413d2171765d482b5c84fa525d059d8299c51467a270eee8214d27b2b3d9053e8778c2baa1efd061982a35b0e215e6d9ecc214c14e6c3d8c9ecc77743d6a088305a670f6618e6174cc1ecdf00c43a1fdd9842987ffdebb216f3067987dcc2abea87106197d767abb2f1d8daecc20550d31d5d9f2ec87d3ca9a9e5d9e2ec82e7d82e1c5d9aa6a8a89c102209e9051d826dc2c76cba90ad38d90414bdf1d98fff830bc2abe0c3f60ec787679752da71637470767edb21fff65d4831dc1022eed8cf6cd0634e469eed9c958b8bc35db31fff4958a20a43d7df6d9e1788a89c1a7608bb059d832ec17ce166720c68bbec3b8a84d8cd6cc2be42df27562d56cde10c52021e15064a9d18b65b349fd1e6b74b6725624ecd2326bada345b39631059d834ec158e0a676998773662f561fab04f985fcc3de6089b1eef7d3662bbad0d9069e952ec3ceeb0d94bd4876fb09b30a3b069d822ec76c6163b059d832ec19ce))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cf0faba405411f20bb70af4b40562dda7b5ec80ac5bb58989e015dc14a7f9592420b175490821ddbfcb16ed585867f9611f215cd7280b3f9725620ae1270fae6436fcb1fff06208290414220b110b8882244125208970f2b82f5c106e1e37049b82e042dda1f7956f2bb7943d9a15cd056b85c5c2de615e90ee2bb394bb65ede5dbd28235b5bcbace5056ba979411ae88a50b79b48e410221716d2f2c7ed42de609e949588771563ca2d5505708e4442e2e0b97057c901cb63cb92b170f2bf394d87de1e58aeea4ac5c5cad8911ec4ab06484fa525d7e7282cec9d9a497d0fa38b664cebe82c904e585f2c2cc60a6304f98282c1446089b05b585d34169a085d0f1a85ed4662a0bfd151a78b97256217177e72b639579c9fce584629fbcb79cb92b12d1f8565dd9cb16f93fd96b397256244e970b287ed5fc5217170b79857a43b8a92b116aab43942fcad8e5935c87b6c2bb609f30bf98272c12d6b0e5854da9fe3a1cb92b17fb2b51a4b47e0b971052b3993fecb1ddd046287e5c3fe20c1304d6a0f64167616e71b688f4ec4e5d97658eee829542caa1e5504aa85d5c141e179f041f822fc197a09bd0edb85bcc2bd21dc54fcc85be415f209af0ab7a7be4118a0bef1e6b8304c3fe20b3b065385ab3eacbf9650bab8203c141e0d3f045f8277d0acb0aed79427e597c2ca1571044b877dc2e1e1e8f05c78583c15dab165c452827a458326b0ef0b2e4ac550ca88650429bb9943fa60c376532856fbdccbc66572328235b9ccb16710bdd831ec2c761f3b06138579c2f4e5498e332ee9942dfefa65d53285afb74cb17ed61d2bba1598ca0bbed532c2fb5bd89ca658f768777410a6c3a5663285d0c3e8609e96e32b2ea5374a1dc556d27719725621661040894c7c2cedcc65c958bba15114a1661040894c7c12ede465c958834a4186e093705f6b6c942cc20811298f85c5b50cb92b15fd2a21963c52158f0f07877b5114a1661298f82044166d806584b29977c11edbfa5f7d28235c2ddad7a4f7d2c77b5af4a0d29061b824dd6f4bf0c5445275e97874ae3a5704279e963f6a1fed63d2ec0e5114987a5846287d14103e2f01064f66e97574acba90b3b6ae97bd8a88a505df62e963ffe09ff0eff855fdb64a1ebef1d2c7dfc2dfedec4e1d2c7ffc2abe1f5f0b6fa3093bb4b0d4904a482b1d6861ada5c958a88e471d60995057c85be44cba0aef06378770d034a1e8305c1891142f26089b0571827cc2ab617db06318e6a4194a17330f8e9635413b981a5c9589fb7ce5be2d8551188556c3ab60b5b04f9877cc2fe61fcb049585dac2dd61edb0b1582bac3fb61dcb6952823143e8a161f0f4f8bc0416766d7ce952e4ac5a8d2ae456c52b8f142c3eaca505fa9d0fc3d3e814517806b29610021f93495882c342e1a0cc10f4082e6416421f5938f28a6343c6676deec52c20042dca15e5049c82d64b88d88a58eee8214c3ffedb250f3185d8c11c617d30b1b824dc171e1f8f0b978337c2e7e0bff0effbec9411f2d725e5d4879fc2de6a725eb1882cec194e518cfd92c25dc2bd2a200ed92c7ffde64a0bc50f2b82fdd59e2095ef992c7ffd064a1e370bc782b7c2bfec3258b7995353064b1fff4692820dc131e175f0f7f85bcd42e269dec692f10943ef21fff6f128210414220b110b8882244125208970b4b82d5c17ae09e9763882b5d9752171705389ab0c2f760c7b0b1d87cec2bce17a738c5778963ffed4257b128323c151e0c2f73e27d897984a15710478833c42de2162905bb8303dc44a0d0f0f4e82754155a1f270453858ec1276086706638bbec2be9e225c112857a597520b36c112eb0942d2a2c010af3858ec12f68838d612e80941491cc25d678a30963bee1f4f05cfb7b13a84b1fff0f8b8595d59e21dd6e212c7ffc3af21e9504ca83255e04a0a110f8b8595c4ade1dd6f812c7ffd3f8a16290547a2ec5404b097b0ebd858ec167615e705d39c62b3f8b1fff79e2adf142d2e1f4f34ef830bb6f8b1fff63e282f5dcf8b155f061fa8f138f8bcbc505888224416aeec71056bb2ea4d8061716e5e2f7b14173e256ef9e2c7ffc112e1df71cf78323bc78b08c5286f68f163ffec2f10ffab2ea418ee1ee90ee2bc7150b8ae9c504cab14a4e46a0b3b067d8571c2c4e09a74878617162f76087b0b1d82cec2bce9ed8f4e2d750d9a12418d72949c263e38b0a3b069d822ec2c760b3b065d8231c19ce0be70b33a1dc3bd8b08536262824741a3a171d051485afd498ab0850ad38769c174e17a70b1d824ec16761f3b051d829ec184e15bb0ebd831edc98a1ff565d4821dc2bd2b4c5064a85b1412e21e71125682d44144208310610a09c54ee1b4c586a482525c9222e40f262e05c43f7da4c5f138ac213898b08537742828942c4a1e25042fb5d15618a0a5f40b8bc3163b8ab038d862c7fd4139a09b70af4820443b8ab74504ca85be4e46a0b3b0edd821ecb7fe0d490bf895d0b6e8b16f334d175d163ffe92b17d22875cc16e617730f72877942fca0815135c8b0543db609db0aed8776c17b609f30ef985fcc10160a0b04658272c14560ceb0b0d8556c3d960d2b05f982a6c185608eb04a5891158a0a09b70af487715607272354c1482cece6aa16470eca85be415f216af04b787f34cefa1f6cc0a2c2cec174e1edd04ee82e743e3a44ded722c2004169292b10ba085e443d020c29169d87c8418ca71e50fac7e9162de6bf850662ae0e4136e15e97fc2a88e46df6a845581c9c8d4167616470eca85be415f216af04b78770cd07eb5d9122282e0c11360a9b04f985fcc1a960a2b0bd5831ac19d6155b0bed8592c2bb6f084d422e4ac43d8a15c5068f857bdf87236c96e1c8911524d23a713cef7fe16ac860a5edfc2c27a43b8acf850598b2ea4cf79cf85c958826dc102269a3391aa60a42df20af9059da88e42d5e096f05d38770c3dba09dd05ce87c743f9ab2110af782314164a0d1970c2b1614488a0b83044d82a6c13e617f30515831ac19d61f6b049c82fd4172216d5224071616100292b1396fb51a43ab6) (ReplayFast.packedGroup 6 0x17e5135cb82143db615db04db827cc2fe615cd04e5825ac17e6b0e4c13afb1d42f3e09b70ae6827a5ba61ec75f23a876dc13d21dc515afb6f85ba62e0691e7d791d7256215cd1582ab065b0ea1dc5443a761d6135e156f067c8771413d2d0d8c43ac2b8413d292b178ac9f0fd2c620b3b4958b4ec55521ffb58eee8214d982a8c150fde85d8c11c617d304bba6a55252a1e7ecbdac595c3aae1637728082c5c139a15cd066b87d5d38e28170d5dac2cc56769cbb58420834a42d2ec414d9dac7ffd2562d1350eb985f94102a26b90f6d8576c13e617f304e5825ac2c360bf3054daead43c8215710b14878a43e2e0b7705478563c3f1e15e978da875b43bda647b460a7c6d71d6a1e0f6d9285984f3be5c571f228336415b21ef73450857dc15eeac05057ca01931d6b2d551f22a9fe419b20ad9057b87b35580a0af93c398343b756b8b350fdaae8a4c8f61d6d6f9a857a5856a08530fe9820cc3fae1e8f704270ad7396a16570eab87b5c2c6ef794ce5ac214d696ae4b505e985f4c171ee084da5ac203c2f3e083f6b82792d7b16a1df70b8787715ba62289715af762d610a690b56b82824741a3a171d04e98774d9852a7f8c85ac77145aaa0cd9056c8b915580a372534d177cd63ffe09ff0eff8775c191e155f0abf87ba43b8a2d550fff8336415b22e4553fcab01411de1ecd39ff87ebd8e12087ec59ac7ffdfa6a09ff0eff8775c191e0a3f0abfb48543d7dfd358af497695aa6a16570eab87b5c3fae16370fab877b5fa29d5358eeea14d4177a1e8f77d2856fb0a6be9356c9a82bb51829d935ebd2822fd9829e9358efb8203c2e1e0b8f0b07877b53661d135840087ffd946a0c810ab8877dc101e170f064787a3c171e15e97b1ab3a542c1df6358fdaa81c5dcaa1d6d0b7982d150b321e150fa28231413ee16f76fc4acec5b021ca358fffaff543c8208f1067882bc42de216290f1482ddc151e158f0fc7857a5ffaa1fb55c14875b42de6e8390ee2825ec2af61d7b0bbd858ec12760b3b065d8561c10ce1767045382e9c13ce803504ee87b74f20608532a1389673006bd5150eee7ff579d2a1e0edfeac777410a61fff5cea82ef43fa608330f1787cf42d7a09ff0af4bcf542b7ecf5505a2877b42de61f45046287a7c2c3e08113a057cf563f6ab8290eb685bcd87aa0b4567aa70f579eaa1ea304628587dcbaa163b051d87dec9ac2708d132e82dec3e76156742ea797563d461e670673a175618860c130bc96e75610a61fff456a824741a3a171d0f6b85f3c107e157f04e98774c2bd2f6950fdaae0a43ada16f3056e8569c174e17a70b1d82cec3e760a3b0ebd831ec3b8a92b166149358412920d4943d28f6d5d40216f90bd762b563ffecf5505a2a8b54159ee755061768b57beaa15e9566a8755d39aace950fab67357256249732b916b3577eaa8c15504a875b589aa179f045f85bcd90aa9764e26ac214d01aa0a250f1285b7c2de608c50af7bc3549ac2b210f86ac28ec2c7615a704eeaec443d3a1ecd052f603562de6f10527dd6fd563f6adc94efaac7ffc3bfe1dd70aafa86539eab1fff63aab6d54159e0c2f0f17b9d57792ace950f6771d56100217010b2b87f5d78a9db55e5aa8203c2f3e0d3f5e2a72d57072ab3550f47bf65366ab1ddd042987ffddcaa1dbd0ba187d0c118608330b5e8574c13fe15e90b79b05543f6ac9550b30935841a760b3b50aaa4ac43d9aa2396a34ba80415de372511df7255725621dc519b685be418deea010f66a8557fc020a7ee0aac56fca5861dc50408aa9c45a36f614f72aff655ecaa1de9054bbaa53ecab1fff4958af1542cae1f4f05cf85e7c2abe16df4a4a857a5872aa3950b79875b43b8a69a3057c85be412de16af750087b342aea5ae3052f6f1563ffeac550eff8775d2329ac55c958857a510aa0b950eab82b3c117e949561ca85bcc3ada1fb5642aba804135e16f90ee2bc56390ab1ecd5bcc621563bba085331c587d8c2e5e173f045e87af5292a16f30eb6b38051f2a1dc526b08a205c3318f958fdab3a53ef2b92b10fab95c8cd8fa428d1d849260c51ea525d059d8569c2dce163b05b3aab64930628f549ca83254bc659395c2cc8785535b1a3958ee2aea53872bcc1541cac75b52929fd95840082d243ffe0c810540877243aee1df704078323c171e94950af485bcc3ada99954d988583c512e4c3ecccafc654851a2c473a21a1c442c1df1958487bd5943f6a8710c8cac30bc187ea195851fabb65292a1fb50ee2bf253bd2b1fff051f834fd4d2a09dee74ac2fb4102288a4fb4ac5bfc2d7e1ed70b878597d1529a69585ca85d5c141eb914fd4ac2e7d54c9ba958fda877b58f499a9584e6b8593d52b16cf68026aa5617da2b6f445262a563ffe088f560a6ca563ffe0a8f690a64a562de61ded539268a56659a9a71143482f1bf92b1d6d63d26f2563f6aba28ee4ac77742de61ded6a4a87ef45cba88a551388339ba92b85655532652563ffec7150fdabdc55912a15710547ae0a51e2a0b36f44ac27a42fda5fb2e44ac7ffd412a1df70b878323c3d1e0b8f6ff2682563ffed005578a827fc3bfe155f051f855fd5db1af15c20abac051e2b15cd67f27dc5610021fff0b8087c5c3bae1637700a71c563ffebd150f8b82a5c2cae1d570f6b8775c3fae16370fabb94042de61ded4452bf454139aa2d9066b7f457b6620b16de8ac7ffd242ad005460aa94543c520a8f7a8ac5bcc3bdae514ea8ac8b6d9d420a7cf28ac27a4f6d9a5158fffb6454147e0d3f5c8ac22fd0ac9d9158eee8214c3ffec6150ede85d0c3e861fd3041985af42ba609ff0b79877b413d21dc54b0ab60a5374aaa71168d94b0dec2b58d504ee8a605964196159513834ec1676d630e30ac214c3ffeb21505e9877fc2de61ded445287714544ec839172e6c857d82ad2158ee2b9e93242b1fff0ab8877dc2e1e0c8f0f4782e3c2c1e1ded58587b0563ffeac15d532855fb982bf2856f62630563ffe1ebf04ef856fc2d7e1e0f05dfa4053882b0c375bf261057c02a09df0adf8217c2d7e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x158f0f1f85ffc13fe09e95f46823e55a1acba90adfb60a4544e16f32ffc6fa362ceead0d0adf820443ef2e5f50f41877142de6aa71168d884243af6dda4e346fea34105ecd0cfd46e6a35751b16cf0f97bd433351b1fff51468303c151e098f0bc7827a55a1a1e0f0b799edb3451b1fff424687bfc2bfe1dff061f828fda91a0c77568687ffd174a08110f5f752363ffe08f972fa85e0d652a1ebec246f9c35be1aa88d0b9f856dc11f2c50cd446c777410a6ed0d0f3185d8c11c617d305ff825dc11f2e5f50bc1b5c94177ddf0d852082d5c106e1e37049badf942e2e08f90bc1a8e5411ade70ded868290416aeb7e50bc1b3a5411addb0df58685cfdda19eb0d8eeebb4343f7a1e6305ff87de5cbea1783674a82efb461b1fff050887c5c152e1dd70feb858ddda1b1f7962866b4363ef2aff4e686c7dfc3ef2b50cfa86c24bda009b50d8fff8575c111e157f0b7fb1437e21a1ed70b8785f3c2fbe083f0bbf82bfdcbea17837d327c4361002de0d0b408325c2aee0acf0b1782cbd792aa3950f67778362bbaea0d069e82b7c3e7eda0d0edf85bcc13d217ed0ee2b74c42b9a1ecd0f3b9c78c2cfdda0d8fda8e7354de9ea0d8400a8834110216570eab85f5dcbea17835bfa87d5b441b15dd5206824f42ebe093f04f4b90343f6a16f30bf687715e76215cd0f669f4ec14ede40dd54a826fb481be80d0efb82e7c2f3ee5f50bc1bea5410bde80de7fa87ed53feaaff5040085774172a17950fca821543c020b01041e858f42f06bbf4cffac20041502aff58bc1b97d39febd7f504078583d6feb0bed619275fd7bd2aa7f50f6fa40534feb16f30ef6827a43b8a6a7addfac7b7c2de616ed46fa856dc2bd21dc57a6cb0fd5dcaa081538f1a4ac53be9c3f5c95882f943e8a0b1f56faa77d62bbe1ecd39fa6b7d65a121fb13bdd637d7256215cd04f487715db029090f2fac7ffd2562cbb555dab7bd42ae208f10678858a43c521f1705bb82a3c2b1e1f8f059bbd4543c1e15cd209f8343c3b8ae894ef7ac7ffd0dea1f4f056785f3c185e1e2f0b97af2543d9e0bed537ae229413d22b6ec37ac777410a61fff7a7a876f4177a0b430fa187f4c10661fd70f47827fc2cee9cf5420a856fc3ada15cd04f4a1c4339eb1fb54d4a829fc17da16f3514a7d3d63ffe9f750eff8775c191e155f051f855fc18eeb2950fffa4ac43d7eaed90ae687b943bca17e5040a89ae4582a1edb0aed827cc2fe609cb05f9b14133eeb085368ba824741a3a0b1d0b8e87b5c2e1e083f0b7f821ddb6ea1d6d420a87ed5ed29db758eeea4ac5bd8a1fb50ae68f624827e1fbf0b79ac2142b4e0ba70b1d82cec13d21dc505a38309c154e1ebb64c885985b122ac194cba82f943e8a8e01064f835342e9a65730bd09c40b32eb92b12766925f45b328e0104d8832453261d175d73a877dc101e0b8f069b85fb5bceab1650b07779d63f6a15cd04f4a10e35ceb1ddd042985fb52f6affb50fda85bcd74ea17630fb185f4c3b8ae630dd3ae4ac504ea) (ReplayFast.packedGroup 3 0x7ffd549a1de90b4b82ddc2e9e0c2f0f1785cbdda19aa4d85a487ffd049a157105e48225c3aee0c8f0f4782e3dda19824d8fffa8134178a0a570f2b82fdc119e159f0ecf8597c12be1d5f05af8237c19beb7f50fcf85bcc3ef2807104f4b4134192af04d5e9887adbe09bb8290eb693eeba09bd0150eb687715bf51a04dc6c6875b57f1a0a975d466fe363ffeb78d05ab82f5c106e1e370ef6ab43411adb78d8fffaae34181e0a8f04c785e3c17da1e0f0bc1b97d5705208f9059b6ae363ffefd8d69c68798dda1a15fee9c6c7ffc2fda1eff061fab43413da1ebefec6c7ffc14861e3f0bff827fd5a1a1ded0adf636363bba08530fffa8c358d1a0bbd0bde8290c2e861f430fe9820cc186e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124)) (b20 : f 20 = true) (b32 : f 32 = true) (b43 : f 43 = true) (b56 : f 56 = true) (b60 : f 60 = false) (b65 : f 65 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b78 : f 78 = false) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 87, 113, 120, 131, 153, 155, 156, 168, 193, 207, 208, 213, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 43 ||| neg 56 ||| pos 60 ||| neg 65 ||| neg 76 ||| neg 77 ||| pos 78 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 65 ||| 2 ^ 87 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 131 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 156 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213 ||| 2 ^ 249).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h131 : (2 ^ 131 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h156 : (2 ^ 156 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h65, h87, h113, h120, h131, h153, h155, h156, h168, h193, h207, h208, h213, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 156/2=78 by decide, show 156%2=0 by decide] at ek; simp [b78] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 208/2=104 by decide, show 208%2=0 by decide] at ek; simp [b104] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b78 : CertH5.Sinz.extAssign p w 78 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (78 : Nat) = CertH5.slot 13 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (13, false, false) (by decide)).mp ⟨i, (coord (q i) 13 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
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
  have b104 : CertH5.Sinz.extAssign p w 104 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (104 : Nat) = CertH5.slot 39 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (39, false, false) (by decide)).mp ⟨i, (coord (q i) 39 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b43 b56 b60 b65 b76 b77 b78 b84 b96 b103 b104 b106 b124
