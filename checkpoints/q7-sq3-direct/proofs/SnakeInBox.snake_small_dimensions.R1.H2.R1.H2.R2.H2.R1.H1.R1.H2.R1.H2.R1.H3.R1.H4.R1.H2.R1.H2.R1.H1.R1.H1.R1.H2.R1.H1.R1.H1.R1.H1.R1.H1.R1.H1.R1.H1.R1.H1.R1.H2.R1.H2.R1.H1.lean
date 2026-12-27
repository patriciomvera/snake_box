import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139))) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))))) (.fork (.fork (.fork (.fork (leaf 9329238147) (leaf 9866109059)) (.fork (leaf 10939850883) (.fork (leaf 9866141827) (leaf 10939883651)))) (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))))) (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))) (.fork (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 81922811273347)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 108311358775427)))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432583) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))) (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 23641312026627) (leaf 41233498071043)) (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587)))) (.fork (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941))) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 42334217707533)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))) (.fork (.fork (leaf 81000834017453136398098442) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253))))) (.fork (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)))) (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727))) (.fork (leaf 43432789811215) (.fork (leaf 43433863553039) (leaf 43432789794823))))))) (.fork (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (.fork (leaf 113811198713999) (leaf 96217938911367))))) (.fork (.fork (.fork (leaf 113810124955783) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 82209907429036952849072140)))) (.fork (.fork (leaf 82209907429036952849072136) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))))) (.fork (.fork (.fork (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))) (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357))) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 83417800140907063963435012))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)))) (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))) (.fork (leaf 84023517438318590189256710) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))))) (.fork (.fork (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401))))) (.fork (.fork (.fork (leaf 48929945346057) (leaf 48929945329673)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 88520954929301))) (.fork (leaf 88520954929289) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))))) (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 14698143899)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 103914386186389) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887))))) (.fork (.fork (.fork (leaf 122606218076303) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 53330676293663)))) (.fork (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649))) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 55528357404677) (.fork (leaf 55528894275589) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 88859811120685952352403462)))) (.fork (.fork (leaf 100617059360903) (.fork (leaf 127005875364007) (leaf 127005875298439))) (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291368085293949090) (leaf 127550160255335989672951942)))))) (.fork (.fork (.fork (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 31338833174537)))) (.fork (.fork (leaf 57727112224777) (.fork (leaf 57728185999369) (leaf 89462576903014139050622984))) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)) (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 33538124898341) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 91276186993368266130636814))))) (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))) (.fork (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085)))) (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242))))) (.fork (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 33538661834773) (.fork (leaf 33538661720085) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680295)) (.fork (leaf 34638307680279) (.fork (leaf 34638307581975) (leaf 93694038668630720082395158))))) (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968320663) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))))) (.fork (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 136902151184567))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184565)) (.fork (leaf 136902151184537) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047)))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))))) (.fork (.fork (.fork (leaf 4362592289) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 4362543153) (leaf 4362543137)))) (.fork (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559295) (leaf 12953559225)) (.fork (leaf 12953559217) (.fork (leaf 12953559201) (leaf 17248559293)))) (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))))) (.fork (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083))) (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893)))))) (.fork (.fork (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 42336097181701) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348))) (.fork (leaf 97926681115943859833552900) (.fork (leaf 117111747322053) (leaf 125907840344261))))) (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 117111747289221)))) (.fork (.fork (leaf 125908377182341) (.fork (leaf 1630279) (leaf 56630151028807))) (.fork (leaf 43435608825863) (.fork (leaf 56629748359175) (leaf 56630151012359))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57730333745223) (.fork (leaf 48933166964745) (leaf 57730333745221)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 57730333745161) (leaf 99135754527527676485877828))) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)))))) (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128106595147973)) (.fork (leaf 110514274869385) (.fork (leaf 128107132035271) (leaf 128106595147913)))) (.fork (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544))))) (.fork (.fork (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 51132458688581) (.fork (leaf 42336231399437) (leaf 59929625469003))) (.fork (leaf 51132458688525) (.fork (leaf 51132458639373) (leaf 59929625468941))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)) (.fork (leaf 100344827885064449117683724) (.fork (leaf 100344827939109294114947084) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))) (.fork (.fork (.fork (leaf 52232104534087) (leaf 52232104534031)) (.fork (leaf 52232104501263) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695)))))) (.fork (.fork (.fork (.fork (leaf 113813078204559) (leaf 131405532684431)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713815581685712470158) (leaf 1712209)))) (.fork (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945))))) (.fork (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 1744981)))) (.fork (.fork (leaf 64327403610181) (.fork (leaf 48933972254741) (leaf 64327403610133))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726246480931749908) (leaf 134705007206611)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121510330785941) (leaf 134704470319301)) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 122609976631495))))) (.fork (.fork (.fork (leaf 135804116164807) (leaf 118211661586583)) (.fork (leaf 135804653068487) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))) (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 53332287332425)))))) (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769417) (.fork (leaf 53332287234073) (leaf 66526963769369)))) (.fork (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)) (.fork (leaf 136903762043093) (.fork (leaf 119311441764505) (leaf 136903762043081))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 136903762043033)) (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649)))) (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 53332555767885)))) (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693))))) (.fork (.fork (.fork (leaf 105181121517887267174711324) (leaf 139103053717709)) (.fork (leaf 121510330736797) (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)))) (.fork (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))) (.fork (leaf 69825498701855) (.fork (leaf 122609976598687) (leaf 140202699579551)))))) (.fork (.fork (.fork (.fork (leaf 144476007398866557538517150) (leaf 1843297)) (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018385)))) (.fork (.fork (leaf 53332690018337) (.fork (leaf 53332555800657) (leaf 53332555800609))) (.fork (leaf 106390194929471084095537232) (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648))))) (.fork (.fork (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))) (.fork (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133)))))) (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913))))) (.fork (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313)))) (.fork (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))) (.fork (leaf 136904835899593) (.fork (leaf 147497805479605312215908520) (leaf 138004616012003)))))) (.fork (.fork (.fork (.fork (leaf 138004750229731) (leaf 138004481728715)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004))) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129722695761) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 138005018599603))) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 66528306044981)))))) (.fork (.fork (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300)))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 139104933028021) (leaf 136905641205973)) (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511223) (leaf 69826975162423))) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))) (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 2039929))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440164409)) (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 141303956283625)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599003) (.fork (leaf 17114816755) (leaf 17114816699))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 16846119099)))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))) (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (leaf 4235779)) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483))))) (.fork (.fork (.fork (leaf 4301323) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243717)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4292877) (leaf 4210959))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043)))))) (.fork (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4292893) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (.fork (leaf 4325663) (leaf 4227365))) (.fork (leaf 4243749) (.fork (leaf 4276517) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4276519) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4292925))) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4260161) (leaf 4292929)) (.fork (leaf 4325697) (.fork (leaf 4358465) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4276549)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4309319))))) (.fork (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))) (.fork (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323))) (.fork (leaf 4227405) (.fork (leaf 4243789) (leaf 4211023))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260175) (leaf 4292943)) (.fork (leaf 4309327) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4243797) (leaf 4227417)) (.fork (leaf 4260185) (.fork (leaf 4276569) (leaf 4227421))))) (.fork (.fork (.fork (leaf 4243805) (leaf 4292957)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))) (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))) (.fork (.fork (.fork (leaf 4243829) (leaf 4276597)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4276599)))) (.fork (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (leaf 4292991)) (.fork (leaf 4325759) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4456839)) (.fork (leaf 4424077) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4538779))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4522397) (leaf 4538781)))) (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4407723)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029))) (.fork (leaf 4555181) (.fork (leaf 4407727) (leaf 4456879)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4440499)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4555189))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4555191))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4407751) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4538837))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4538839) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169)))) (.fork (.fork (leaf 4456937) (leaf 4506089)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791))))) (.fork (.fork (.fork (leaf 4456943) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424189) (leaf 4440573)) (.fork (leaf 4489725) (.fork (leaf 4522493) (leaf 4407807)))) (.fork (.fork (leaf 4456959) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))))) (.fork (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067)))) (.fork (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))))) (.fork (.fork (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579))) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859))))) (.fork (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))) (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))))) (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 745491)))) (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (.fork (leaf 1925139) (leaf 1925267))))) (.fork (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 112160387203096)))) (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 745507))) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211))))) (.fork (.fork (.fork (leaf 1925155) (leaf 1925283)) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (.fork (leaf 98967589650476) (leaf 100067101294636))) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246))))) (.fork (.fork (.fork (leaf 109962840309806) (leaf 11677687854)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 942147) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 112163608428616)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 15772221512))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x5122f88a29d80ee20f1707af01ec00fbc0fc707e797c68b55a85b42f9217c4514ec0771078b83d780f6007de07e383f3c95d4862cb3835f11453b01dc41e2e0f5e03ef03f1c1f9e4a6d431659b7af88a29d80ee20f5e03d803ef81f8e0fcf02da57a6af81213480ed20f0607af81ec81edc0f77028916bd5292686ae434c03778288f3436080284a46f6c2209808280446025a01d980ed40772077503bd81dfc0eff028917ba110dc5eeb422283b3d133405342d83da38877722dacaf4d214e199e05b42bd3166dc1d9e853a2d55b7b650c4c144746eda1a540dd4351e6c2fd1a082c44d5aaf6b21fbad8dc17e919d4de02430001804191e064803248325819ec0cf7077d81e600f3407fe02ff033b80a24585f2f4122658132e04cc04cd015600ab40ab70a49a3d391ab48d5b435721a541a5c0698035201ae41b1c0d4f0365034bcbd2e886e2f4281114649e87f6470721c293d1c0b6b241c2383c1c2c0b9e075381d641c7c075e149c043c499d6dc511f6f04006c2f8333c0a745aaf03fb22dac908e8b9e05cf97a1d0c4c4dbe07d32b688539413e2b0be0b9e55210f4e4222831683fb42d3c0b683eda431317889166e50e7195021f1118cc05152f3703d39bce2886e0222817659fcd617c0a740bb7a4b3229f2f289617c18b4053403fb22ebcb65e54ca429c829bc735a0fa647dbb794820c68bdb048d0aba10d928d9646cba1a540d300699037501b841b5f51f649d210020800d85f062d014d00fecde2645d788eb5110e044102b3015780ac205390537838390e10870a470d23e991f6e8e0f0384838581c3624dc072b81d600e5407502f1791669097c24e920c70bf66c2f8237c08dc2b5b4503a301c13ecd8675aa9585f062d01fd990bc8eb6b0be07fa462d01fd90c585e06422288eb5110e0e0e4385238691c1e0e16070d838b81cee0e7f03a281d641cfc075e03a8043c42e24d85f029c8176abeb5617cabf4d4ca45cf4998aeb7814480b68589f2d951760408d45df443bc83c9c0fd8106b43d2361186ebc1001128ed85f2ee321024102c088e0447811200892095b03b281de80efc0ece43bb363c5173c05342d999777892897722b0be23ad4443838390e148e1a4707838581c360e2e073b839fc0e8a0759073f01d780ea010f108198c5b50a7257d60777b4f852bb4333cbae85dc1478d83eeaebad76e91e2c0f3f64d2214d00d2a0d9f3a3b58f145cf176c4bb5e886e2ed9b62ce6bfd66dc3c2b22660f3259b71e9f040044a3b617cbb1a88eb023b023b80f2808070407012980952078043c8217440a685aaf42b2014e414de49440787a1e250f2494c42eca113b26cad617c0c4c1447462b13374a9da53f94bff585f2cdb83d190f4a5aaf6d978297c0ac80539053781e79aac03cfa080085fa6c2f82068134c09a7026a81da00f040f0703d703daec3fd66dc3d0c23a80eca078c03ca966dc3c0c10050948892f2ea4a11e008f2096603b283c1c0f180795079b01448b0be04d12ea622d9c16d40b6b079321e45088a053a02ee024f90e34871c471d2383c0e180e1b074d83ae81cf6075c959d57a606679744ad12c33ad199e053a2e8fa1a000efc079907bb03f380fe20ffb0289013440b6857a62b72a2e78ba6c5d101fdd0588022292aed0c4c14475c7d2376d0eb2875c434a8383c1c3606ea0707038ec1c7431fa1e4383e9d0fb8ad622a7692975cac411a809a25d0e45dd01de80f2807b607e303f680a2405b42bd3174450bb96c1a1fd4daab4437486dad8e017e9b0be05122e0d2265c0998055802ad02adc64da5cfc430103b9c1f7407ec2bb322daebd3410010bf4dc852e78a2698134e076803c101eb809ecaf552927040044a3b617cb990888e0447811200892095b03bb22daca1408b9e2675b36f81db6d511076ba1454b534888602200c93d83620e0e438421c291c348e0f0384838581c36071a039001d640ec0074903af161a01ddecd579f1d05b404a3a33a9b0be5765453d029ec1e2c067807dfb4281b44c0b9e2675b36f80f98dcaf689821368290a90ad443d018d409f0aeb0b90f07e16840941b40f7cdc87469701ae8b92c50f0257f8aac50e348e36471ba383c0e120e16071d81d201d740ec7070f01c840e2a0744b6f7585f04370c93d13dec54d0707213980fa88e0f03330fa2090688ea703ac81582e28c1be0194cacaa128e85fa46753617c0bbc0bbe033e01de41e4e0f6b03fa22daca1408b9e2675b36f80fa0dc4d44370c93d1c1c870a470d2383c1c2c0e1b039c03a9c0eb20760071f01d780ea010f12e2881f65b85e454d47f7a1ae5a102506d034a81f091af40ddb028a813e4180c861a09bb161cc3e4c1291b0be4cd00493d845ac2f943c095fe2ab1438d238d91c6e871c471d2383c0e120e1603860386c1c760748075d03b1c1c3c0721038a81d100eaa075c087897078b85e0fef6dbd942043e1417e9166e5c1f426d144fc290a887a268aa1ae51aec8695034c036fc1bd6460824170c8e973a87c282523617c99a0106755e35b272c2f96ca4b7fc8531053317039aecc8f9b43eb22dac9a8f6236b8085b3c2d55ac93db8100790b7730b6b062d15819173d6d6ab0be0776476f23b6d16d64d47ac0d040044a3a2fd919d6d85f2ddfa2058111c088f02240112412b6094e025501dd9b556db33193682dacac0c886e04430c93d173c0e0e438421c291c34cceb66df0383c0e120e16070d83b6d0e340720072b81ce00eb2076003a4838f80e54075e03a8136bc21e20ed76c3403bbd9aae1b3a468d01a11195e0a960339230fc0c18d873030a030b9a21d6ecc1f7e07e903c816aad649e85b42c2f9580994c48b9e0313171b8200217e9b0be0b6b062d16235173c0b9f2dae22b5815ae056c078d83ee8080a0bfa2675b36f81f36db68287812bfc5562871a471b238dd1c1e0709070b038ec0e60073603a403ae81d8e0e1e039081c540e880a2f2dba83f59566210f82dbd83dfd18de101d42a10c4e51bd48aba4228834b8afa086a5090104a44321017c4b0be05152d3d4a73859b944bd09b459bf455f014507e300f8f43eb22a68139c214868af84f68437040650db086da434a81a6098188deb1598832391fac8c6ea25f5b5a478b483282002251db0be5aab443702218649ec853470721c210e148e1a4475823b8101c04a926db8383c0e120e16070d968fd0f0a871a039001d640ec0074903af01d42c345617c09a25b1c07dfa299816d6588c43e622e7a6df414540a280ed768c78eda82b281340133c5aaf4443cd1685b5d8a087b322daed07c251d19d48bbb02ef03dac0fd80ffb2d8e01fd116d614c417df0445b55f040145fb215a815b40adb03ba01e380f620fbb07ed81fc81fcc5b0a44cd015700f44d6ebb479585f0289016d2b8a418b2d82411140a75686e08008ba72885b446ca24c5108034c024e9093889ef427c21c00083c085a2889081b8200a2fd909a404d604d781da41dac0f0603c203d7c0f640f6f03de16adcb57285882d71218b099e733e29a2486260a23a376d1bbc8ddf434a81a600d320d7e06c70367c0dd406be038001b180b6856896cdb82e780f38d85f267b01344b584dab10d9b83da915dc1e6a0afbb67cc3d641ea50a2a5abe189b8f6a8252211642288cab844af90de87b3a316a6894297c0b685689429d01e71174f653a0b7250e71ed5585f02c454dc83f0333a2d19414480bac040044a3b617cb4cc84460447011200ee2077403bd01df80eec8b6b2c4bb4965a1e004a44321017c4b0be04d126df0aac595fe0edb438d238d91c6ed511070781c241c2c0ed7471d81d201d740ec7070f01c840ec20715039d01d100a2a4ad94878969c80b74cdd3422b024385ad885ae023312abc4b54129119d6d85f28810603981e850e8570e825a919f60bdf04c7a00082002251db0be5a3c2d1d223ac11dc0766078b81e500f32080e0253012a40f20b26d05b5943a4b098589742351612c09a24dbe1558a3c3d0e348e0f075d168fd166e0646437a237a90d2a0d2e06ff15ca5150f2c32b0be07924a624dca83f522daeb8fd68dd199e05b4b36f5a322d17a3fa916d60c5a960307e045b5943a6ce0d687cb0be0eee07f703d1909a205b4255da189988fc2daec26423a80eca0f07078f01e450a240b6b2429b6235163533de0b105a122d0b016d0b3e1684eb0be0bba03cad15ead07da0dac2f83c781fb553720ed007aeaba904a46c2f9680d11d4096603b281e30b36e18d74d26d9d6ac2f953710ef4079407e3166dc0a2407a5655da1898288e84d106eda1a540dd44b5eb3e30542047bd9bb912487f88252233adb0be0a1f056796758a9b88bba05df817840bc4077a03ca01ed81f8c04b1033f166dc95768626028a83e19b3b050e70ff1585f059bb806825222fd919d6d85f0475025980eca0f0703c601e54b36e18d7438d238e91c1e0e1b074d83ae80eb810331905bf7dacdf161e43f0427de5fb416200a2459b9ad510a6626a359b88f0b4abb85174bf784a3a129119d6d85f0497814480a68594e453f015001dcc0f1a03d801f781f7c07e8067f95aa199d04a0564d2329b5288e8b9e02e881f810d3006950313018a018ac06ee4378234f80d5c06b4035f01b001b3606d106dd01b840dd20dd706f581c000e0a06a9035c925681a5c0d3604af237d80d34159c0235164d80b324a1743f1216e415dc596611d68dc858ab854db073ba383c1d364ccc2cb503df92288856802b2d690a954145a518dc49ae09f506422c2f838390e108e1a470781c241c360e7703ac8397c0eb0075019320165599980afa058382f6c16aecc42063f811700a1c3e3a128ed8a02c9894be9940aca6d4a23a17440d300626031401bb90d5c0dba03708375c0e00495a0697025791b5c593602cc82f6da20d2bc0932e0bef42f714368d9d410010bf4d85f02b502b5815ae056c077503c780f640fda03f88101408100bfa03f4b6299173c05d12be4221b8b0848541229988eb51c1c870a470d2383c1c2c0e1b039001d641c7c075e03a8043c42066316d6666014e414de0f9b43eb21508150c0a8707bfb3031a1ae0695035481ba817de8bc62bd5a1291b0be04be048d1166912d4849a446fc59b82002251db17488160223022380890076503ba01de80efc077642891617c199e55fa4a62017e10bf28bc62c2f81104110e23ad470721c291c348e0f070b0386c1c4e0726072b839fc1c7c072a073f01d40296c10332c5da15900a720edb6a8883b5db1800eef42f3550bac2f816e490ba045905775802ac2f9712828915c7cb14c58ad43c0214d09c2e86a946ab21a540d300ddb06f59451ac2f94be8199e0ecf07a781e040f4b580ab0be0eea078d83c781fb407f1ac370588b12f099a02ae03b380f440f37079f81e900f395e9ab0ee587e02891623509a40769078303d7c0f6452fa0f3955d60200217e9b0be560644d30269c09aa076803b501e081e0e07ae03d881edac26c2e981d9c0780079b81e840a240c5a99ef0f6b03f60c9ccb09c1e9209488bf66c2f818313db88659030a02a580d18856945eb10cbac2fd06685fb233ad0c84585f0306231fd0cb20cfb4ad30bf64675a18240c14068203be03cb80f7007e407ef03fdc1ffe05b4028915e9896c8569999810ba6accb0f76b0870b9fac0d4dbb4298889110f12be8862510698940b096a4242c77985fdd5c384a3b6005097c04a52c0b83f59b00c453311d6a1104110e0e0e470d315bd1c1e0e1b039001d402066340542b0829bc0fac8a9b048d02ae90da086d14369234b80d300699034f036f81aac06f6024d223dc31b00f7f4229022bc908a1686b006453311d6a1104110e340549e0838390e14c56f42b20383c1c2c0e27073b839fc1cfd152617b6045e169a33bd9d631033859b05a5abff03e6d0a7317be0a3223ad4443838390e148e1a4707838581c360e2e073b839fc0e8a0759073f01d780ea010f108198d01514de07d66beb03f59afc02576431b130310d2a57c2af570d9f4369236990d2a0699069b037f8200a86f606ed343d8577016e4ac24859542f502459d1b41bd11bd48695069701b101bfc0d8f037c343caa6ca15900a720a6f07cdb5ef83eb41aa41b1c0def0653347ca4a203f59af50862629d7895d90c6c4c0c434a81aa41b1c0d9f06f783298af568a861a3e223e809e828fe128e895e686b96d9959884212606410010bf4899604cb813301334099b02ac01568156e5765456b02b5c0ad80eea078d83c780fbc0fda07ef01fc4080a040805fd01e8529269005435721a540d300d3b0352036380db006de037a037bc0d8a0ccf029d15dd4aecc8fd6462d02c6d2032901d05f5944c42d0c333c0a745766462d02c6d191c8b9e05cf812009b7c512f47cda31b809b40ca6a1b357520fd357622bb0a3c5cb32c1e50b32d5d7d0f3259962cca840044a3a23a811d608ee03b303cb80f008ccf029d15d450b100445a9b30790593695819173e0b9e02fa136f81e1ed72e443701100110c324f6270038390e10870a470d21e151c1e0709070b0386c0a2a41b1038d01c800eb2076003a481d78ae6050660f250b37289506469558a1c691c1e0eba0860033ad1b1e06f8028e228ed1374064e0653267050d0a628208028bf642b502b6815b6078e07df01fb81fbe0fe60b3295ba9173c570f2b4c95c2c7ebc2e9890da87a244374e0c83f5216e4ae0e56eb0f45092f2536b28150a6849a443130511d18ac495a034c01a540b2a86ee43782e3ed0d5c06d10354834b81a6c05390537943310d94069a03e723eb92b38cea6088b43d2adc0d2fa2b0301e89088a1faa17ec8ceb464b8193019355992ad548626297d15818288e8628062b0376d1bbcb1e6434a81a600bd80d7e06cf81ba80d5c06be0380017e563684d5005e3125f0ad8a56ba64d08eee8200a1291082c0966079b01e0582f6853a18f03429d14cd351a08028bf66b5b22b6a7c6d5acc1e9e07a5ac370bf64675a14e8ad568c970326032680d01598a92f3586eacca4a6d95770ee6078d03ef80fca07e8297d01e810a7456932b0301f81ad368626957705dc2b4c25310d9bc1f8909a2372165af22b3eb48421b890a604450fc10bf6473ba39ed1c1e070c074d83ade664c1ec01ede07b903de159a8a5f4079c4268814e89a248626062d03d9d0bb8567842988a9a87adc33a99a1a944746eda377963cc8695034c0367c0dd406ae0380017e592c85d5210dc52fa242981e71088a3d9e0b1143220a7456212b21358181fdcbee242ee01898288e89ea03140315819ccbf2506eda37790eb2875c434a81a601c1e0e1b037501ab81c1c0e3b071d13540a2563c8707fb329811f4ed4ed0fb904016436920b191328fee4313018a018ac0ddb46ef2c7990bb838fa434a81a600bd83f2503aca3add0eb886ea03570383c0e180e1b26a8039ec1c740ff644a332b210b7204250b31086e2436920b11fdc862602ee3266ab03a1448abac07e94667957e910dc560924ad87a18252216e415dc326402caa2cd8746c85a544bb8916829d017710e4558110b100c5aa19105120667957ccabf452fa07a3214e87dc4862618da5259aa6e2297c0ac80565029c814e814df55ae10dc482c4a23b4be80c500c5603130376d1bbc8695034c035f81b3e06ea035701af80e0005f958da13540949eb405452f814e40a740a6f03cf23cf99a8c616218b42f4692bf040042fd2206809a409a604d3813540ed40782078383d780f6207b603dc03dd817f605122ac8a2e78ab62886e2416321b40c4c4a4f62da03cdd0a68495a246021ae50d2a50f907ad229bda02c333cab320f3742e882e980a680f664899353710c4c05390537925681eae8f5a687ca1a540d720d8e06f7923010932051e4dee0ca6829d15658a87a3d9a18b404d126df03d5d14cc44ca0a2405b42abf03cddab0a8a5f0298829981eb48f5742688176549d444c90c58053a062d03d990bb845b4a9b9092f2674014d01ecc91324313018b0aae8886e245dc8c0aa6ca159014de0f5a45d792568a1f286950375394caaac81e900f3c9e8e079f23cfc0f0007a10767014480b68046a269fa511d1bb6d4ed034a94e3879d4251d19d4d54e2aa422eec0bbc0779079381fb01ff40512a2970770078b03ee80fcc051228b79d1d84a3a17e919d4d520430001924192c0efb03cc03edd1f4c851202da0fb690c4c495a2a948257912340a9b11a721b250d948d96434a834b80d3006a91e8da1a580d69440608008d5b4357321111a5c0698023f01b281a5e919a080089476a8422058111c0448022483b6d0a240baf02da154441daeca692a870eef82a101368a44a27ee2988506402fc3356d0c500c56a19305120200353bd08180f0f670ba1e25175e06a94355235590d2a0d2e034c035e81bb60dfe06bf81b449a8c144703c2b29a40f248b6a89d954e502da52fa86eda37790d2a069806bf0367c0d7c07009a8d040042fd22b5815ae056c0202810200b6850f37dc5515ea9b3075965600eb782fd233a90a24543d4300018040c900649064b033dc1df6079802ff033b80b680baf2a5c01fe9a976899a055b8524d1e9c8d5a6903929ac0d2a0fa643e223639593cfb690c4c50d56e430b372a1f8fb690c4c3ca9292d83d39a1aa485e26750100108028bf668738ca810f888c66028a9519092b44ccd124b0c5d0a8f6106346ada1ab91a5c06980365036b80dc00d2f2a3ea17b071fe54870417a10600af4081b62d7a8ebc160e0fb743062199809c4185083a3058422d7a15e43194315e0200acb7172bc04310c42d46585f7a2ceda20c1005097c0bdb05f7a2f181676546562aa022bc105e8470422e0231c16b48f96437023719153c0d2e069b035ec1b0e5cea98a21292080286ea46eb2375d1bb48695069701a601a6c069406ad01b581b7e0d8f06cd035581b4c159c24ad0418d17b654484427022fc105e8b5b42bd02bea2d7c1001128e881b42c002d6d929404c1024d21078c8042668a4b63d3a0b68531429ad9509513345436692e0f3f98db150cda4b63b3aa85e8f1b03d0b4968b97d50ada81414934c324d0baa13a59950f0aca6b0f250f3a65348f4782002251da70e538829f62103011d6047604770255c100e080e0253012a40f0a8baf2a09929a43c942cdc298854092276136ada8160780443dabbca9e704a4a92d8780831303158288e8ddb434a81aa4a800a37526028780a92c943540f00abbc443d8dc884bb6863626bf218a0288eb1d7569c21bb94b468bda069702cec1b5c06e06883040044a3b4f65102c088f022483b5d175e4a690777aca810c68063627c7218a0288ead38437722f6a87bc10010bf4d3ae456b02b5c0ad80f7f45d794f3c94d23f5a166f4f32a4b2d325206705151950218d898188695036f01ba80de818f469e0213447aab45920f42c533150a8251d99d453af29db22f380be416d912bd1a3942d0a37fd11340d2e023821b80fbc412fa65e4251d19d4d395449794be99348ca056536a17440d2a0698031301ba80de806ae03801256812bcd35d250fb2bc0932e0bef64b31436867d54e281e74cabb428a8511d1bb6869503750c6d08ace1b371e8f05dc292d4abb87dd51bb829a014c414cc519b28d69467ca6fc8f3f69a407cca9b92189820668e9b474f21d411c1e0e16070d81c681c7c0e1aa331536328b283ce963684d59431403158288e851522b38376d1bbc8f47434a81a6270042e78980a50d526aca511d287f48b6309c15f89059040042fd22068134c09a7026a81da00f0407ae02020203c17fe07a8698e14d1d0a680a66079ba3d5d0bb9481ea61a892f08992189808d40515299ca1744175e456703da256a1a1ecd3330dd505da1b8f92939722e86ea4b7221a5417b40d5a036481b581b7e06fa07038251d92b4058004af325280aa0830e1d368e9e4707838580e340e3e1122025197aec128a1334099b055b8524d1ab48695034e01ae4d2bc10010bf489f72982a2698134e530c292e0f37829a02ebca6108626226550d51b909439c3da546e0a4be892f04cd14bed0ee00f1607dd0747528a12692175f4be699e129b60800d2f04206147b0a416d29c286a8dc84a1ce1e4a080089476969a2058111c088f0224011242988152729128235ca31e512d076d21450a5ba862625914f8ea96b217440bf285f842f213e3917b4b5aea1aa37212873ca4e84a3b4a9029881457291292691940aca6d434a81a600c4c4cf0431403158288e8d3b035481ae40d980d9f06e781bd00d6806be038001c140ba206ee4378325681a5c0d3604af237d80d34522a0ace14aa01574caf0054f1285d09f545a60a8a3404169c217b85f7c10010bf48ad702b602fe8a5120f9b6942a40cd1d368e9f470781c300e4c0e6703ac83998196c41d14200a7fa90ccc0549028c014850a44842420b90542026d14a090c4c50d51b909439c7eb42ddc7dc4d267434a835681af406c406ff149a51bd48deb437b234b80d30069906bf8363c0df00d760369013e1157484990a47231b9a1e4323918dd30320d720d8e037a037bc09f08c8e424c831ba700d4798a4ae87a142ee0b7ca602c189a602cc4a04488aa422988145728f614894a49e878058e09481e905d49246368524a47673481c76dc524e8d4c150809b452290a498c6d09576d22303130511d1bb68dde46efa1a540d30069906cf81af80e0006c626a3028b81e7cab274327148ad1d6e870c073d8dc8431b23d1e0ccc339a2b22543a080089474447011204fdc35f9a3d435fea3fc4abb43130511d1bb68dde46efa1a540d30069906bf0367c0d7c0700036313518145c4bf75593a23dc0c9c1e5504a3215a191141001128e88eb04774dc09920affe020668e9b474f2383c1c2c071a071f324e82002251d132c055a0a49a23ac11dc4bf70787ac8d57ff01033474da3a791c1e0e16038d038fa8cac36391b1e869506970376c1bd45146080089474675229dc14f40a7b03b803ee8129e0f3f42ee146ed132c099b1ffb050350f98861a026d14721288e8ddb434a834ec1afc0d8e027f227ed97ee8c6f217d05fa6879042b50fc2863502dc92b08180c894646eda23dc0d2a0d8e97ef1d1d46cfa530836942adc0a68053105331466ca33e51ad28d4a1f511e7eca6c0f9931c2076723b7980063b6e957686260a23a376d0d2a06f428b2863601e8e85b9a2c707804787a1e256383000e0f428f9b653607d68a5b14648957687804787ac706895cc7081d9cd12b1db70cea68c22376d0ddc8dde434a834b80d300d7e036101c028a2433a9288e5176455702a7ca2f08c6e031a833e95a708dff488d512e84ffa42ac322417e9a2140c066896a35fd1a5c0deaa2c30d9f4368a1a540d300ddb0a23d10b86370c70d13fe89b6114d05dc0268cbfc82ed14354a8fc17e9a215353628f41b460ef20f2707b581fb01ff4051228a6240cd1d3c8e16071f145400f4885dc7aef099a02da12691223641ae0b694526a284988117dd2e1644cb026680f4885dc97f9175225910cfa84cd1442d286e2fba1bb68dde46efa1bc10d2a0698034c834d80d720d7e06c701af80d8c069a9a091742080131320f7d31321eff04e80a1309b7031a89fe829c31fa9950218d00c6c45bf31e505fa46f5a1a601aec0dfa027c227bd19b68cda4309030e95b3c1aa51aac86ac434a81a601a6c0ddb06ff037ae88641a510d348695069b01bf00de1439a0dfd439a1a5f20da09d014339a9706b946bba1a540d320ddb06ff50f1828acd0c82002251d126e841a047d0206d12bc884f92d50d5a0364a54e8b518b5a859b922ad950538303d14189a620431bc856c37ee873438390e148e0f070b01c681c7c224455630b6ba19d4e1f19d70c6f654105fa46753226d20fa0cdb686e033e90cb80c06460f0644867521a18322418d92bb428f994d028fe128e95a219d50e77473da383c0e180eba075b843c6668c174818af4322128e877403c7095e85ed2d38a8502297c156c0ab7285aa11180eca076903b881dd00ef4077c03bf017580a680a66076723b6d09a336fa960088ea03b303c181e2e0794079701e64a15605340f010531053301e259a9c3c3e080284a4447b01e050bb2078a4268caf584a3a33a9199e509645dd817780bec86ec434c81bd8bbfc251d19d4d067453b029dc0a780a7b03b801dc81e2c0fbb07e303f38129e09562840214440bf4d06c26aa341a43234c53080ec1ef90a245079079fac9400fc28b776265099a055d2367d0da28695034c01a501aac06da1e3d024e99c3a127262985d0e0de0ce11469b4835837a320bd757c144a830d296581e92a120bcc06360b8f05f982002251d9f328cb72813a1024088c088e0447811200892076503b481dc40ef4077c03bf02018129c4e854675340a4a07086760633832391bd486f6469701a641c0c06ec27a813e609cfc899604cd03b390a740bb7274eceba8323233a90de88dea437b21a541a5c069906ff01ba00dd80cfa468d817d99f2e17a20c6805716273040044a3b3e6911d408eb023b023b80ecc0f06078b81e380f280f2e03cc8201c094c04a927dda26581334099b02ac015680f00853a27ee13fd9a0088b370ba1a18d00de8869506ad02d3d3edc191919d486f446f521bd90d2a0d2e034c837f80dd006ec067d2346c56b817da0bf4af46032321bd11bd4cfe8034a834b81bb606d406032187016368b770aed05fa437a237a90d2a0d2e06ed8363c0df00c06430e138480bad388a19d4867617a3019190de88dea46f5a1a541a5c069803648376c0df40d8f06bb017e99f7e8bf7065f2293d176e4fc544374fc0a7e0213c837b80f0f465b20a3a75205fa82fd2301918740a4f197f0646467521bd11bd48deb437b21a541a5c0698034c837f81b1e0d56036901bb09c384e1742fc214e81a360cfa67a802ae914760bb702a603c3d121e0cb60ce08fc94128c886e5a6317307dc50b779f0d05e463790cea437a21a544a82867602f213d400ca00c673b9110844a83040145fb22b6c0fdc0fdf07f3137f83d141001128e8cea671b219d80d0a4ef04475023ac08ec08ee04ab81d981e0c0f1703c701e501e5c079904038bd189e440c8e437a237a91bd686f6434a834b80d30069903648376c0de40d8f037c035581aec06ec2797a30689ea04f394687028ec1e1e853927a8817e1132c099a02eb136f83c0417b27a6c33a90ab4068a0bf305fa467533ce51a1c0be6051d9385d1e1e853a05db832d89d48886e1920a2fd93fd4060c4332030f8639b36fa0bf29dc844cd015600ca20780429483c3d0a744d4e0f1305fa460333c810bcc05f942ad077210caa851c679202bec58fc13c815f6187a18ce063602fd233a99e18143e02fc217e50d100c8e437a237a90d2a0d2e036e036fc1bb606d402cc830190aec4ef19bd9099604cd015680f00853a05db93bec0c8c8cea46f521bd91a5c069906c781bb00bec8d0e9c430646437a237a90d2a0d2e036e01b500b3205762742216a858dd39f9132c09970266026680ab0055a16eda1001128e8cea422302238111e0448022481d940ed2077103bd01df00efc0806020303b390a740bb726ab93a749d744ecc436d21a601bae0deb16cb85f68323217e90de88dea434a834b81a9c06c906ed81b50180c8576086502c6d0b208eda461d821ba714c17e919d48c670647237a91bd686f6469701a600d3206a506bf8363c1aec06da03760120013fe05f6476ba34389d440590461304f88437138dc1db6890f065b4e8782fd22f989d0a8c670647237a91bd69dc8469701a600c9c06510308818481afe06da076db25800b20890f076ba21b8128ccd4e980f064642fd21bd10d2a0dbf06ed937b06034fb890800894742230223c0892076503b481dc40ee8077a03be01df8100c040604a7012a80bf4ce62437521bb10d2a069906df8376c0dec4dec23538c8e82fd233a90bf28688068701a28191c86f446f5237ad0dec8695069701a600d320d4e06df8376c0d4a0d8f06ab01b680da40aba66f6030190bac4e400767212000a7404d126df138dc76dc21f80bf48590449d21271184c0906448f2149851d426e851fc33a90c8c86f4437b21a540d320dfe070381bb019f4ce2342ac1356c68fc3b39091c053a02688aba414ac3b7a9ab617e2194c0a3b26df0f0f834222a5a538521fc200433a90bf285f846870346c67d41001128e88eb023b024dc3c0415c058dc376d0de08695069b01a6a41c4100517ec856a056d02b6c0ee8078e03d883f7c1fcc05129bfd0ca6147f06ea03574d508667814e80bb205b426fb218988b5e0c5a0fd5314d0b97937ac210e064646f5afb850d300dce242f85d4857d85ac8a1f137990bc805f945cfcabb8675263c52108094742fd235680dac06dc06df8381c0b324dd405ed0d10517de8b5642f281870b4cc2e7d8b24100517ec882f42c301190124c49694c4281886550c13449b8e0b4f9afd101d46f5234b81b1e053a26dd936f81e1e854297ef090f065b0fbda3c7c14c414cc0789549d0f0f84370c93d1c1c8e0f038d136bc1e1e85389b5d0a6689c1090f065b0fbda3c3d3655125e4d5a26d32adc653147a9508008947447503c181e2e078e03ca03cb80f32080e025481e4109a24d5526bf21606558c1001128ecd596536a23a80ecc0f06078b81e380f280f2e03cc820380952079066bf9360918de0b4f4c73078566bf214566b4421b9a0a417e9212426394323218d00c6c06f446033356c31e4869505f7a34fc1af406c106df82cec09f20b5645ad230ec92c2118a0b704cdd4819a3a6d1d3c87504707838581c360e27071f03868296d29ce17b463ca0ecd2aee1e8c878095d5063602f3313a8637cd518603218d4136e42b6169e8a460bf2c83d0bf10bb77ded0c06431a8644835c8367c0de84d0709ed0b9e52750cea426d133c8429084fa02a71258067d415900a720a6f029d133cc0f4c079e479f21e881e9e4d2b07a3b34951c4e8e0f0707133dc1e8ca3ad02dccd1785b5120b110dc325007a32c6da574c2cdc9a444cf71e8d05b9268e83ce9228885b494c504da2679016d00c8cca6224a5cad885d7c55c8220c56f84f7a13e109b514a21e0c0f5f03d903db81eee4d069a150b6f22870b6a2e6105b40b98133de55dd341455d4266a679c27e83224100109b404f653f6013e11036841a020c92fdd13f68a2e44e704fa82da4abb85b5cb0084370111490a63d9e0b6929b6153409ce28c71447429a122b50de093132b3904d1623f0e2748664ce685b5821fa436c2fd91c4e8715438b2383c1c2c0e1b075d03ad94f0529d11cee8e7b470781c301c760eba075b852d821e24a7642b2130cc33a41998092a3be80ce50565998d0bf645678159019ce86744332180c82b4052d91c7698ca470781964c5141df00f7007e402da497a8200217e915ae056c077501f781fb407f002ea932b40b680bdb02fc21ba90d2a86d2174e05b4029a114cc98460bdb2628132790ac805151c7d83dfd6e420fd64637a63986752e52c1faca639431b031bc1efea1b4434a8367c0dd40aba45f7a1504178c4c7c07c7a1184988486e04370a1b891b8c8d2e034c01a641a6c0dff06fb835a80e0c0d87067d325bc68fc33a998bc07d6448d131d1196e4c724b6b8b568675331b819f48dff469701b805ab412911a340b56437121a641ad40987422e0626921e28eba475fa383c1c360e27071f98868200a129114de066602a91217862e824961c7d85e308c60082f62aa095844b54251d153c04c107c7a2d5d0a280dbf43702e52c0d2a0d2e07eb21ba81bff2bc208c20bdb16af4c0a44cd017549844051205bb814d0128ecc32443d8d130128ec89a12bd0caf938b49224375237590d2a0d2e06df837f8200a8dbe260a32fe968168bcf02b205d2e51ad303a53a4251d094a051205bb85d4d0dd4869506df837f80a684c16443dbc85a60a33045a05cdc841faccc084aed0564251ab3021297529d90ac8d02e1b7e0dfe97f507a1429d4c06831b4bfa8547c79582ee12ff10ad02244471da38fd1c1e0e1b03ac83afe55842fd9642c33ae19d48cfa45ed0b56826d051c8200212910bf4cbad456b815b00c040ee7078d81f781fbc07f10202810205562871a471b238dd1c748e0f0384838581c360e0e071d81cc00e6c0eba070f039380e2a075c1877a43c40c4c4bb1449312ee408e0845804b5212f8774a07d64298819190de886f65f70a1a540d320dbf0802a1b480dd830de02a202fbd157485ec02a63457825221170118c096a44b5819195c3cb0dc7dc3040145fb220bd115d2e1e080085fa65b422698134e04d403b401e081ebc07b807bb0aac50e348e36471ba38e91c1e0709070b0386c1c1c0e3b039801cd81d740e1e072701c540eb8040145fb2c3bd21e2062625b9811c196fa082f457b8243895480426557881831138e8518061f832d8a10c1291124c08c60463825a90f54848523bc8425915343d6a128e84a4444d0116012d484be1dd283d690a6211ca42a21490a5b1a1df01e5c497c462d4b00a5ab2189896b6cb5e062d07e08200adc850b732b1255628e3a470d81d7071f4869608028bf64675a421c287c4b2f2590219301934068103cc8303c19fc2ab1657501c691c6e8e0f070b039d80e90074c038a8422064bc86465f7121038124c06f462b622e690d2a0afa02f601b701b7e0bef42ccb0de82002251d111c088f0224011240c8c86f446f521a541a5c254146bf831b80a8a27fe08008947658123c5c100e04a61558a19190e3486f446f52383c0d2a0d2e075d037f80d3c0d7f045312c2c44065e9619d686850637015140d088500466301368417a670690bf2aee1fd4908790bf0401474da1d411c1e0e1b038d03868128c84a2448726fe83330249c09448b9a4c2c871a84a3a33a9130c055005f7a179867d4162255dc297c0ac80a6f029c83cf90f3cc82c657007a96533d2a4495008f4744e7016e48ab831c01e77051594e706f446f521a541a5c0d7a036e035fc09f4059924b0254185fb2fabc21e20b2f480d8c388673c10051c1c07480ab2082f882d04114ade41c690e388e0f0386038381d360e7b8aab43961f712333ce7b412911c4e87154707838581c760e372c89053a8b5d3ca119d70bf6422a811c116bc4aa4030621990951e19c145cba2dfc4bdc2fd9185c0616084d04014252219081c1c0e3b039201cf80e840eaf0417a25a90b340586023202f78782eaa62950084ea95070ceb42b102b1c15760a9716b6211d10d088b5e05af833383494249a506c44c409b427ec94fd1131026d04f682002407518de04da02a104aad1bd484192877040142dc4a0c82dc49bc8252211d1772e5ca619d686844657c324884249a482ee4003826881456350c16e6530c14c051743d3c1e748f47428a9159d10dd20b20a2b159a18b4497c188fa3fb90f8a85b9028a956685fb214e821e230f342502b8bd0c400c3f05cda2e18339418999fcc100509488bf664e2126c894064a35456d02b6c15bc0fd74597216e41cee8e7a4707838581c760748038a852d808e888e7422c126d04b54e52c1dde07fa07eb01ed00fc2079207f7814480b684a10250883d1d0a684a0564d221a600d2a06ae06eb837ac0e004a1744a3a33a992b4095e45ed82fbd0d10191619d48cfa64b30c1052f4e8550797104d161f1099604cd0c3e07a3c12462b7d26f162b20e77473d2e90d1c1e0e16913f0d2f06ef49a28200a129117ec8ceb420b011e008f208f6078383c780f340411025803c990a2405b905770dc851cee873c473d239ed1c1e0709070b01c301c4c0e4f074d81d481d740ec703a301c540e3837db42e322f180bd2068464e2a15940acc055e0473a24fc0f02899a032c8337814de060c64e4811a50b680c7e0a6206000349445080c7c058202770625832c98438200a12910894089603bc216e46e42903508e5040145fb21661165e857a02bc81608160c4356099004c50b990bf6460b03cd872963fda128e853424d221a541b3e06f4055d23239153c1599288f069406ed8511e4bdc10050948844a022601de10b720aee0a8fa56382d2c1591ca5c251d0a68144743140376d0ddc8dde437821a541a5c0698069b01aa40d7206cc06cf8373c0de80d6706fb01c100d5c0700034d02ae912bc959c68093ede19d7159c90593edd19d704a44675a17840bc4079603fe012c40cfc0fea42ed380682fd2261d142c891a061d066085ed89878200a38380e209fbe128e85ee92b10947467522f3d882c2a7c284414458e1c10010bf48ad6056b8b1b829a495784a3a1295e6ecf3744af52144912c48bb24a881fa41ecd22b6929c84d203d948ada4a621898bbfc11aa4a3c1170473c251d0980097e16b7494247af01f7a456c16e415dd14d69180040044a3a17e90a2448ad4322a15a815ae056c077503c781fb40fde03f88102018cc48fa05d792470924486ea46ebb242c0d2a069806a7036fc1aac05ac424e225f848f463d01fac85b91ca5a547d0ac8e3ee475ab405470721c2914de0e0f070b01f591cfe0e7e059b1242c0bf298f405e303f590b7254460dd48dd746ed21a540d300d36069f836fc1bfc0d5606d3016b116acb412024e22ae9153521b20b7048e2422088eb51c1c87084385238691c1e0709070b0386c1cee0759038c81d240ebc0750087881604175e171b42caa29be45a5232d159e0564028a014541f1e8f7f463783f59175e3722473ba39ed1c1e070c192603adc1f368ce7426d0199813d689ce0fad040142c082ebc6e44c57722b8a39dd09a00e0f18ac9225c23a410010bf489a604d3814484f5c1ae51aec8d77434a81a600d320d5a90c304a445fb2e8150af2095f0306224b8c60522659150c79a19d498f4431b3f1382891226529880ddb46ef21a540d3006a90357482d870701c54105e845508e9107d19b50a26653f05120a23c82c822a9f5a8200321bd1ab486ae46afa1a540d300d36035201aa41b1c06d80375034bc0e02093a424e321a80bf285f84b46921ec90cc0590458fa20f810b6206e080085fa44d30135408080cea45ed057c419f4890643450343851d5219490d4051290a5094744bf04628200217e915ac0ad70b1d062a652d06da46db21a600d320dd706abc84896d1485382ed21f696b22116464b0046604fb115bd2868854a2255a31d8272c2dac18b520b20de88deb437b21a540d30069906ad035580dd8482d0bf10c5a16d13d4485e3097b86ad21ab90d2a06980354834bc2b3824ea128e85e605e70b4e10bdc257a0d7206d87a85159c7a47069a5b450708515d0e178e8eb20b11b3ea9c85b450635180d3257128f40fa45cf1207d14ec077203c603d7c1f8c07e407e7103ad7fe48a5f7fd140ff170b0129119d6c43623cea2efc0bc005e1068383bdc0f2c0f6f03f701ff01ffc47a303d2a14e8128ec7d903e8a29982988148f04af26cdc8fd28b9f07f531fe80fb48a9b223b86ce90bdc45dc0c8d0927033302e690e90874943a52383c0e120e1b038d01c200e620e6f0a8d028bc7e308abf0945040044a3b170417de898602f7114e8367484f844f7abd11567084dc04eb01a601a5e206e0a3247bb03ed2249c196c040145fb2243c0b8a874543a323a3d1c1e0709070d838380e900e9b071b039ac0b988b9a425021285188e0ac6021801831148e89c6105f094742988531029a6148f04af22a6c366e47ae57a2311dc09d4453a13df040042fd2a62c09f089ef4275013a45c6a861004dd90ee86474251d0a6814c40a4782579366f175a8a4a45e7452f814d40a680a66029887a963b541c691c6c8e0f038481cc00e686dea8f0e871a471b2383c0e12073021b721cd0dbdc1281128c849104930c93d110c456f47072385d0a900e0f03860399c1ccc6dea19d6a9354250232bc0e348e3a5541a383c1c360cdf039801cd81d74075c1e432b1984a3a129119d6c6a944fb844c4872c148f04af212f88dbec753453f029fc1dcc0f1a03eaa1344838289271f8c211002f5a128a83860401425231cf9082c0478023c811e81e5e0f36040f81e290f1084d10250238d955068709072701cd020b8c622094884d12384117b48cbc472807cba3e7d0fa4092703331088012d484580242817a8526a84a055ac232bc0e348abb8455465e2392917a03ec412918e300fb60487832d88e28096a61b7238f91c1e0e16038d01c2a1f3c2fd9527486042386c1b3822c015200bd4177d4a1eac93d20fc1c82124e045802a4012100bd4ad620b100445237b2100509488bf6456d02b6c1fae87ce42dc816591cee8e7b470781c301c76071c54d70bf64675b1b89192e064c07fb21f711f4e942d42dc8a9c8092404a2438d238e91c1e0e1b071d81d708582412a68b63f2222108f97825221e980f020f4f03d101e801d9e0f47479f21e798d8c85b91ffc08eb48ab8442b04b5252d808b00471422e019190de8869505ed978687a322e7c0ccc0cb622fc11afd0bd50f860948c6b20673219c97d100ac70878a25a91d74845802448383c0e4025ee0948875943ad2383c0e120e3b0390825a908b117e6128ec6a629210c67180d04a44675a12f817b6425d8d3f114442dcc55ca1a8918f18386465322f6919788d2a0f8707bd285987bdd1a2c1fce8faf47cf2116409a2051504938f98c5f88c88217ec8ceb45cf813440a2a467b462f818c80ff287d2422c82a3c8cce0a07591025588396412918cde0f9747cfa199808b209272110025a90a9405ea0242ab588675b199c640e28b7434281a1164408cc6602945eb444301100649e845922b7a38391c1e072061c10bf64675a325c0c980c0f03ee23e9d81003f2504938f98d910416208c8204d102229192068b6464b1f910f7a828a8fc888ace3e7e1fec87c547d3a11640b720515153904748200a2fd915b40adb22f707c083d303d3c0f440ecf07a3a3cf90f3c8f3a4547918b90b7205158be1049602760a5e87a322e7c0ccc0cb620e3811640a2a28b7434287fa88c420c8e630e9f59867521a208bee943f17df05fa4675232390de88dea46f5a5e950d2a0d2e034c034380d2806dc06df8376c0de20d76036d016648c0e0c06457d8b568200217e98c008c2604dd82c790afc206e080089ee4613a2b980b12081b442b8b578244943d9dde973982fd22fd918cc0c670282a301909c315b68accbff8475b45d81faf0fdf07f33ef983ec23e7d124ef98e0ff2a4ea128e94c40a4782579366e45e062dabd758d9d217b817de8b778b830deb62dfa1a601374acce0a2a04457587040044a3a17e90ba245c105f7a17b8098009860d9d314e889d82b38427c227bd09348698020f034bc0d4c0dde599705f222daa8b782fd21bd11bd6ab67434a81a601c0e0d76068fa30e84f7d16cc675414e90e441a200d143cae087a0c8e9c7d8b2e85fb2aaa42066171b190421c690e388e3a4f2aa383c0e180e1b075d039ec0eb810f105972339d0c30614a11ee25ee17ec844502208221c475ac56f470721c210e148e1a4457815281c1e0709070b0386c1cee075603ac81d800e32074903af01d4021e210331a02a14e414de092e22a126300195e0bd619df060c8713a1c551c1e0e16074d839e96b4ce90c749c2cbe0802900f0949061a0c190401470701d20105e8926173705b922ae04511296c8e3b471f2383c1c2c0e77038503a7a2aac389d0e2a8e0f070b038381d360e7a0819986182bd01220165c8b8e42e2232bc171ed2ae09f089ef44dd0137098d42bb80b7205ea02d2a23990b2a85b0166d0bf64321095a50cb2060c55ada63010b7218f20d728d76434a81a6081fac21675181033729705650567052d909a00e3e470b01c281d3c23ad08198e52d2b0c3e5d136e09b62635040145fb220b809ac09ae04d7813601dac078403d801ee40f78041203030182089d48a5f02b2015940ac214c4228501ea52bba44e003ce214e03d64251d094889f70a4782579097c44eb03ce229bc1eb6891a22760126911ee44f204b5238ed1c1e0e57028123198191c86f454e43881a255a22bc1cb6870c0723112b04bdc44c06ab424be271512880f588a660a621137d125e44e003d4a2ddc6264c55e09b45196128e879c4aee81ea50a2a148f04af212f889aac4d2296d04a46266825a91c768e0f072b8ec1508b3122a09488ceb44af81528115e44ab472ba1cb11cb68e0f038481c300e30073603a403ae80e720e460763043c4895405694497112b012f6c4ae465782e180d088cc603488b9a8675b12360e3c17aa24541456244c33ad0ccc0a5a455f02a9c0d088caf20e3c4898675a14648910079c4aee853100f528cb60547814851cce873447352383c0e120e16075d01d680ec410f10339233180d08c3240d9b8f6a8457850184978190888f6090f065b029191cce8734470781c241d74075403ad40a0a22d2124488d6893b88bd094757a22179009d4108245f7a27bd0d2a0d7646ad01a6081fa257a0948890f22302383c1c76096a42a4014810e688709071b445f838d011144a342b184488852058af8e3b8268911550a90048413f70520a2290243c196c834e128e84a44675a32dc0ccc0cc607ada14c488708e0f071d83ae812d48684425f01a1412bc9b3a46ada1ab90a9c0d2e034c0353c0d9406c55b99071a022284a284a3a129412d641ad452f82abc0a6a05340533014c416ef10821c768e3e471fa383c1c2c0e1b03ac83a781d7e103364473d5554d504a44675b0d6d22624396220622efc0bc20ef703cb03dbc0fdc07a543e8a32d8121e04d102e2a1d1587d61d1a88148784865d04a46201212c81e5e0f3603c421e2942cc1e0687f443fd61caa1fa087f63e6a1e9e079e465b43f887df10e543d14129119d6c3e6429f029fc1dcc07a047cd2243c09a205224733a1cd11c1e07090707038d8649e251a872a07a6076781e791e7cc3b8424501001080284a443330fd180ba8858821e1a383c0eb20672467321580158e0acf0878afa202f18075e44b52926d1c2c04e60385027b9105e89b6042715778200210051c1c3a4f4417a1398109c09ee44db1577840daa72037a4100509488bf64675a19987e8c05d442c40fde91c1e0e3b073b01d201d740ec71d27a25a921e204e60553012540ce489ee43ad213640e1207340523a15240d088bdf03492d15d86c4173a2260373a09488bf64675b0dfd182c0c9703260326c1dfe0605060783e9d0fb8bf25048790a711c1e0e3b039b025a9154c049014b7435f21be23f7df7cd070c0948c36607db03e5d121e04d121b72383c0e3404a05558a1244201cc93e19d68e0e075d1081d649e31e942a486280ce0c2fd986c6860483670666852f0624021a816c4587d0b38196c2d6243e742d1a14210d44865c4343079f21f540fb80edf07cba32da10bc100509488478023c811e80f10878143c322a3c196c0522439a21c241c6c858609488ceb619710ced0a7c0a7e053f8fc7c3d04100509488bf66196a2b681dd607ce43d1232d8121e41fd43a2afb983a34fbd03ce50b9c1e9e07a6076783ce90f3c8cb605478199a191c31de0ea50734838e431d42b4019c92b141d66080284a445fb30bd085fc8e0f073381d640ce48ce642b002b3c1a4e10f15deb85e303fd4075e44b52926d1c2c062103850183109c206140523a1409091409f64276082f8252238ec1d74096a487882a980ce48eb6470b01cea1744129183a28759475b2383c1c2c0e3b075d01ce812d490f10553014542b4c2fd919d6c2d3464b8193019360eff03028303c1f4e87c55f9282a3c121e0522614e21cd11c1e0709071b428fa166b0b38196c0caf03e9423a865b076ea0e18199885800f7a43e9067047e4a428f611a8383c83f0875905678672825222fd919d6c2974318018c80c080c0e07c3afc94121e0a8f214e2383c1c76428f44b5238d91c748aa6024801c241c363453439a01d7009cc0a4743392136409c00acf04f7308fc0d7297280f950642038d03a9c0eb242595ab53f250ce090a3d1c1e0759033922b1c124f0952080284a44707038ec0e6c3c8744b522a9809200a5e56ac42408200a129117ec8ceb45df817841dee079607b781fb80ff80ffe03d2a1f450fb48f86465b02a3c121e05c543a2a1d191d1e8e0f03848386c1c1c0736074d81d681cd60a474270813800c18882f43328124813b7001e0a7c0a7e053f8fc803d04129109408946424804038a8d4100533823f2502512b56084868e0f03ac819c90ac00acf0878a5e300ebc8a5e470b0217d4e3c10051c1c3a4f442f882f8200a38381cbc082f42760a1ba119b08d544888e3e56b2b128987c2504e0ffc12910ccc092715929088012d48aa61529b089d1c1e07300517b1b2838d03a9c0eb22d581df41087d158e339e77aec4a20802bbe805530d37c19ce882f45678217d4a4c12911ef68f9745478243c840e8e0f038d0399c0a4485184399238581c7c096a51222d558252238ec0e60096a512201460092227ee0a4530e30c43ad518200a2fd915bc07ce448785c68252267047e4a41e443aca3ad91c1e0e16071d81cc00e6c0eba039d025a921e20aa60248015a514b68a8f145f04a44673219c977ae05600563843c512d4978c03af212401c2c04a0452da1cc8121e28be19d690f10c00868483392339921e2b1ae20670729472b2383c0e180759075f19bb872ba1cb11c1e070957bd04a444b3c1bd8252233ad14fe0fbe83770efa077fbedc87cd21f55196c066604938243c09a2142109410bf646073f1683a8242a11c360e1a649f14c40a8b10575125e41a505f7a17948240191a128e85fa4675217c882de8676068d834780c8c86f446f5237ad0dec8695069701a600d32069406e38376c29a406b6037201be01aec06da06e7037e80da40b76027c227bd15748a8604b7105cd0ba0417d4613018485bf4a6cc194e2dfa080284a4423c03c990f0c8791429d014558bf417e98258412757aa05d4884121a540d280d5a0367037f80c8c8dea46f5a1bd91a5c0698034c81ac41aec06d2027c305704f7c2dde0ad433a9826a33ea19d4912f434c034bc0d500d5606b701ae01aec06c8036a81b681b9c0dde037c837e809f089ef56421046c191c86f446f521bd90d2a0d2e034c835680d9c0dfe0a6901ac40da4412005f7b04d10cec05465def05fa4675233e91a360d1e055d22a1882548cd743090656a093abd5078f217520bf48c0654d9830ec09d40b1e1be185d484a3a17c809740bcf05e737d482002251d0bf48cea4308030191874108242740275809d4069503232206d1ab40d7a06ff037a91074041e069701ac482048688025d2bc3867522fbd66a425da0800c0f70bf509474acb2261959c410010bf4c0f344d30269c226227ba116cc3827f0040ed452f814e85c2c40eb7fa7401602eb40e9879fa14d1ff9501e981c48bba07b703f1c1fb60ffb801540dc453b03d7c1f760fc607e74005825222fd919d6bfd34533014c4817285e002f083dbc0fdc07fc07ff01f450fb48666049382e690e90874943a52383c0e120e1b038d01d640e9c0e6f0a8ba15a0157e0672590e229790cb4ac5608028bf643211027d105c09ae026c01ec00f7207bc0303018200f588f5b603601998124e052e439b239b91c1e0709075381d641d760c5e644704a44675b023880268a7e053f83e690faabf1843330249c0e6c8e0f038d01d642a2e856837bb0bf64675a3058192e064c034083bfc181e0fa743ee301b07e4a09270a8ba1c711c74870c070d81d540eb8b5825c2c406f2038901cc80268fce20368f4f87af901b43ce429d880da1e821f8c07a5429a3fd38252233ad80b28bba02f0017841dee0f6f07e301ff01ffc3fd3429881f690ccc092705cd21d21803e1d2617ec8ceb60232305c192e064c064d0326c0d020eff07e703fec7e4a3fd34533014c41f4e87dc4493bf2c8200a2fd9806089ae026c03b581ebe07b007b701ee47fa68a66029881eb11eb686660493814b91cdc8709038f0891149d4129119d6c00a453b029f814fe0ee607e381f947fa6853103eaa1998124e3f18439b239b91c1e0709038d01d640e10074e0a8d040cc2e3e128a0f18079518d6bfd3a00523eec1fb60fdf1fe9a14d014cc05311f7c87a29ff22b858800afb8a0ce4856014bd077203f23ff19ffc0546864829033474da3a791c1e0e16038d038f84488f21e1c34940f644b04d102228503518b6c90621f074765be80fbf5ff4074751b3e86d1434a81a600d28f51214cc053103e62fbd83ea4b8587fb48f3f429a074751b3e86d1434a81a600d28f48e7fa68534053301e981d9e079e465b3fd08a62017e57f4a17e2298805f942fc22f180bd83fa54533014c47f48079e479f23d190ccc064646f5a51e8128e86f446f5a1a540d300d5a0acb21b6812bcb1ba02c8212f81e8e8adf1fd5a1520091204d0022c02e3961e225ee0948896a5fa30ef5c7ed63174171d316662c104014252229980a62079e479f219987e5e875943ad23add1c1e07090386038381c760748074d81d181cf610331fc382e390912048a04b52e93d105e885f72bd040145fb215e40af4060c4417a2c38db9c251d129e04a87dc50e9b075d040cc882c12911cce07590339233990ac00ac705678ef5c2f180a4744b521364493684e613dd04014252212287ea48e0f03ac819c919cc8560056382b3c21e2bbd70bc603aed0ebc896a438483858092a249b439281c28105e84327e8f04014252238381c7607241d27a20bd12d48494021902a987e60132a080284a442b402b180ce4875943ad2383c0e120e0e071d81d20749e873404b521398092a04c404f72173909b2043568ef05ec516d067246732349d3814243c0940871a4a10a383c0b08074817370568112225cd8339487205be4c9060faa8f9a465b0243c0a448e67470781cd80ccc092714b707d2465b0243df894badc375412910c84066604938ac940940871a438e238e91c1e070c070d838ec0e6007361a29a1d540eb8096a427303399774a89ee462f22b1d4cd43bac1f5c87ce44938ac9549d4100509488bf6426b013601dac07b007ada1eb1196c090f05232399d0e688e0f0384838ec1c6cf5360c8c86f6434c81bb0bf941a081a0cd16e1dbea1660edd05fa4675218000c020c8f032401924192c0cf6067b83bf80f30079a07bb83f3c0fe407fe07ff817f00bfc0cee033c8f5517ba63eb545cf0faf17d7605d91e840f4e9f5d214d1f5b4fadc0bb23ea61e9d3d2702ec8f4e9f350fac114be053a1f559e8e9f333ead8819a111484ccfa381e9cbea644b58f42108d40ba678f3040044a3a25791ab486ae5e5b81a540d302b0c435481ae40d980d9f037a034bc203a04f844f7a2ae942940a8e440da28d810b4126a125e04d104a3aac4d2920896b7d0f066677af04a45927ab1751c1c870843852385d121e0e0f0384838580e180fa643ac839b81c7c075e073302a1812d490f114fd2ee941b1c8fb7434a835380d923cae527104be1f258f9347cba853402988f7547a74c93d08800e0e55428383c0e3412827a4e0f4e5e4421a601a5e3d4403fb240cd1d3c8750470b0386c1c7c0e1a112205469589c297c7a4e7a3a0948bdf007a7214d0174c07f64819a316c0c5c0e9b43a723a791d3e8750470781c241c2c070c070d81c381c4e0726072b81ce00eb207280737038f80e54075e07330386812d490f11f12214e414de0fa65e6e0fb791d6852d87c2a3e014364a1a541b3e06f4158622ae9191c901d02a083198501a1f12080284a442a602a6c153c0fb747cb21998563285140339212580ad28cb60417a25e80978054a02bd0271c213433ad469c0fb74333019c9196c0caf051781a11154e0a5b452d2125809cc09df48a021450c31424bc0948853a1eebaf76c09a2324f470721c291c1e0e16038d038f8792a896a459b81214536284a0454d8249c7dbc14c479308fb7424f2b259e55a14c47930ab2d1f6f09474252221b87ade8b9e1ec2212f8094a3db107a727a385be407f656d122e7c0d288696434a834b809a20dcf037501bd00d942ab15e4c01c691c1e0e3b04b5212147ae829d244c30bef8252214d02b38887e024c012640d28869643fb21a541a5c103346c701bd00d940e9b474f21d41191caae80707838581c360c6607dba389c1cae073803ac838f80e54075e070d029bc0ccc096a4a5b043c40ce48cb607d32ac9c147687c442a0a80d9ebd83d392b38887b043f034bd0d3006ae1eae9063829d0b7c80fec90875b452244555330e15aa30bdb17df0bc602f4240740f88854a53593d675eb5a17647a563d3a7a560f4e4f470f4a9eac4251d7ab80f4e4ace221ec10fc0d2f434c01ab812bc896b78f3092f0f4702edc210e2da203fb21344555240ce79ee3d47452f814d014cc0f4e5ea50fa69122025a9092012820bb23ca95912b24f9e9703d397a64f5021aec06da027c2f4cc4f7c7a380bb21084034a044bd0d300d76036d013e113debd3303fb2c38de52cb698200421b83d1c0bb70268aa9084978f4617a4e959c434a21a540dd45d4e7a368695034a0f22408008d5606bb024e9093884f844f7a1079432c251d0d5206ea2a433cfe1e840418d1ab4bcb7034a81aa40d7206cc06cf81bd05618893a427c22ae9203aa1ea0800912f434c034bc1aac0d76049d2127113de847c50cb09474ace221ec10fc0d2f434c01ab9e6441001173c3ccd452f87a390a720a6f029d02e981f4c8fb75e6e0f37420c68d5a46ada1ab90d2a0d2e034c01ae40d940d2f11d78636909b8206e08d4f2e21536091a11a721b250d948695069701aa40d720d9f034b02ae92b3818da451b049a9e4e8f2a4798ea1a5142d0f4e9e5c095e82350f2ad125e0ba603fb2d02c6e44372103fd2943118de3cb21e5c0418d796ea2ae12d6e90a1ab48695035c813e15a8c27be128e84a505ed8a2990a980aae1698864687a721345589c14d014cc0f4e59208fa687a7224bc5626b128448906744673a33182e00632a4ef60f4e45d301fd943ec8eb614cc0531149d8fa68252212f812d4848502502245c124e0fb7454d814c455d0909a5619069806eb975395c604018553868484a3af1f40bf0ad364376225f80d320d46677b0947426001309a07443fc20041005094885fa46752e9090c4c3c2443008323c0c900649064b03bf80f340f7707e781fc80ffc0fff02fe017f819dc07f642ea8316c0c5c1033474da1d391d3c8e9f43a8214d01c1e0709070b01c301c360726073381ce01cee0759038881ca01cdc0e3e03af039981c34096a4a5b043c4475a3ba5028c03edd785807fa526e03e990a720cb60ff5215240a4485214245020bd09c888c6024a016100a2a043642b4a15504ef416e415dc05965d46216040ac80514157929339dd203d9c1fd40eee03c883fac0fc00f6607f70e91078280fe7429a3b9a82aa015580c802d9a094885341ad5056e42b3815dd02eb053100f828515022c8e3f81f5e8a6f03330eef477ae096a424a82a9877e68e0f039801cd81d740a5b4878828bd56328a8f075b215a51c2c1cea17ec8642072b83a9c0eb23be8033922b1c2f18249b4310bba885fb233ad0c8406150657831790c420620124da39b91cde8709070d83aec0e94068445ef85ce85fb233ad0c840e3b438f238f91c7e8e0f0384838581c360ea703ac839b80e640ebf0878819c9196c06150657828bc18bc8684431082a9c52d42fd90c840568055f852d91c76871e471f2383c0e120e16075381d641cdc07320339232d80c2a0a2f062f2188452d43179185c06140a0b0a6f74c9040042fd2ee75134c09a70898814d027b4e9100bac0534773314c4758b0c5b03173b918200a145408e888e7422b02318417cd6a82b72159c0a6205774758a3b411dc301fe00ef00f26759b04a445fb233ad0b723b731dba22efc0bc40f6f03f701ff01ffc0f86430622bb808b20e9b4ac585a59dadbb2c8200a129117ec8415020b011e008f208f6079783cd80c188aee074da1d391c1e070903a281d246fb685c645e3019b817de85ec17350401425222fd9104e0414022502258112e0efa077f820780ed8860c428a83a6d1c1e0e2703930395c11cc94bd5d82a159418ee04e5465b1fea825222fd919d6853e02a001ec01f7c07e503f403df90fc4860c428a811641d368e0f072b81405140e84d90633147d8200a2fd9759a85b91d920eaed15b40adb75ff0401425222fd90882088702ca02c9c75fe3ae3426b026bc0f7207a9428a81164760a8e57439621cb91c1e0709070d838ec0e7c071403a0852d812d488e6423302cd9d79c140529328541055d83198707a323a08028bf642b702b780f80845902522e3f81f5c86661d79ad18873fc16950b4c8bc6063302fbd191c8bda037a21bd936748695034c815180da4384042a60aba8200a129117ec8ceb4417a1c210e148e1a4384838581c360749071f01d4012d4bacf432603268172e898e17370bf65827860c85fb23f5c1fec07f907b50eaed0c1890d3475b18f4484919b582dc816591cee8e7a4707838581c7607152e993a621d3e22cdc0b723ab0455f0e3f80c8c86f4434a8c185bd5ceab971fcea6a080284a445fb2c13c0c188e9b474f21d4175188e0f070b0386c0b2205780713839dc1c7c0e1a15e324118417c129117ec8ceb464b81930193607c543ee229bc68e80e2703ac845110ad019ca08028e9b474f21d411c1e0e16070d8389c1cee0e3e070d01659296c0584023a222b8417c129117ec9b3707fb01fe40c18b8fe074da1d391d3c8e9f43ec2383c0e120e160386029bc0eb20e6e071f01d781ccc096a487882a98092aac6608028bf6426b026b8135e07a95c7f014541eb68a6f1d27a383c1c4e0e571d2907a947b54116422888ac60a0336d4094904a44819a3a6d1d3c8e0f070b0389c1c7c2bc64233096a829b39579caa04a49ccb2297c0ac8056502b30158473d2886e0667814e414de05d674610bf64583816480c1886590a1d06708200217e919d4ba174300819200c920c9607d323edd11f40a86051da36391b1e8695069701a501a9c06c9035501ae80da023af19d60aba9ced853106b5415b91d0581fa81fd40eee03c883fb867f238821f5f044104438e8187408b8fe735d38fe0fb539eb475b040145fb2e3f869628fae1cd801e280fb80f5b076f816e415dc082f4707238691c1e0e1b073b81d800ea005954583818310cb2345c4ad3058102dc39109cf3a1755cef41fd81ecc3957053783ebd6b5415b90ace05311c7f4333c735a39bf4200217e9134c09a7026a82ffc0a720a6f07aba3d69150c256e46c72363d0d2a0d2e036481be80d7406d006eb027ad1574854e0b45019780bf284980a5535aa0adc85670298839b845378e3f87d74e3f8735c39af053781e281eb60edf1ccdb4b185378fb6853787da853787d582fd233a90c0206480324832581dfc079a07bb83f3c0fe407fe029c829bc1f4c8fb7526e01fe96e428aee02dc856c5115c4132080284a442fd233a970e285321caca1804191e06480324832581dfc079a07bb83f3c0fe407fe07ff81fd90baa21f61c7d8d0146e44372103fd294314ac20c660637825a9296c07c4428a893701f4c8cb605478e590105e85841caf22cb90992057918af033990eb290fd1d6d057a02450138008ac042648700505824a0161065b88b2e42bcb15e82eb39408d9b8ff69b9502e9c6e68dc661cee8e7a4707838581c76071504b5252d9899ce45d6e4285b9073ba39e91c1e0e16071d81c54296c0474445715b18200217e9722c84d204d30269c09a8076a078383d780f6207b603dc03dd8101e0bff07b32e47910dc3919437521a541a7e06c1036b036fc0b00340b1b9081ed12dc8854e05ed0422504a427ad1aec869806eb8d014681637210d9b87b49ad5056e42b3814c41c7b22e9db92412911c1c870843852383c0e120e16073b83a181c7c0e7e02caa25a915dc0bde0233016682d9432bda55ce209366e0c56719938d619d70bf64675a325c0c98339a128eb8b745e702fbd71049447462b018a01bb686ee46ef21a541a5c0698069d81aa40d6006b906cf837bc0e04387743500353c0d840dae037001af81b74070004b702a19a17439dd1cf68e0f038603ae81d6e10f10673a19d1198c603e080089474a23a18a01bb686ee46ef2377d0d2a0d2e034c01a641a7606a90358035ac0d720d8e06cf837bc0e04e282080089475c4221a541a7606a90358035ac0d720d8e06cf837bc0e0410824a23a31580c5006ee46ef2377d1a5c0698034c81a801a9e06c206cf036b80dc006be06dd01c000d8c05991a12812691236081b5c448e22d155c04ba02a30d0b5820c2ae9153461c2194c865542a30137067782aea1bb614470323210011bd6869806bb027bd31b484ea02748ad9d1376206e19d48d9f055d2347836748636288704a44675a17586fe237f3029a056e42b3837f55c130dfbd14fc0a7f077303c680f600fbe03eaa1998707623ad1c27239dd70988e0f0354a355d0e6c0695034c829691bb60d7702730511c4f7cdc844a221f8a1cee8e7b470781c300e6c0eb7052da3399122e0cb6024d223e87cd4376c288e0646437b2b4c4879c38390e108e0f038481d641cdc0ce6452da1938196c091707cd223e8150c049a4354a1aa90d2a0d2e03620363da1c4129117ec8ceb45df817800bc205e2077b81e581ede07ee03fe03ff80962067e03ed21998700ea3ad470721c211c348e0f03848386c0eb2074903a803399172e865930a32511032101fe10b7237214577039dd0e788e0f0384838ec0e8007460757016950b4898a40ba88c7a87f501f81bf7c3d780f6cdfbe1f9e07fe06752dc4d0cf20d1a033b0dd006f3205340a620544c128e95b90ace0df0c17de896f025d02f386fae86956fa304014252211e011ecc5da1bb6144703232c1210a982d316091040043548367c0de8049a43232511d0ddc8d2e06a781b80123cb2ab042d8b5b82002251d19d48d1e1bd5a1a540d520d6b035c8367c0de80aba4323225b8150c05440a23a3158093486ee5a21234b808040d4f123d040044a3a35381bb614470323237ad0dec8698034c835581aec06d204f7a2ae912dc049a442d091e8200212910bf484d204d30269c09a804d503b503c1c0f6207b807bb0203c17f60bff07ad23d992e3606660c4f88eb40a6837711a0588fdc6abcb72103aca1ed14ac20e0f05e7025a9296c073605f7a1254493685ec6d190ceb4375237591bae8dda434a834b80d300d36069f835380d8206d606df8363c0df00d5606d3024780b003746049ba66e40a3c340b11fb8d5791eae8759475b232d81c1e0e160b9c83ae80e7406844878815240ad2851403d522a7c844c251d19d4896e055d22a7c1a3c8252080085fa45d3814d86e6889a604d3818b009ecad7006bb250dc2fc4251d19d4b72a02fc217e562f88d1e025d041f5289e2aea0dd486ec434a81a641bb606f66e41062c0add325482dc324d82dc962d883e864682dc82bb808b2059848262562873bc33a9174e053602fcad0dd179e525a094885fa4675a333c6d1236d6477f01e681eee07f207ff817f80fec8fb74b8d88eb40ccc189f1a058d57947ee0759475b2383c1c2c0e3b039801cd81d74073a04b5252d821e2249b424a8da3114b685ec05ef828bd0d08854902b4a14540f88b6e105f7a2f380ff485b930c306ea437621a540d3206d6036e036fc0dec34414322a31bc2cccdb490f70daf61c7607365219040145fb292586d8884d204d7013601dac078407ada19986b5207ac4533b6809b608db010ed4daf60f62daf62e36340b1b5e014d1b4041001128e84a442fd233a919d689a6026a03c1c1eb48f66433308eb46abca3f703aca3ad91c1e0e16071d81cc00e6c0eba039d025a9296c10f1024a8926d14b68a2f5b46217b017be068443428152419f4856946ff214540d2a07a846bf01ba80a8809fb425c8bef9a50a90090a18d15e09488bf64675a325c0c980c9b077f83cd868ec1f72080284a442f88d6946b68346f1b33a11e011ec0f2f03c8a1e210f14b174065b019980b8c85c5467326ce915dc075a434281c241d2e2f5e080284a44a6206ce90d0a0bcf05f7a17b06c8e8efa07f5a1f491f6c8cb60333033990eb28eb7470781c301c1c0e3b039b039ec475a096a5a71212544936857a196e210d4417c5c6c492c340b18ba0d8f56c76866618af23ebd1dbed2ce0edc34ce1f3d04a44675a32d819cc875943ad23ad91c1e0709070b038ec1c9e0e5e039b01d201d5e0eba039a01d000e2a06845b1003ebd1dbe34b844b5215e8c15c10050948b5eb455381128112c08970226010401ddcb4b05afd2d81c6c10360e45838d4790b72c94617ec86420306219050af205b864c7051414350bf646230295c0c1889df42bc814506a3c85b902d322399185e0ac60a430bf6452f22e69188c060c44efa15e40a28351e42dc816950b4c88e642e0030bda274129147ee35e607cf28eb5ab34100509488bf64675a32d819cc875943ad2383c0e120e3b03920393c0e6c0eba039a01d440ec2096a4878812544936b5bf196e210d40c48082f43062277d0af8048a04e302e390c328a47468b82b186960850c09950ceb42f602f7c17de868445e305a290a92068c434a83198a21c100517ec89ae026c03b580f0807b903d623d6d0cccd6a62988544e47ee0cb6052d283106734100517ec8519047d02a186ae4359544d7013601dac078403dc83d6d0ccc23f719530a5a82522d59c1f5e87ea077701e441fd606661a472925847ee0bcf0a6202fbd0bd83565025222fd919cc8ce7432c82b1c159e05680878a18313194178c075da25a90e120495124da1d240c48173a19d495134375237590d2a0d2e0362037f81b1e0a2e0e488cfa85bbb54e9aaf21d651c1e0e3b039801cd812d48a2f2e5d04a445fb2339919ce86590878a183131940ebb4583825a90e120b2e424a81d240b822e6e691c868505e7856e8080284a44a6202fbd0bd8353d1a99a11e411ec0f2f03c5219986a6a2e6a08028bf6456d82b781fbe0fae433302e5d0e90b2a40e93040142522d40108940896077d020781dbea49618ba0d02c0ccc351d47078389c0eb20ce74567815a011cc85b90d9b877885fb233ad0be20730039b03ae81d8e0a2f0342243c4154e0ce7434928aad14b6875a462301c240c188e2f074b819640af2091602e322e390b920bd742dc8595825222fd9699c860407db2199869be23ad1a78a383c1c760730039b025a9145ed1c20e4c0e57073b81d6419ce8ac705678d38915dc057a03fca1394201695dd4a53144782cc216e44a221fe609488e0e438421c291c2e8e0f0384838580e1807590737038f81ccc0ce744b5228bc0ac05cba492c340b0b8d8d2d4698a8e0f03ac83399475ad2ae09488ceb471d81cc00e6c0eba04b5228bc0d08982b42ab015e82e5c23ad02cc216e5a58c199862bca3ad080d894443ec433990eb28e0f075d043c5863c2fd90cb2315e030622c1c43f28b2e470d817040e942e5e09488bf6433308f6048048e0f03ac8339919ce86590878a63280c188ebb44b522c1c0e12049503a485ce8675233e91bfc8700434a81a600d720d8e06cf837bc1a5e06c5055d25670145c33bc451da26e8653423e8150c0a3b424d2149855d4d174523c33990eb28e0f071d81cd812d48aa62e5d0401425222fd915b60ade077583c7c0f9c8fae465b0199819cc87594707838ec0e90096a424a8b9b8245082f831c980185fb218240c140efa689b04a4471d81c90099425aa09488e3b039b025a9154c297a158c291e1e5ec762686a8dd7437621a600d320d5606a3024e9096c236a13ec140a68801002306c1002103689bf042d09eb85e71a398675233e9194c054e05170a3b85d3841f58be4251d0bf2968d425c8355911b486980d450655067522f6819f48546068b22ae912ecb37f66b7040044a3a33a912de08fa04b7011f04ae00bef455d2206d1a3c1f0e067d227ad1a2c8c6e137f0780429a2bbc867522f6819f486890c8b33bd424e2556c351439dd1cf68e0f038603ae81d6ec5ba2e368eb608008947467522ab80d140cfa42f4217b86560897e19c8849a9937818b018ac0628062d01fd80eec0fbf03f483fac1ece07f403f003d980f20144746eda1bb91bbc8ddf437821a541a5c0698034c834d81a7606a1035201aa40d600d6b035c835f81b1c06cc06cf8373c0dd406f406f781c080d400d4f06b381b080d940d9e06d701b801bec0704035f036e80e0006c6034d0cee864e83d1a0c741a320b6c11b213d695970a390400429a0ce890a720a6f07cf23ebd6752326d447d02a1809348aba448d8af5c103684dc13d7091a054d812691574851a023f04c68527c1001128e8cea4b8d8ce3064dab3334ab08130812fc04c1024d22ae90b680bef4345017a1671a8a36023f0a7304f5c63605474251d094a337359bc0ce1966a6cd3a08008cea455d2cd351a3c0cfa59b40100109348976442b0206d57ae083a13d7094744b7812e8127485f2669b335159b7a17c866965a3608008cea59a982ae91a3c0cfa59b0211f011f42570040da34593e1c0c6e04df89eb849d225d917ce1d8a0dbca100118dc0636027c8229d0b3217f402011870867521518baa4251d669a84ba02da0bef855d216d19a4c251d17d45a2e0802894746752544c17de8bc604b782f3c09348cfa46530c5d00a9c091e4517021381476082f47cf2108808420cb6171d040044a3a33a964da84be0ab0887d865e6331042a602ab80aa00a9b04bf833e91f5e849a424e219986630331a0ec502fbd0bcc10be65b30c8605f50d16832701955146e0ce644f5a1d6509cc0e0f465304004200a33a91574898742a08245c0918091a040da3ebd0cc004180333020bd1a3e085f067d21514150e07c1427c83e790a2a050a065b01f212e7205522f1b040144a3a33a90bd809860260017b81574849a467d21978150e0f9e428b02419196c2ae8020c03ebd105e8666042f010c019cc85ce4c2c87598200a251d09488bf6467522fbd178c3174124b0cac1155c0550054f025fc19f484fa024d21a140d1005e6047b827fc1fce859903e0a2d5d08b205804427020bd08440b8e432c81831319421f944b5252d81c36054a0723897b867522ae9130e868a048d19ca8200212691574885602a7091e839b239b91c1e070903ac83aec88442d3d3f5c35690d2a06a106e781ba80de808da42fcac5a8322c9a711bb686ee46ef2c7990d2a0d2e034c01aa41b4e06d803750353c0d5c070002fcac9dc08008947593c21294179c096f0b46a24d90a64091e42010216c0aec163a289a251e128e8cea4a899589829d277b83f601fd120d6943f4d3909970266031580c500c5a03fb01dd81ecc079061ef3262062d0fee85b7325282c08595867321d651c1e0e0e475b04a442f882c3c172e8b9b44c705f084672d64824e25a340980257a0a2415dd62f705810577059598a6064693480401912231fa82c08b2f85fb23a6c1d7410f1190e23add0e180e7b02cc22cbd15de614617ecb23542b4089111c768e3e471fa383c1c2c0e1b03ac83a798f6cc81c21e231f418ff02fd90e34075918fd219d11c7c8e3f432d019601c2c0e1b074f29d3838524be58fa443c590dc19d12e6c891209448946424882499542cc7b05fb433ad19ce86744663019603424aaa42e363208438d238e93caa8e0f070d83ae80eb810f10673a33180cc85c0654ee10061d74875e475fa383c1c2c0e1b038d01c281c7ec7ea1c1e0e3b074d8c7a0080284a4425122519090c04842b190bf64707238691c1e0e1b03ac81d40631a19d219ce867443322a6893808401871d2386d8c7c376d1bbc8695034c01ba80d5c5d121e5e07884c6ba1c691c748e0f070d83a6d8c7cc13c3fcc1001128e85fa440b8103011d604760603224dd2e5a376e19d68568055f889110e3c8e3f43848386c0ec80ebf314d0c6e2d3505dc1d9d05dc0f0108e7423a21194118e4f0618ce06501a2d0cea433b018d82e94323a176e05da1e8d05d905d78f468675a1cd81d74137014b710e10ebd0401425221054082c0478023c811e809640966079783cd8103e05d6029a01e05630e04d1025021c691c6c8e3a470781c241c360e9b072701cd06316317f03c422fd93caa8658032d29d3882e029980f108cb6148d04d10250238d90e120734053301e21151ec56a0a60c5de08b204d157b910845b2d14c402fc2c56d5ae05cb255061e2a0b888aee1e4d074543a32383c0e120eba03ad043c419ce8674432cb15e84a3a33a909720b3f62b90cea433b2de782fca17e10bc805e50842159687078e6785fb29258c2941a202f44b6702fcc32d829142c1808c840de1ebe07b207b523db8629a944746ef21a60626e86ae292717303d4b040042fd21bd11bd68695034c01a501bb60d76036d0b68813deaf540603227581876081b42b910198f530c8e8647277f82d14511d1bb6869503751b37823308e7859b82eb861d68626062d018b018ac0628188f0134588c438ed1c7c8e3f4707838581c360759074f03afd879cc3b9877c2fd90c140f2f03f203f781feec13e6220840142522105408f00479029d0a7702504c408621a053a4dfb05fa43d9030191bb68695037281ba80ba8618e12bc868a04c30aba82fd2265c099830f7587c23d7c0f640f6e060325660a49cc38d877c17e90fd2105f4acc0c0685fb214e94f041c891c2c3a3a0a74aa420802853a10fb269096fe2b9d460308aee18198c36d1e3c07b2610f053a44590c470c190485211f054a0242b0dd82f90b5682f5097b82f91f598b97810050948b0c8420a811e008f20f2f0222814e80942871a438e2383c0e180e9b073d816e4206616622108c31219d68eba076398a68200a2fd90d280d3f06ad035bc0d8806dc06df8376c1bfc05991845a1358135c09af03dc8251d09488cea428a8134408b2044508a22c1551c4e8714438aa43791a340e0f038483858097c0556067d239780e580e3704af21518140c8501463301584191c84a2437b21240098a069907ada28680da40f56454d0aba982c053102a2c30866109044560af18173b152b3860830cea5831a19d85e88b06c05f7a1a200d140c8e46f5237ad0dec8d2e034c01a640d6c0d76036d037381bf406d2027c227bd59502aea226005fa46bb027bd13ac0c3b0274016b117b6118a19d4b06019f50aae5a630947432322f6817deb0484bd2a12e80a98b4c610dc05150268adb68675a14542288b03a4713a31dd81a42fd919d68c5f0318018c40c6406042d710947437b25e950d3206d203760c04c55d4251d0da206e906eb82ae917de84ba0bd10ceb428a845115bae8e2742f48383ce52c251d0bf48cea453b829e80f180f5f07dd0253c0cf02db90e8ea367d0da0a8fc434a834b81bb62513460f0145409a20459159501f31121e053857b92f6d17d32bee86024191a196c670609742fbe08008401437a237a91bd68695069701a600d2806c406ed837f81b1e06f106bb037381bf42da207df83d9c0f2205150268811645f882fe6426c820d81036884e04278bfa0105e890e057b810990e1c8e1e470781c241c7607142fdf0e0e4c05070a8200217e909eca7ec040da1068106e2fd557de0301909d40a2e07d7a6f7014dc0f9e4487894682fd233a919f4afcd57e403019556284ea5f9305d4466baaac519740a6e1f5f05d4464f8aac50a703e7a0e348e374707838581c760715023821170bf7c319c2d2c309e080085fa456b815b01e3c07b2029d0145409a204591558a38dd1c2c07150238211700c8c86f4434a836fc2d6410010bf4af4a0a62019190de88deb437b21a540d300699034a035680db80d76036d01b480b3204f844f7abe31132e04cc082fababc5ea8ad9e08009d1d17c38bd105d74ad9e080085fa430d030ec13ac04ea02740206d09b8083f080c8b5a01ece0faf47cf2134408b20a6e0487825190e348e36470781c241d36072c5de9040042fd221b85ecc2f4d43d90bd887b3c10010bf48f1e03c8a53105eb09082434a81a500c8c8deb434c035d80db4ba925e882e3557aa064696a38d5a837a237ad0d2a0698034a035d80db4ba56080085fa57a2a2b5815ae07e9480ca44c036d453117a0c33a90cec06785e5d04014675211a80a2a0459022002218105e8e0e470d2383c1c360e57073381d405db88676033c0bbd85e1c0c8e437a237a91bd68695069701a600d280d5a06b781b100d9c06dc06df8371c1bb606fa06ff01a940d6206b60372035d80db40dce06fd0524c09f089ef55a822ab9655417e919d48c67034481a20180c8ddb4377237790de08695069701a601a6c06b0035c8367c1b3c06ae034d013e113de949316468aba830d01919080085fa45fb21bd11bd68695034c01a501aec06da027c227bd09b20c3b04eb0206d09b8083f080c83e791fd60a8f0306231d8282c10010bf4aeb6032321bd11bd686f6434a81a600d320694036e035d80db406d202cc813e113de9d1d026c8baec5c6a8c3b04eb0206d09b8083f080c83e79121e0a8f029c032d8523c10011376081b442ba54195990cfa84cb813300ab42e9f171aababc323434b835d410010bf486f446f5a1a540d30069406ad035d80db4105f4c77227bd187609d616d190199749a1bd11bd68695034c01a501ab40d76036d0417d31dcae2913df040044a3a17e919d48c8e430803078183e04f8435ca1ae90d7886950697034d80d280d5a069b81a780d4a0d8f06db8257920be8454053d040651474057e024096528200a251d09488bf6467521778177c079507b701fb01fee0cef170c0531020d6853a04cb015680a2a04591712221b8088008860417a38390e148e1a50fb2383c1c2c0e1b038d01c981cae075903b0038f80ebc075008788b8bd0c340c07061f819c90c9c0cb603e8213945c6a89ba027c21ae91aec8d2e034c0363c1bd60a3f4647223dc18cc2d6a094105fa46032ad9c1bb68c8e434aad6685fb218313db88c76030a82a58c00c10010bf489bb06130519040dcaac51c6e8e16038a811c108b8169c0c8d04a442328155412d4854a0ad30aee170a85310835c2fd9132c0515022c811140b7211444713a1c510e2a8e0f0384838581c1c0e3b074d81cb01c6e0e7a02cc216595532862002b08b6d03064251d19d4adf545dd817780fd814c40bed2db25bdb222c10d2a40cd1d3caaa9470b038f9122433a95bb48676033c0b7705b9a8947467521a200d140c8e437b25e090d3206d203760ac5055d4265c2f04191a5b96173008422dd0828a8134408b205b908a222d3930601c521bfc2dcd56d0a8b68ba08646828b293884a3a33a914ee053c03c603d7c129e0fbf45770b6e4157486d046d3234b81a6c06e806ed017a02fcc26580a2a044502dc8b0748a2431d8185c14165b1c1084020021a505b44064646f5a1a601aec06da0c77227bd0b208b1f4217020fc40dca6d02004251d19d48cfa4acb23479467433a95b2c8695037a0b5e50d10323a1bfc09474675217e50bf0ad70067d2b5d0b45410010bf48cea456b02b5c1f740bfa058da1b610db286da434a834b80d300d5a06f38375c1bd614930647260bc2fcc17e91bcc06f4037e05e0c647426181a1c2b384a1e0cdb86752346c0c8c945819b5088608e106285a712d590a0b1033165f07c8451387c186f306388870903385b781164473429980a623e5e17ec8ceb43210325c0c980605062f0ce682a511bf8200a128908421282092212820e500e5f02780a1e8200a88b055209033474da1d411c1e0e1b038d0386891dc1a5435cc10011ab48d5b435721a541a5c069803548353c1b3c0d2f0f870206d083caf5e0bf4949719d5049c52ec05f88350a1a541b7e2d5e0800894742fd233a90de88dea46f5a1bd90d2a0d2e034c01a640d280d4e06ad035bc1af406c4036701b701b7e0ddb06ff01a940d6206b606c781b500dd006f806ab035d80db40dce06fd01bb009f089ef48358269809b204e615ea8b05059902bbc1646ab365191e0efe03cd03ddc1f9e07f203ff03ffc0bfc0cee07a72b375094a0a9e054d8261812fe156102f423e5913ae8fb742fc21269166e051404270100814de0b9e05d3024190fec8519026d019991624251d12bc9f0e04b7abd782002251d0bf48cea467d25a29179e05e404c3025fc0bf0aca8424d21078120c881b44dd14c584a3a24bc589e8b9e16418b2a91e2e0794079701e6409521bfe15b3a26dc137407854787a14e0151e090f026881454196c0a474733a1cd11c1e0709075d01ce487acb2350be4040044a3a17e919d48cfa4a6905a29179e0d0e02f301790153c0a9b026081664145c2b2a1649a2fdc13ae842e16af05fa46032a6cc18760c3a058f2b5d82002251d17de898604af27c381036841e041d09769637840082fd233a9191e06480324832581dfc079803cd03ddc1f9e07f203ff03ffc0bf805fe067707a3858d42c6c0fed08da4236220e94e641344088aac4e128e8b9f14fd0b17d094a0a9e054d826182f4a89d750a78bef8831a25ac080284a442688ac4d088008860417a38390e148e0f070b01c681c7c11bf0941040044a3a17e919d485f842fca261837fc2c2f4647819200c920c96077f01e600f340f7707e781fc80ffc0fff02fe033b820c68bce02f287a38176e04d11589a111456581fda0bf4968a447501d981e0c078e15b3a26dc184c09ba03c2a16401e1e87904547814e0176c04d153330e27438aa383c1c2c0e0e071d838dc1cf4053a2aed040044a3a17e919d48409022301d940ed2077103ba01de80ef80efb03bf02018080c094e0255033e937fc0685060323068136e06100613026e80c240ed74ee423b6d0bc80a8f04830af5c1d9c84d10487814e057d2059003bb217714ccc2fd9173c0cb60523a7fa81cce873443062383c0e120664075d01d68cddc16e4088a0946423a2785c71bc1269149c247a080089474675219e40cec068e068f01540153e054e05f7a17e157462bbc15c72bc38473a2cbd282052da0bf484fa15d983019187609d615c02bb782002251d11d60476024d078084a3a257956e0896f5097040044a3a17e917ee0c2603090275d19ae080e02170216812bc901902f2825bc093417520800894742fd224bc572a0c0644eba30980c2404060407010b820320cd756d3040044a3a17e917ee0c3b04eb0ae25111e04494a8304a248f081248417c251d09f42b8015b82129856b88b3705a78adc85ab41001128e8b9f02e902c79194c083f040da15d911d608ee059f0448c147626fe16769fae088a1e4208008947440da257909b805e5032b2b5d84af217942ea410010bf486f446f5a1a540d300ddb06bb03019134c13e219ae175216ee17a20e4c0e57027285058252212810e348e36470781c241c76072128c1040042fd233a9180c8c6704dd830981374061206472206d0dec84e9021701a64203206d2055d21a280a8c1741447f878402f36175219d486d106f582ae90d12323a1aec13e20d2a37fa0c6c05e60647277f8ea4c249d592c1641107e15da080086a506c7a9cb826d0150851d415a0157e2244471da1c791c7c8e0f0384838580eb20e6e03990199814b68672465b0a2f8310860c84c305f89530886950c4c2aa9081981fd916eeac120d720d9f06f301bd009f08aba4647227e831c4aac50e348e36470781c241c1c0710071d81c900e600eba039a0aafd0d2a069406a7035680d92abb615343e5a19d6aa53549aa2a9cc07c251d55ce84a505eda8b782a92a53854d852982002129120c6896b04b521244552c2a5307dbaa4e115340f965567014a913de848e435d21af10804057e0697034d80da80db702bb101982002100519d684e602748206d0830082f446781329086c8bdf02e501a11195e67060d720d8e06f301bd009f08c8e426c818e109b409fa07d32a7e852740cb621cf04014252225190944890e024281244124c403e080284a4474da3a790ea08e0f070b0386c0e340e3e070d025190944849104930a9cc4b542bb8abb4247c08d0132a0a980554055303e591f6e89ce0a510401425222fd943ec29dc04a321289121c04850417a247d4f5410052502129217ec871a471d2383c1c360e9b075d01d7021e20ce749ba8199430642519094489261533a241c417c12911c4e87154707838581c760e370a9d096a849381998993c196830641005094884910493025a9544a20be166e0b4f13f5a31bc0f88aa4a45e7086950c4c29b142a60a3f515360fb7449381998527404a2438d2383c0e60073605178a5b84a3aa8a5094a0bdb0fac82fbd0dd48dd646eba1a541a5c0698034a035bc0d6c0d8f06bb0a8540800aa2b14d8a2ab8153c0a9b07dba27bd13ae840214a0228ed11ee76fa18b426fa0fed2a271369a9b182a602ab950fc38ed1c7e98ca47078386c15ec787654288dd64376234b80d320d8f037b0a7e8128ca9dc4313064685f7a17b0434a8626028a842101ab4106344b5842fd1a5c0d8f14fd025190e348e374707838581d360eba039d040cc21e2056954fb82a59000423dc121e0a3b1f4d04a44321017c40e348e374707838581c76071503a2025a90b74046511cf096a471da38f91c7e8e0f070b0386c0eb20e9e075f843c40ce886590657a9d385fb21c691c749e5547078386c0cb20caf074d887e43064251d17de84c0029483edd5274a71a10ae206e14748a3b420f0480834a86948385082f84a3a33ad0980052907dba249c0ccc04a2438d267051c1e0caf039801cd81d740684451782a9c52dc10e8c7541001107e26fe169e27eb463781f110bb2a68a09488946438d238d91c1e0709071d81c8412d488af12f7108704a3aa529094a0bdb02688a6150a32a63e09b2090f065b0291d1cce8734470781c241c1c0e360a8d0946887c02ae9151c90c01b3506ba46bb234b80d300d9a0368a0ad87d32a6050a82113152e90aba4368236991a5c0d3603528363c1bb40a3a451da2fbd09b80bc70901040054ac81fd952d4081b426e013e10834051e48600d8f8427022fc0800840154a9827bd10dc042804c3a1454215006b4481981a602e360d960f1d082f8200263b909b8081b421d027bd09cc09cf027483e591f6e8a270493819980aa4a526528ea3f614bc978b455710f9426882a181f4c908406a701b2549ec1001103689bf4fd905d9149c03edd121e0cb6526b05284294a13a42474249c0ccc834e516a07fa545e8a334521607f6548f0418d1ab486ae434a81a600d720d9f06f301bd01a5e0aba4647218e113f4636a0baa28cf03e22a3f015748541054303e99196c28f54819a3a6d3fd48e0f02f48349c18ee07600d19249b12d5040044a3a2e980bf2a8fd425d02ae91b3e86d1434a81a600d280d56087f968d8a479063836821b491a5c069906f381bd80c70323a175e171b084121a540d280d4e06ad0418d519e09474ace019191bd48deb437b234b80d30069906f3835581aec06d2031c0636913de8aba426c813980a82096e05430126950920fa6448f232d8491623ad5095054421f304ba21f306ea46eb21bb11bb48695069701a641a6c0d5a06f381bd81b4c1063464722ae90a8818e2128e84a505ed850f80bf085d10bd286468a1f05f8859b89fad18cc0c6f03e22a2b5174c24ca0c8d07f654160251d50f284a505ed8a16821f2840054420a2590d7286ba46bb21a541a5c0698034a0363c1b3406d1040da8528c804100113de84f8484121a540d280d6606b781b581b7e081b420f085291b348d2e0355012691234a03a091808bf04c3a35990d2a06a9035c81b30093484f8451b0a8e8200243e50a8228640831a35690d5c8695034c01aa40d7206cc069782a392b3809ef427c228d84294049a442d081b84a3a25b8150c0fa642ed087d8196c23ad142d044c542cc421cace427bd09f084e6026c842090d2a0d4e14248a129139c064646f5a1a601aac091e093528421f2d0400420102168137e849a435b234b8355410010802869406b781b24103689d7420c014900a52882f448b8231c0b080436438821c451c1e0709073381cc40a30148609488c5b0819a3a6d0e9c8e9e474fa1d411c1e0709070b01c301c360e27072b8399c0e7007110394038f80e54075e07330386821e210f942a08a019097c280d12d5226813af051511d686215115e05694503a285c4fb410050948851511d6815a5291e106344b582a1812d48fa64553013180aa8098f065b0146013bc09f60473a148929380b26021b082f839a25588250450d8200498e5132c09970266026681336055802ad02adc4f940c8e437a21a541ab427db477d9d87820029f590814081603be27b193e921e080f5c0f6b2927040053e623c6c1f7404050204100593da21f913d8c9f190f5c0fba03f325d693e0a1da00f040f6b11bb1493820029ee91dce0f1b020281020243640164f6e877c077da7b193da21e6046ec418e4f628f2e07fba37893d621df80f320fce07fda37893bc229d80ee00772078b01e301ebe0fbb07e303cfd4bac0c8e484381bd11bd48deb434a834b80d300ddb06df035d80db4053a13c6a1620088a05d813c72316ca06c9be81f7e840042fd263b94f02081b421d015f813de901944eb015c46034100110f40572041d0164117d62d1e080288860220171c84a3a33a94df28b9e05f5817d04eac8bbe03bc83c9c0c8a85fa437a237a90d2a0d2e06bd036fc1bb6069e06bf836f839be0b4642d02401508a4a757027d013f9184c0c06457fa24682300b5a82002251d4bac0c8e48d184248226206f446f5237ad0d2a0d2e034c034fc1af40dbf06ff0381c0d3c0d8f06df01be01c0c0d3a0e4288de111d408eb023b023b80ecc0f06078b81e380f280807040701e010a740cea5390033e91a3ea7285393a21b9049c21fc0bf484f844f7a30e8180c89b70613254d8675219d80d0a0d16432702fd9199e26fd538101e41173e1fea1386230680ca21ec8430623c3d3fb20c3f414705fa46032195515f61bdc426d0825816b684f9084b04628ff5103384a321289090c0926105f040150fb09a410d2c11150d2c9bc84de8237843b881de9376c3c5c0f289bb6128e8cea45dd817783b8017da0800894752a188de10f00853a02002251d11d408eb023b023b811de0766078301e38100e080e03c02333c4d6207904222817704d9026d2431321a58647250f80bec8bda0c79277210d0a064e0ff5040ccffb433ad0bcc0be610d2a189820668c8e4c7923a6d1d3c86f4468d0383c1c2c069503ac81d781c0e10f103422347d195e0cb70ce50588134709a6d2888269c06472468c0de88dea46f5a1a541a5c0698069f836fc0df40e0706c781bc40df006da4ca318320bf50c5a0200a3239287c05f645ed077210c9c05d90b8d87fd9110c0440105f062606472468c2124143e037a237a91bd68695069701a601a7e0dbf037901be81bfc0e07034f0363c1b7c06e4037881be00db40bb71328817d90bd80bda1101a77210d0a064e1335a15c02df4996d11341fd90ffa22b3c157c051410002383c0e3407590251219c9124e0cb70294878982fd27b20168c8c06432aa16a037b88b1f42790293cf55417e90bcc0be605e3863c91a3ea647430e0990d4c8a118a448c859c1637066044e720c382fd295052e68059c06032830d0b2084f20613a147032a41001128ea2915286095d9102e040c0475023ac08ec08ee04ab812b012b40766078303c5c0f1c0794079701e64100e080e0253012a44afe25ff12ee21898191c943e06f5a8dd40d3005d606ab014d019d6893745d3088154b46903342f303a6d1d3c98f252fa8383c1c2c0d1a03c4a1d640ebc0666087881a11195e19ca14be0a6f03c4a97d50bcc25da45cf01744174c25d70f211dc00a220511c191c91a30c7921bd11bd68bda02a701a540d3005f84294a293d1a7e06d606df83558174c0cbb04e7012690b00087b4129053412eb25d5849ba17e5286e355a3b80968e2888511e191c90920a1f044c40de88dea46f5a1bd946ea0695069701a600d3205d6069f835e80dac0dbf037d0381c0d6c0d7f06c781be01aac06d2024d224dd174c220552d1a17980be418f242fd221ec4b4004fa023105a8016b6858045fb85cd118760ca60557013d9147609ff137f0bef42f602f68e40c17e919d6864205e3017980be418f2468d02a7c1574a07d068fa1504196e20814673227dc0eb2875a470781c241d740eae03b0843c40d08868c463da3068180c84e8084b213f027b42e9c0a6c09374354a35590d2a069806ed837ad2a3c251d4ab2894e04a7812a0179c95aa11f608fa0cab0a5f029c83d5d11f414723c547a7219d68e0e43852383c1c2c075903af06280338438ed31948e0f02bc839dc0e8a0e9603ac98bb8200217e94aa48ad702b6018081dce94924aa09dc020d7254c43b421438299253882290b4792a321dc00a68251348612510883e8c8e8f4e21001128e888f0224a53c8675236fc1bfc0cfa45ed0b5a929d2179903045110288e87ea0800894742fd2269c09aa07ae07b5825791536091a149f04005294a20680f5c0f6b3d3925174200217e915ae056c07dd01fb0080a04080ee0063d14a3885f2448d1d4945f7a1b7917b60695200b2510434a8376c4a229d1d4a2391198a62250d86cf81ba83a3a106b366f040044a3a17e919d4860003008323c0c900649064b033d819ee0efb077f01e600f340f7707e781fc80ffc0fff02fe017f819dc06791266a297c0a720a6f07d323edd491624dc11d6025791ab48d5b435721a541a5c069806c701b281a5e23af040da11f809b8147a08008bce0543023e814768d8e436421a540d300694036481ac8475e09764228081b9260a2e980c8a86f4437b25d050d2a069905e7035680dd8175320c7040044a3a12910feca3b84252825ac179c05da124c2189820668c8e43a723a790de88dea46f5a14d00e120e16034a834b80d300e6e071f01a501b7c0d7604b52567009f089ef42730926c1f6ea46b42281e2f833302a98092a297a43ec053449250e9b4c10a383c1a4e628e475a0b7710fb090601f6ea48b12438f9684e702a680c8a9e120a510401425222fd9489486641232a383c0e240e27073b8912417de85ec1235a1060105e8584059721450118e05790c650183112d494b602aa011c1316622de08009443434a81a500d9223af10370401425222fd91c760e9b075d025a90c1890f1032c815e40ce8875a475ba1c240e180746073d82cb90b0805ca02e4020bd0b8c8514023282118b7e490e0322c1001080286ea46eb21a541a5c06940364836f8475e081b420c01140105e8b4742c202b7c59741001080286f446f5237ad0dec8695069701a600d3206940364836f81aac06ec0ace08ebc17de881b42f60106008a0047c0417a2d1d09348584056f8245c165c85ce4c2c8e778292019983b800bef42f608fdc481ca3f24ace2486c34a419151bd48d2e06c7890091c1e07590673232d81f4c8a86047d0a3b8252238ec1c9e073603a4025a9092a0a5e42e722c1c0b08277e09488560055382a98311e25aa080089474283019150de88dea46f5a1bd90d2a0d2e034c01a641a9c06ce036a036f81aac06d202a882ae90970096e05a3a126915d68402123d0401425222fd919d6a2ee43aca1d691c1e0709071d81cc00e6c0e9b075d03b1c0e68096a487881a48092a0684452f2296d195e09da0276028bd0c18882f42a4827180914291e3b800baf115403e590a68237511c883edd4742191609d2091b0a55237a08030bdb054d824680a5286c9434a81aa41afc0d8e03660367d1b741bd11bd48deb437b21a541a5c0698034c835681afe0d8f06cd035580da4106345eda36e8292019980aa4237e4313032390de89f59434a81a501ab40d6606b7835e81b7e159c0831a13e817b68b860802971b11bc28dd1110e0441105f094744af2486c6ad42f1ca5f412f817b60bef45e302f1c24368d6608008a9b048d02ae90a5286ca46cb234b80d30069606bd81ad02b3804fa04c3a1269117e081b50a50107013fc64020d280d6606b7835e80d920dbf0ace013e8469a0fb7454d82468294c2fd90a48066602a908b850c4c171b1183a19151bd48deb469701a600d4a0d7f06ab035d8463e23294707839dc0eb20ce64673a32bc0cb210f14693060840c188ebb431101c24165e8749074d17248200a1cd845568a5e428c8245c092c049a4417a106048341001080284e60276027ad105e84d9020c015e8103688bf0246063dd16b696a0024d22ab815f408f704ff82cb90f88873c422b106d8200a129117eca2ee43aca1d691c1e0709071d83a6c0e8c096a5179a276809d8060c4417a19640af20488171d22ab4e3aa1224196c0579171d0bf646732339d195e06590878a60841d76860c438482c1c13b40ea60c4b04004647237a91bd68d2e034c01a941afe0d5606bb013e113de84d902730275d109c04020217022fc10b40b5744c3a12690b3c0aae04832145013fe051903e228aad1c1e0e5703ab01d64456c903343a723a7d0e12070c073703999154c10050c84171b06732339d105e8caf032c82b1c08ac063c0a0b0730039b028bc52d419150de8869506ad035980dac0dbf0831a2f6d1344251d174e0536033621bf11bf48695034c035681bae05f842fca2f6c179c257a128e8cea503b22eec0bcc0bc705e7089e445088c8f07a727a38438a89d244fa2280429d0871512941e001d9c0f3f40c5077e03cc83f380fe27a720ef80f2e03f203f781ffe7a7244a48efb077f01e600f340f7707e781fc80ffc07f645db088b113242a7808c218f702c00b5b8252286950c4c1033464723a6d1d3c86f44707838580d2a071a071f035684488106344a3212f8833c88d04486a24e45db0fbf8ee002ed80eec07e903c81b3783bd01e501fb46cde0c8a969b16ad157209490ccf111ea29d81f760fc611180fbf90e5888dc4438877a03ca03f68f4e41dc41e2e07de3d390769078303d7c0f647a724438877203c6088a52a348e1a4a07a1f690d2a189820668c8e474da3a790dec8e0f070b01a640eb2075e03691fb590fa888084424221643b303ba8f4e47700434a88ea078f1b378313032390de88deb437b21a540d30069906ff037380dd8220302ea05f883f481e40d17c5d5067541001128e84460447811240eca21a54313084e8647433ad0eb80ebf307321d517ed21f210f1211143bb42fd911d4076603c8254691c1c870a470d2383c1c2c0e1b03ac81d780ea010f10819a10a8200217e917ec9dc00d9ba2b5c0ad80eea078f01fa54376951a4313038391c349a5648872383c1c360d26033101d640ea060360ad4077403c71e9c8a8d23869281e5c6e080085fa5039286cd15ae056c077383c6c1f740c5a04a3a3239291e06f444af21a5417b60dbf16ad05fa4675285190c020c8f067b83bec0f300fcf03ff03ffc0bfc0bb7062d218485fb28655099c04910ffb212890cb20caf038d238e930420e0f070d818311d74075c310504a445fb286210cb20caf0c650608412d4860c44cf812140cc81326128d04a44ffb215a0133e795e128e8c8e437a237a91bd686f6434a834b80d300699034a035681ade0dbf06cd035d80db406d204af22f6c42c0886e02002853c1036a1554298829981f6e8fa6449381998121e0cb60ce08134425041001429e081b443d085550a620a6607dba3e99124e0666338918ee44f7a852815748a9b054f09d782bf010e8117e101942ce0b5784db01370547414c00a842aea4284876803c101eb8f4e41001128ea13544478112412b61fa54b6781bd131e4869505ed036fc5ad48490424c212f453b03f18199e848a3d3896cf078b81e50287c18f245ed017e10ba4848a0f320fce3d390f2e03f21e9c8252284190ee4078c05db87ead0dec869903690747514cc053103e621f51196c090f03330249c338204a042b401338133e1e560ce50ce74d2b219d10cc4603208008947467527e950de88dea46f5a1bd91bdc8695069701a600d320d36069f835bc0d920dbf06ed81be81bfc0e0706c7836681aec06da036901bb01a8e20d2443707a7119f496cf0407012a417b40bb7105e08285155e0a660298813441a3e8f0f43c4a32dc196c090f04938670425041001128e8cea4f4e233e92d9e08eb023b023b8101c04a905ed02edc418417e22efc1d663464347e412620bc1050a82a914cc0cb61e1f05fa446d2227c08d888be059f02c7915f60c065056027bd09f089d744dd01538151c2aea155e053133a104d11050a2abc14cc0d1f4787a32dc121e19c1128d05fa44f7a13e1412c0c0644db826e8151c0aba42a702a7c4ebc2bec09d0046216b7043e058b02d6d09a20462454f8347d196e207d0ce0825190944890f049383c3d0f128a6604e70a4f827c85c9d27a404e80cc1064e065b03c3d14cc051e426d013c8b93c7a910b10205f1038a06f87a720668f47014e9033417e940d28600030083bec40b63d3a40cc9e2a0f50a06183c003b381e7e07a403d09e9c902da76fce42c174818ae05f94a1c8c8e8fa9222683f441fdc101ba29d80ee40f1603c603eec1f8c0645437b21a640dd805f945cf07f203f5686f6434c81b483a3a8a66029881f310fa8890f0493812850e348e3a47078386c1d74075c3f6b040044a3a33a90c8405f10fd2a1bd11bd486f6434a834b80d3206c106ff01a780dd8106b05f7a17e50bd80bda05cf07ea911d40766078b81e380f280f2e03cc8201c094c0cfa434287fb809a21fd90ffa22b3c157c0514078727fd940008e0f071381c681d0e04a242dd0249c08e28789422e02738c52c2fd919d68642075783ae81d8e0684466301a49187c19063caa109b3d530ceb4321017c42ff28e0f075d1fe18327032d83b908a871e1f0ceb474da3a791c1e0e1603ac81d7821e21eca0d0910f10342233180ce49f5d1d6d0f0607af83db8f4e4100508d40440044307b7108a4882f4332015141c1c870a4ee42383c1c2c064e03ac81d78cddc1005088008860417a38390e148e0f070b01d640ebc1fab437b21a640da406ec0835817e5173c1e9c43f203f383a3a90f10533014c40f9887d4465b019983394316864747e950dec86990376041acf4e432393b80106b2d9f0cea467b033dc1dfc079803cd03ddc0fe41f77443703168080084014321017c4191c86f446f5a7d650d2a06980228011440d280dbf036d01f1110368515026881100110c057e0417a2c791c1c8b3a07078389c1d0e05ba0473211702d6410010802864202f883168191c86f44ba0a7d650d2a0b9e0228011440d2807c4440da145409a217f944270383c1c1c082f4487025191c6e8e16038a81d10bfac3838417c251d0de886f6434a81a641ab406ec289d0cea4f6407c2119ec0cf703cc019e43e181f2f42ac819150de88dea46f5a1bd92e828695069701a600d320d5a035b036f81aec06ec05a3a2fbd0ae40b1702c602f6c20c685440543026fc27c4770017de8bdb0f94a15c83b7e2d1e08008947462d032390de88dea46f5a1bd90d2a0d2e034c01a640d280d5a036701a940d620d7603690206d12bc8976421d0120914cc0aba44f7a13a4139e1546173e057002fca5c745a3c251d0bf48cea4ee0076fc20d60bef42fca2d1d17b40bdb05cf8510d162e058c02b901a540c8a86ce06ed837f81bd48deb437b230191a5c0698034c81ad80df00d76036907b2509580cfa4f6f813e113de9c9c4dff02a1c55d4156414cc06553b9104014675a1908088008860417a38390e14971b4707838581d4e075903af0317921e20684432c8331833947b10d9bc5d0d0ae20dea4a210b478200217e93b801dbf05f7a17e5168c8b474a21a16a0162e0572034a81915210e0ddb037901be80dec881b460321a640da41d1d429882758197e187a0802971b0f2a923b8eff0b468a1f1b37820027a6d1034076803c101eb81ed607ba0ee01b378edea18983c1e1e8d4f4aa14e83d0c7a383b80106b029d01e001d9c0f3f31b3053a1e9d05fa4675278b90c000c8f0324032581df60efe03cc01e681eee0fcf03f901ff81ffe05fc03fb23d390c5805dc0f3b25c6ca8d42ddc3c788d2e034b0356c1b1e06d406df0799c20c68bdb0ee00bef865b0243c3caa251a080084a444b58793d08a00b47441f820f80a3c0fa6465b0243c3caa094642b4013380ce8973612d5071a471d2383c1c360eba03ae1105820021005128e881b457582138168e8451025b012e00f888a3b07d321344151e0cb60487878883c22251a0dcc0dd6289904a4425f013443c620fb74edf245f9120e12710e3504e9054d8528841f8b478f14a31380c521b794edf9d498ee0017e53c2c9d4946df234b80dcc73da090c04e00523a25192ac41cd21cee0759075f82cb921e20b9619cf0e160e2b144746eda1a540dca73da21341bd22b761c6a16ec2dfa08008a5f0efc22018100e04050efe878190c5277e60bf49dc002fca510d0d2a0ddb060322ddce32451086f5433a919ec0cf70ef002ddceee4100116ee1dd6469701a581b7c06ee0e42875243bbc8c8f077f01e600f340f7707e781fc80ffc0fff03fb23d3910368bb604271dd2866b05d04322c77690c521dc00e3185f982fd230193b801c640bf306e606eb017e519ac17522e360a660298854681f4c8fb74200a5c6c3b7c8486105f0cea437a237a90d2a0d2e06ff038181a2c33ea34621bb234de36fa124e68da191c86f446f5237ad0dec8dee434a834b80d300699069b01a501ab40d7a0367036fc1b8e0ddb037901be81bfc069e035881ad81afe0d8f036a036f80dc806f1037c038181a740d7606e7037e80da406ec06a3841ac17de85f942f602f6817b60b9e0e42873d43a361d490ec49d868ac8846c85bb814d42ea41e60831c74743a86889a02002251d0bf48cea4ea7a75d819f49b374603223ac11de0ae703280b7e820021005128e85fa46752323c0c90064a064b03bf80f30079a07bb83f3c0fe407fe07ff81fd91e9c9063440da12e008a204b6029d02138147607c445bf23e99088a04d1028a842a015be10330b8d820bd09c044820bf48cea42ea275150c90064919af040042fd22b580ad8168208009d39128f040044a3a17e9168c8b4742b6074a90ba00aeb42fe068bd11d408eb023b023b80ecc0f06078b81e380f280f2e03cc82038094c1c810f21040042fd2175115ce0b7a060321e6020c6881b44bb22a180a8809bf286d09474e8a0cea82002251d19d4880702028741c3a248a77029e0aba84a3a17e919d49a2f44af219200c920450066b82d1d0ae817520800894742ac873fc12bc845004bb220f85a3c10010bf487e6060322ba8168e883a0613a19a816ee17520800894742fd233a90bfc0bfe05fb87371100e1a2f45bb029dc0a780678055d214d414cc05d442ba0329c168e841c16fd040042d0220ec5a341001128e8cea4e67063c914ee053c078b02ae910368aff04eb018790cd2721a0800894742fd233a90cf01a2f4475023ac08ec08ee047781d981e0c0f1703c701e501e5c07990407012980f209c99461d872a10ab20d164335017510b780b4742d0216a409e204e804f3813e808d804fe08a51c814e4887270e5243ae8342433a937fc04f8455d221fd1a1e1c704e378b7e84dfa6ff80a8a2aea391e9c8e0e40a7244137e89ef443fa227ce3841948150e28ee09ec8559068b219a80ba885bc02d0216a00c3c8531197f040044a3a223808922d1a37f81c5d0e2fa18d838da11310647237ad0d300d3a027c211a843fc2fd91d360752030622c1c312c66e846bc2ce811ac16b238c81b794314817510dca8dce434a81a601bfc698e189c064542ea237ad0d30373a19d498d231e50cea4e2d218d8d9cc33a9384c1c55067d2486c6ff417e938768bf70a21a19150d2a0dea46f5a1bc81a5c0698035b01b501b7c0e0606e702bac0b4085d442d4031380c3c8668068b22a1c0a8a26fe0bf49b79430701848191c91a3037a237a91bd68695069701a600df40e0606e7037e81a2c85d445570335d149e19860bf49bdb4e0886de50c1c06120613032392a2c0dea469701a781b7c0e0605a3a16811a2c85a902a28114909e411b20bf48cea461b830e828868645434a837ad0dec86ce034c01a641b9c0dfa03690175119ae8d0f055d213a809d01546174e1b784deda1a140c6c1bf14322a37ad0d300d560279049a8675a6f390c4c1033464723a6d1d3c8dea4707838581a5c075903af0363c21e20684466306f701e1e8539065b06728543851c82fd233a931e48cfa461b837f90e008695034c01bd01bbc0c06460d86458342818d8377e8a6f029c81e251e1e8a8702750147136f28d8f462b034b81bd4323a0bf4971b0c1086e9517ee0c370a21a19150d2a0dea46f5a35e81a5c0698034f01b501b7c0d56057581269168e84e8043d813e808a48545215b0401425222fd936f28c1a062b063283086060c464722c1c0cc80dea46f5a34b80d3006f106ab0126910dc0b2e456f815e8184e882f43270194419cc8f0f43aca1d691c1e0709039801d203056073402e722e5d12d4849602e1015200a30148a288a17ea367486360db0a6dc818ac44ca092c173a0bf4860e030903098191c8dea46f5a34b80d30069e06df038181aac0b47468b212690a8a6d020bf49443434a81b241bb606f2037d03019367e864546f5237ad1a5c0698034f01b501b7c06f807030355815d6049a45a3a16810b500628030f232fd149e8aae068b2195509b4087b08a5064546f5a1a601aec062809ed0cea4c7925bfc67d410010bf498f445cf068bd0c4c18d9426902698134e04d503b503c1c1ebc07b603dc03dd80808080f05fd82ffc34c495f105d382e981ecc85340d7a229bc0a720f5a47aba6c2017de8bda05ed869e10d2a06b906c701bd01bde09eb4322a12640c6c0ca60a3d0cea42f302f380be41afc0b6ea33e91536091a06ffa293d1a5c1b2a128e854e0d3086b8912bc8695048d01b24527c251d35528bc602f302f380be41ad64d30825790aa01ae2434a835980d9206d606df81be81c0e68d60d720d8e03660367c0de80def055d21915194c09eb463781264c80c129119d496dd467d212f81bfc8dff434a834b80d720d8e06f781b281bec0ca6032f027ad09320498028f014a81eae8f5a465b0199819cc973903aca1d691c1e0709071d81c841c9c073403a3025a90a9004890a1ea1154148e8b8e4457815e42724251d09488bef45ed02f6c34f08695035c836380de80def0d1ca27ad1bfe8701424c812601a5c0d360365037d81abe065e04af214a812d60f5a43330191518de063603d4266e40a2a051e07aba32d8151e0ce64b9c81d651d6c8e0f070b038ec1d74073a04b5243c4b324251d19d48d5a06ff0257919f4863602a3069b51a5c0dea0c8b094746c781b501b7c06f8070302bac1a2c8b474a43065586f59a3983161a4b86ad2356d0d2a0d2e037a036b80dc0064542c002cec5ab421fc4f5c33ad1c1c870a4707838580eb2075e0342243c4c50c43c530661c6a18b40b7702ea21b951b9c8695034c035681acc06d606df837f81bd605800d1ca17c8300c96d40c8b0cea45f7a2f68b51447a4250c5ad51a3e897e05278660834c81bd8322c10010bf4909208988523c344c19b544d30269c27b41001128e85fa46752297c155e05590cec8421c0c8c85350298814d014cc06f446f5237ad0d2a0d2e034c035981b7e06f2037d037f81c0e06b1036a036f80df00e06036d0373833d00cfa431b0179817de8d1645ed832fc12bc9908040da67c913ce09d60217030190ca00611080c85d482fd267b50ca00c06457f861e82fd219550ba88612021d09ee82002251d17b40d1f45f7a2f1c179c095e4c7b8206d0ba88660443d015c815f64066080085fa44d30269c1ebc07b603dc03dd80a68673e0cc0347e1e6e853107ad2249c0ccc67220cc00d1f19f509ee4533021b81eae890f065b012850e348e3a47078386c1d74075c0878867282d48b4686532329d16f60a860a39040044a3a17e9210e0646437a237a91bd686f6434a834b80d30069906ad035981b7e0e07035881ad81b3406d406df01bc41c0c0d7606e701b4832c0197a06032660c12bc8bce05f7a2f6831e4863602a3034593210081b44eb027bd09ec959c021d017512ffe8652022889bf82fd22f6c17de85e60c792154031ee0d1f461d113382002251d0c68196904af22f6c17de85e605e3863c90aa00aba4c7b863a4103689bb0c7705d482fd22f3817de8bda0c79263950a8c18ee43090d1682e901740329686340cab22f3817de8bda0c7923278c0141001128e895e45ed82fbd0bcc18f242a8063dc1a3e9905103705fa46032251d0bf48646437a237a91bd686f6434a834b80d30069906ad01b381b7e06f2070381b501b7c0e0606bb037e80da4191b0899a13a818740c3b02740335d3248095e45ed82fbd16b685e602608347cc794251d19d484a505e702fbd17b418f242a88343c55d41001128e840204eb02bfc15d6061e44f7a19a00cb8084f0c7922d6d0c6c05e605ed82d1d1a2c84b812bd045005a3a15c8bffc17e90cb80c06457518fd828f0a8e855d22a3908fc147a0cd20668055d2309d137c04de151d0400445f85e4c5adc17e117b45cb219d48cfa4323246906ff4100109f084f64214821e840dc567009f095dd04dd0a8e84a3a17e90bcc0bef45ed825790a8c0d164328018480ba8959c09f116cf30fd0c6f0c8b04014252211e008f204a10f030cfa46ff21c010d2a069803728377820fa175217ec8e3b471f238fd1c1e0e16070d81d641d3c0ebf31070b07033201655173685c10ce10b2e42f8819640ce88ce646938172017ae629209488e9b43a723a791c1e0709070b0389c0e4a0e3e0c42825a90928132a0d241a121534285a0cb22e1e195e07590ce90caf0ce90cc60d090e9b4c10a383c1a4e075919cf04a44675a623c12d498854713a1c551c1e0e16075d03ad8c44433ad1c768e3f47078386c0eb20ebf0c078670824904a284b5252d8115e11c20c1890f1301706ea434a8376ca23c511d1bb686ee46ef21a541a5c0698037a0359c1b5c06e0035701c0030dc191608c405800b59040042fd233a90c6c0cfa45ed05ad517de96d4461b18348b7f06ae8c2c05f982a085698200a2fd9203605984597a18310af00585105f0e0f0e9105fa4675237980de80645460d982f8332060c8583860c830ca5f343ad4511d305c0ddb46ef21bc10d2a0698069b01a840d5c069a30590bf64675a39dd1cf68e0f038603a6c1d740eb7030621a1121e2066219cf0b5a45ab210b02c04383c75d418a8189e301a0e121d020d1018e2288e93142b23181008d904014675a38380e900eba0417a1a110b080494066305ce8675a3a6d1d3c8e0f070b01d640ebc10f1034223318673c266c0c8c86f4434a81a501ab415910b4a88da86578684822c96e5833a2196430641990673c383c1c2c0e27071f17ef867522fbd0bcc16b519f505461a2d05e90d1905ec17df040042fd225d9168e8b7b030896b68321017c41c4e0e8702dd0474820025edc2fd417e117b40bdb2f0514b6023825ddc2f6617cc0bf3a1a540de85f7a080084a442fd235681af406c1036b01b701b7e5efe128e84a44be8025a912d6095e46ada35791a5c06990370036ec0b3205122ed1046503e421440a28c1c243a8c1001094885fa4377237791a5c06980361036b80dc006ae035f036e820be84f902cc825ac12d4846503e4214400a1285ac461d810b82c042f6c2f3c1786434a837980de85eb22efc1c6a0bf497a8431c2306cbbfc1448322c373c0dd45e7e1bd486f6469701a640dd006ec02f40bef8bcd21bd10d2a5e1a0cc2335e2f2486ee46ef234b80d3006e006dd1784842d8987867525d9c17de86880a238c87852f21cd91cdc8e0f038481ce01d7643d60db80dbf02cc8b5a88548638837a25d050d2a5a2a0a24191a1c1e1cda0a74048504a3225ed1c6c87090e43055c0a49a35691ab686ae46af21a541a5c0698034c81bd00dc00dde06dd816642d2e191a094886ea437621a540d320d5a036e036fc0dec059905ad22f6c20be896b04b5211940f9085100b53864685ed0cfa85ed85f8854f850a825221164115e07f803f1096a8a5b1144831b05a0867521bd12e82869502f3037f867d4524c2fc418d0b9ac106422941bd10dec8695034c835680dd814930bf304f90a1505680a5b219c52dcc38ee0c54323a0bf48bda068fa18705adc1570291e524e092a296e0d2a1aa60bf085f945ed96dd8457896a834a835e80d8204f90a1105f102dc02cb90be005c1172f056819cf0b464a210dd68417a38390e148e1a4707838581c36075903af01d40b84438390e148e1a4707838581c36075903af01d40175e0bf64675a443921e206640663019d10c188cae0d090700434c03778a23c129119d68642071d81c901c9e0e5e075783ae812d494b608788155008e084ca438aa12541c2c04f0075b028792606339e1c1e1d66296c11c219d486ea437621a540d320dfe037b16a284a3a33a90bcc0bce2b410b564b518d5b868fa1b890d321c1a128e8bce059d8257909842d5a0bf48c4f0315030191bb686ee46ef21a541a5c0698037501bd00dc007000675219150c6c0cfa45ed02fbd167605f842c50b5687f5a16e4b42c20f8575c1001128e85fa45ed017e117de8b5b42c502f38186c095e42a80261d10b616020db80dbf06ed81664b4bc34b8370419150c6c33ea17de8b3f02cf0191516b496510de9054509fd095e42a80d1f8b4885fa864f05d482002251d1176045e2a3b05ac4322a30d81836301a128e85f944b7893a84a3a33a91ab40dfe0a5c095e8a8d8566d1134166842b2015942ce208ae0ad8852cc11ce845c0577017540b2c8598457d018980c8c944b0de904014207017542b6216044200a21982bf290ed11cf15f303d32598d28ae524e154c15a6080284a442ec0590c1f0e845a045b05941099c096a471da38f91c1e0e16073b81c282c9c20be0840206e0d2a36fe2c06164d42c216048200a1291105e8e0e43852383c1c2c071a071f046fc25141005094884d10457011602c0616310815820bd20608e0f071d825a92094891f038aa12891c2c38de0a2807ca4b162189815dc16620c8c86f446f5237ad0dec8695069701a600d3206c40364835fc1aec06d20b02a383c0e34094642512245c2c2284da02a10299809ec89fb45070aba828b0582c28628a9a04e7014c4527c213809240fb6454d027380a624db62bf20aee0b2d04014252239dd1cf68e0f0386038381c76071c0848082f8ad984018843959182cc225191cf6870c0e39099a0af815e282e895a88a6202bb8296c899e071da4f051c1e0e77073f81691178c05f945cf016102cb456e82bbe04591f0f08ae0aee014d0a69c251d09488626022c014d0288e8ddb46ef21a540d30151f42ed036380d5c0e77473da56c51c1e070c0567838ec1d6e067444b521938196c04be03e92257909b40a86047d0a3f873ba41f8417c56710d28869a434a834d80de806f028a30e0e02c2082f8200a39dd1cf48e0f070b038381c7607150825082f84a3a33a92a2605f942fc2179017b60bda04af233e91abe8d360e031136080115654ab6158884af240186ef414945174251d19d48d5a06ff0543c4af4100110de0876103707404384873c8847882f87078e7f884894b68a88095e8577016991cfe8740470781c241c1c0e3b071b01cf02aec07a642002547d0c4c0877021c0421c40dc1291176c05964ab821338133e25aa080284a244a3210d091d415900aca0474438a21c240e8052de0a74556a2aae52de124c05840b9907091c6d040042e8824e9093888fe0246081b834c0d5682ee01344208a52a609488e7f43a02383c0e120e3b038a038d80e7814b6023a215900a2a0f874a9ca12f812d49541434a8376c288e153f29a506f40a9c0646829a029980f4c87d242ee012104a3454dd0c4c547e128e84a4432321bd10d2a0d5a0a69225790a68053104b581e991f6c896a42ee0124025141a851a8e8695069b0376c1bdc5146093884c00bf10aee02ed059884af2226c40dc21b8a7fc100508880442105f090f09410d47469b037b8323417440bca17e615dc16920bc805ee19f5040044a3a376d1bbc86f0434a81a601a6c06a1035701a6808d888da422702278a20c1005128e8cea422281104110e07a64417a26680a680e0e43842383c0e120726072b839fc1cbe14bd07c3a52dd11bc08db09e0a12f829a6944746eda37790d2a069806cf81bd00d5c070004af215101574854c028701f29153e064546370cfa8842010010bf4869406ed819191bd6869806bb013e113de89b604db8206d13ac301a0dd486ec434a81a641bb606f628a305d10bf30459028a82819140e8a8f09cb0bcf19f50aee0b4d04a444cf013404b5410051c4e8714470781c241c1c07400417a15e0115c169a0802902b082d082f84a3a376d1bbc8695034c01ac00d5c149304af211444bb41005108c04240282215885034301919f48dde434c070084a3a265c0998257a12bc90841ab509474856a140109f48a9a054f028b812bc84b60a390400484121a540d281479440da18d408740c8e427c237ad0d3035da080085fa434a0376c10368c06421d0275815fc09ef435d235d90d788d2e034c034d80da80deb06db84074833444c427c410b880cc150809b4145f1575097b12d50d9f4368a1a540d300ddb06bb0511c27b450f06f5c35690d5c8695034c01bd01bbc14470c8d06951b3f10c21b3f0bef45ed895e82ea05f9834a81b701b7e05990b5905fa4314126d86032486c6edc1bd0322c34b86df425791174206e2236376e21ee1bb20a9025ee0d3037ea21ca14020b90171a0dec86990dd906981baf04f6421484f882a50a07834a81b0450b41005094887d249410fb68200a129117ec8ceb464b8193019360fa743ee2508409449282128d0401438d238d91c748e0f03848386c1c1c073403ae020bd0ce4848605638522838d2383c1d3640ce21dc40ce1c3607502067040144a3a33a9095c0a77029e029e814f6077003b903c580f1807ae07af83ee81f7607e403f303f38129e0678033d049b0270c8626028904ef427ce853103ea240cd1d368e9e43a82383c1c2c0e1b038d127f8200a2fd927c613ce0945040145fb2245c0b6813d004a322438105e8e1a470d81d400c188c1a089081f5123461350149f09ce09380a4f8200a2fd90e348e36470781c241c1c0e9b070f020bd0c189111061701858277e109a08029011094904014707123a842704ee40b681086276b053103ea21248220e40ce0800939b428a014540f8c87be49cf8128927308e374593038580e2a04714323222680de890c104fda1a54136c069410370917024901f51139c4db627288b26049301289086c871a470787108200a2fd9206088e7470781c551d360e160306238dc1cf406160251210d02cb44cf1109c0bf6428904dbc0fa88492025121c691c748e0f070d83a6c1d74075c09ba860c827410968675a43c40ce88ce746570331c342414c426ca426e08008a4f4364a1b290d2a0d2e035c81a588df42fd90e34871c471d2383c0e180e1b038803a6c1d740e7b03ae0183120360c1a03f0a2da8269a108604930161021b417e909d41092180d040042fd218a0180c8ddb4378243c40d2a0d36033a236380d34064e032d0206d0f9884dc1475040145fb24bd4217a060c460d01448260413120417a106020b48b6708f501f51263413200527a14a1122e0cb7025121c691c748e0f070d83ae80eb844220bf486ca48d1a34b80c5006ee180d040042fd213a809d20c06440da1bc11a6c1a6a1c1c870a4707838580e340e7703ac81d7809448bf64887243c40ce8861805cb0b2e83480c7f8200a14c414cc07d443e624bdc105e870a493e238580ebc43c6090c11e9128d04004200a287c0a280515056781f190f7c929e42740273c139c07d4496a84ae909e212da0417a106010368694434a834ec1afc06f404fda407445342fd91c34927c070d81d4030641001080285fa462b0441113cc0c06434a81bb90de08d7e0697034d813f684fe436101a6811340c6f040da1f850a14841802dc81170105e907f08e3040145fb24aad0830082f4707238691c1e0e1b073b81d400c18901b03f0a2da88de410010bf4881b434a21a690d2a0d36034e01ae40de0087f0603226dc27c4100517ec928f438d21c711c1e070c070703a6c1cf6082f430622bd8203612200b3104a244a32245c251012700527845f83ea4100509488531053301f510f988490024201218807c38f81c3411e1105f0ceb470721c29221c8e0f070b0331c0eb2075e0342232b833a442444b5436590d300d8621130c56180d040142522139824721246092da145013be8e4f43942383c0e12071a038401c78094491c1128d0bf6485e818310a2412134298829980fa887cc4925a1c691c748e0f070d83ae80eb8486a080284a244a3214b0090c443e248810bd20670401428a0277d1c9e8728470781c240e34070804a322438417c100517ec8867021a812890e34871c471d2383c0e180e1b074d83ae81cf6075c030624869143e0514028a81f190f7c9033080d82cbd0fc28b670637842250d8291a40c8b05120909a29980f98903308788196833a410050bf48bf648ea218980c500c560316030191bb686ee434a834b81b3e06c20365037d81574899a079fa177023ae11eb4433810d40944871a438e238e91c1e070c070d83a6c1d740e7b03ae0183121e20b2e430c067488ee245f90e348e3a47078386c1d74075c087881998673c12910944894642480241c4b541f5109e08a4f4727a245c883442240f8c89da21d91140079fa46d91c4e87154707838581c1c0e3b071b91c7827b227ed21ca1aea0bb00401425221289128c88670417a241c092225aa13de912d09ed05fa463784075215a86f444db90c38200216d02268113104f7a13d9106c04d908d121001225c842808d18293c0fa889da03e324214844c1a5437a44210364c100117ec915642dc81f85225c84280427810a822f807be42ec042f40c18840148c2820bd08ac0af6087201f192316090e128d071a471b2383c0e120e3b070f107a870721c211c1e0709038d01ca009e0892702ec04a282fd24075224684da04db81bd11bd48deb437b21a541a5c0698034c81b241b7e0dc706ed81bc80df406a5037201be01bf406d205278301911fe0aba430f22d6d0b5885f405f302ce8197e8b7602df0195866dc129111ce8474488b222680e10870a4384838580e500e3e04efa119412d48458045781f8522461efa0b72045908e905b8046708e782002266815748d9f4368a1a540d30069406bb027bd087008771037084e0897013d91aec869806f5864688960646841b081b820021bd11bd68695034c01a501aec081b441b09ef86378439880ec249c25141218128c8426471b21c2470f41a54375434b836141b49191c86990ded04014473a11d10864082f422b043a83df420bd1c1c870a4707838580eb2075e08788ce7874da425c251443c433a417e90d820ddb0603230dc284410e40878206e1c1e0e16075d01ce887ac2ae90da48699037b064688788569837b22ae90d321b4a19d68d270693068488060e9e87078e2783ea2197829442268115c10d1211d0518148d10ab13ff0d2e1aff0470422e04214507c385874f439691c2c387e09488e27438a2383c0e120e3b0396025a90a941406105e860c470d2386c3a841f851bd48c6f0697035fc4ffc383c74dc15504b5417e9212c8c3b032322c6d1bd686980db50c06434a8ddb86bfa34b81bd4191a0838229a080284a4474da3a790ea08e0f070b0386c1c4e071a071f03868105e84a244a32211884e413f9191c8d7f46970dea860f0cdb8200a12911d368e9e43a82383c1c2c0e1b071381c681c7c0e1a20e9090720df0926094506950d930946474da383c38d419190a1086f4434a86c188420ddb87078e3b82512247c4b541158115c07be43f0a144480ec144028442dbc80bc421034a4420d0d8286952105045c210306f40c8d08c7028507c68713a383c707417e9189c0629180d04a4422b0109908e089070232896a825122519105e8907022b025a9098a11c20e120e1e084d0947467522eec0bbc2fbe090a25aa20328b1f45cf857684a3a33a919ec0cf712bd094743fa03efc4af42fd9185c13920802904f04a3238dd0e388e16038601c541cf60474442385988200a2118084a0474481a85988252211d111ce84580463096a8200a40e809448e37438e238580e180715073d8239d10cc2cbe08028431021a0239d165e8715470b0e7a85fb218b818b6183208028e27038d0239d0862128a1c1c870a4707838581c4e071a071f01289128c84a4423a2239d12ee04c512d50b6a06378c8e82dc82bbc2cc42dac18b42c7a080284a44473a11d108c80466045701160105e896a43852385871f42fd919d68c5f0319014087c3c1a6035741001128e869406ad0206d0fd8257a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20286 24381 == neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20286 24381 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 57 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 3 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b20 : f 20 = true) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 65, 79, 86, 97, 106, 110, 113, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 20 ||| neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| pos 55 ||| neg 56 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b55 : CertH5.Sinz.extAssign p w 55 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (54, true, false) (by decide)).mp ⟨i, (coord (q i) 54 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b39 b43 b48 b53 b55 b56 b64 b72 b84 b96 b106 b107 b124
