import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763)))))) (.fork (.fork (.fork (.fork (leaf 9866092675) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 9866141827)))) (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 10939949187) (.fork (leaf 13087432835) (leaf 13087563907))))) (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 7147429601283) (.fork (leaf 11545476112387) (leaf 20341569134595)))) (.fork (.fork (leaf 37933755179011) (.fork (leaf 11545744547843) (leaf 20341837570051))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 81922811273347) (.fork (leaf 108311090339971) (leaf 81923079708803)))) (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))) (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731)))) (.fork (.fork (leaf 21441483431939) (.fork (leaf 21442020302851) (leaf 39034206347267))) (.fork (leaf 39035280089091) (.fork (leaf 83022322917507) (leaf 91818415939715)))))) (.fork (.fork (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831))))) (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741)))) (.fork (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404)) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 1138699))))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))))) (.fork (.fork (.fork (.fork (leaf 24740152582149) (leaf 42332338626565)) (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 42333143932933)))) (.fork (.fork (leaf 42334217674757) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612))))) (.fork (.fork (.fork (leaf 81000834017453136398098442) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 1171471))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 43431850270727)) (.fork (leaf 43432789811215) (.fork (leaf 43432789794823) (leaf 43433863667727)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198828687) (.fork (leaf 120295719893927177397289094) (leaf 1187857)))) (.fork (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))) (.fork (leaf 79724190736521) (.fork (leaf 114908697059469) (leaf 114908697059465)))))) (.fork (.fork (.fork (.fork (leaf 97316510998665) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)))) (.fork (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801187861)) (.fork (leaf 83417800140907063963435012) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371656237074)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 117110136348821)))) (.fork (.fork (leaf 117110136283269) (leaf 122108149311589196837830788)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546404981246148614) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 1253401)))) (.fork (.fork (leaf 13745439023113) (.fork (leaf 48929945346057) (leaf 48929945329673))) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))))))) (.fork (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 88520954929301) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422878472489566344)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))))) (.fork (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))))) (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))) (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 14698143899) (.fork (leaf 12550627475) (leaf 14698111123))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 124527476834463938610626700) (leaf 1302559)))) (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))))) (.fork (.fork (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))) (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331))))) (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853))) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))))) (.fork (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (.fork (leaf 56628540153895) (leaf 56627600613383))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120685952352403462) (leaf 100617059360903)))))) (.fork (.fork (.fork (.fork (leaf 127005875364007) (leaf 127005338427527)) (.fork (leaf 127005875298439) (.fork (leaf 127548389367904913555996806) (leaf 127550160291368085293949090)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291364786691915910)) (.fork (leaf 22542605918217) (.fork (leaf 57727112241189) (leaf 57728185999397))))) (.fork (.fork (.fork (leaf 57728185999369) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 34637770743847)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 131403384938639) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))))) (.fork (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783057)) (.fork (leaf 106114751766673) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568025198314593222676) (.fork (leaf 99517816152213) (leaf 131779851142528144019587220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 100617327796375) (leaf 135801968320663)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 35737953443865)))) (.fork (.fork (leaf 66524816023593) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))))) (.fork (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))))) (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093)))))) (.fork (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 46734412128261) (leaf 55530505150469)) (.fork (leaf 97926681115943860034904130) (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900))))) (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (.fork (leaf 117111747289221) (leaf 125908377182341))) (.fork (leaf 1630279) (.fork (leaf 43435608825863) (leaf 56629748359175))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (leaf 127007083520135)) (.fork (leaf 118211393151111) (.fork (leaf 127008023044231) (leaf 137221566956385805480247430))))) (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 57730333745221) (.fork (leaf 48933166948361) (leaf 57730333745161)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128107132035271) (.fork (leaf 128106595147913) (leaf 128106595131529)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 50033081294923) (leaf 99740291233316286277107722)) (.fork (leaf 138430640403998419151503498) (.fork (leaf 138430640403999518663131274) (leaf 1679437)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271330891)) (.fork (leaf 52232104534031) (.fork (leaf 61028197556239) (leaf 61029271330887))))) (.fork (.fork (.fork (leaf 61029271330831) (leaf 100948774286038799349235726)) (.fork (leaf 114912858267791) (.fork (leaf 122609573945487) (leaf 131405666967695)))) (.fork (.fork (leaf 113813078204559) (.fork (leaf 131405532684431) (leaf 139639123456720932223631502))) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62128917192783)))))) (.fork (.fork (.fork (.fork (leaf 62128917192781) (leaf 62128917192777)) (.fork (leaf 62128917192721) (.fork (leaf 114912858317001) (leaf 114912858316945)))) (.fork (.fork (leaf 114912858284177) (leaf 114912724066449)) (.fork (leaf 140244250521373594172883144) (.fork (leaf 102158438020456222074355730) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327403610181) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974726246480931749908) (leaf 134705007206611)))) (.fork (.fork (leaf 121510330785941) (.fork (leaf 134704470319301) (leaf 117112149942421))) (.fork (leaf 134704470319253) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 53332287332425) (.fork (leaf 66526963769429) (leaf 53332287332377)))) (.fork (.fork (leaf 66526963769417) (leaf 53332287234073)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 119311441764553)))))) (.fork (.fork (.fork (.fork (leaf 136903762043093) (leaf 119311441764505)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 1794139))))) (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 139103053717709) (leaf 121510330736797)))) (.fork (.fork (leaf 139103053717661) (leaf 143871470702081848601313436)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415))))) (.fork (.fork (.fork (leaf 69825498701855) (leaf 122609976598687)) (.fork (leaf 140202699579551) (.fork (leaf 144476007398866557538517150) (leaf 1843297)))) (.fork (.fork (leaf 53332690051161) (.fork (leaf 53332690051105) (leaf 53332690018385))) (.fork (leaf 53332555800657) (.fork (leaf 53332555800609) (leaf 106390194929471084095537232)))))) (.fork (.fork (.fork (.fork (leaf 106390194929471084095537184) (leaf 106390194929471084095471648)) (.fork (leaf 106390194929471083827036192) (.fork (leaf 106390194929469984315408416) (leaf 98)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 6778806307))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))))) (.fork (.fork (.fork (leaf 1876069) (leaf 64328477483107)) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)))))) (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65428391780451) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 65427854876711) (leaf 56631493189671)))) (.fork (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))))) (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))))) (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))) (.fork (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147497805479605312215908520))) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715)))))) (.fork (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957)))) (.fork (.fork (leaf 68727060930637) (leaf 68727060930605)) (.fork (leaf 62129722466349) (.fork (leaf 139104127590605) (leaf 139104127590573))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 1957999)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 62129856700463) (.fork (leaf 140203773452495) (leaf 140203773452463)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 62129856946281)))) (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 2023543) (leaf 113039213253971786519593046))))) (.fork (.fork (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055))) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 2039929))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528306077785) (leaf 66528305946681)) (.fork (leaf 66527500640313) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905775456441))))) (.fork (.fork (.fork (leaf 141303956283625) (leaf 152334099125940578825339096)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)))) (.fork (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))) (.fork (leaf 250) (.fork (leaf 8523849851) (leaf 8389615731)))))) (.fork (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833459) (.fork (leaf 8523833435) (leaf 8523833403)))) (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255135803) (.fork (leaf 17114833147) (leaf 16980599003))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816699)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019293) (leaf 68727732019261)) (.fork (leaf 68727731888189) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253)))) (.fork (.fork (leaf 153543024963568506460930236) (leaf 69827243532351)) (.fork (leaf 140204578889967) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))))) (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (leaf 4292877)) (.fork (leaf 4227345) (.fork (leaf 4309265) (leaf 4342033))))) (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4227357) (.fork (leaf 4243741) (leaf 4292893)))) (.fork (.fork (leaf 4325661) (leaf 4210975)) (.fork (leaf 4260127) (.fork (leaf 4227365) (leaf 4243749))))) (.fork (.fork (.fork (leaf 4210983) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4243755))) (.fork (leaf 4292907) (.fork (leaf 4227373) (leaf 4243757)))))) (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4358445)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381)))) (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))))) (.fork (.fork (.fork (leaf 4276537) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161)))) (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465))) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4211015)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321)))) (.fork (.fork (leaf 4342089) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4243789))))) (.fork (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4227417)))))) (.fork (.fork (.fork (.fork (leaf 4260185) (leaf 4276569)) (.fork (leaf 4325721) (.fork (leaf 4227425) (leaf 4260193)))) (.fork (.fork (leaf 4292961) (leaf 4325729)) (.fork (leaf 4342113) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4227433)))) (.fork (.fork (leaf 4260201) (.fork (leaf 4276585) (leaf 4227441))) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4211063)))) (.fork (.fork (leaf 4260215) (leaf 4276599)) (.fork (leaf 4227449) (.fork (leaf 4276601) (leaf 4325753))))) (.fork (.fork (.fork (leaf 4358521) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4325757) (leaf 4407683)))) (.fork (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183))) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424069) (leaf 4440453)))) (.fork (.fork (leaf 4473221) (leaf 4505989)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4505991))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4538769) (.fork (leaf 4424085) (leaf 4440469))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4506029)))) (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4555191) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4407751) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))))) (.fork (.fork (.fork (leaf 4440525) (leaf 4538829)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4424145)))) (.fork (.fork (leaf 4489681) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4522453) (leaf 4538837)))))) (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4522455) (.fork (leaf 4538839) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (leaf 4407775)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4456935)))) (.fork (.fork (leaf 4424169) (.fork (leaf 4456937) (leaf 4506089))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456943) (leaf 4424185)) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4522493)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))) (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13690830859)))) (.fork (.fork (leaf 13691347020) (leaf 745483)) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187))))) (.fork (.fork (.fork (leaf 1925131) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))))) (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13422362643) (.fork (leaf 13422977096) (leaf 13690830867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13691412556) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))))) (.fork (.fork (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 112160387203096) (leaf 10201292824)))) (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 11274616867))))) (.fork (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678)))) (.fork (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819))) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))))) (.fork (.fork (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776)))) (.fork (.fork (leaf 109962437656616) (leaf 112161460944936)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 100067638165556)))) (.fork (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 112162266251316)))))) (.fork (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726))))) (.fork (.fork (.fork (leaf 112162400469046) (leaf 12214558774)) (.fork (leaf 14698332214) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (leaf 1925307)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772)))) (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 1925187) (leaf 1925315)))))) (.fork (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 13690953804))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 1925211)))) (.fork (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1674da9d259d36d05b684509a005391e3f59d343d93674d0a720f1f45afd9e6ace9a14e81d740779079f81e840fbc0fc707e796770ac5888d72ce9a2d7c0f64d9d36cf303c7d111c0bae02543674d0974053a075d01d780ef20ef6079f81e840fbc0fbe07e383f3c0fd04278431554eface9a14e81d740779079f81f781f8e0fcf200c218aaa6a5674d0a740eba079f81e841f7c0fc707e782d7e821c10050be8d9b3426b01368136e0752075383b780ee007a007a301ea00f520f5a2c4115bd909a01408469fa1a851a2c068e06dd81b60b36885b103d22a61c0f3093bd88772cf00f31040142543660d104e04150447812e41d3c0ea6075d81d801d9c0ed703b61620811ae5996443716669111c075043aaa134014ce5706ab710ec642d89410c7ac41d56197e0b5f2821953500ea085392cc336615188e075549dea36b91a2c0da61661b445e500d58a6b3bc1620175d12b2b3008efb03f7571a8ff196398b2f88a26b0f90b5f28f015ca8b1f0597043b281e040fd8107a4793a1b51a1e21eda0800894f688b964cd081208160224011280960074e03b303b581d3e8762691e217240b9c0754453395cccb2a6567f5ee2014e01d8e8759668001d59897364d6a22e1f984222822181bae8dda437721bc50dd80ddb06ef01bc81bf40e460727839680e820dfe0398839381d1c07390886040d4523285380537141481d8ed934031a218aa88bd32f865f963acb25c8ef707dd58ecac9321de01e3c87b15f05a299c1a2c0d763721523c42e496464b22e886e2c8e312fd0d388d3b68fc0771aa6a03c593a02f6361e1c54d41e5d040044a7b445cb20a88ee0477811e00f0408070407012a81db4877e6b3fa2b1c7b880eff688ba1b2a88b953500f248794078b359fdae5e0a5e0563814e014dc078d6695878e820022f9da22e040d04d7026bc09b2075103b703b7c1e7c0f4ea36d54d40f21047603a701de81e0c54d41db704014254224dcb180847a047b025bc0e9c0edf03bd03c180f105882288b81354b1868b5e02d8016c40f008efe4447014e4175c094646ffa1c091c0c86ec037801bc80e6c0745039281d120c7d410c197e5886ab27066e465f814e4b128867a076b03c380f580fce03f803fecb10408d7026a82d7ca0864f6142e481ee5b15658841fdd05880447111e5188e13bd57c8236b90e828744468b01bb00de40da606eb8381c1c0c29d7199803e9d0fb8a5a2266b0fc5d7fec235c09aa588145d781d980f040f4f07e303f68b1040f6e45af9410cb10a8baeae0b07f46b14a21b9ec3c2adeb4ed5c6cb08007b442d8961e9156e07b6ad3b0f2f288b83d980ee2075403d881ed8a086567466d8b5d6810dc044402210a8850b920dd746ed21bb90de2bee3220421bb01bb60dde0379113d81bfe0e0e039e01d040e920e1e038b01cc40e800705038803a380e720f5f488615ff8adf007b0593821690a2c83f1368b5813f8280a3ff1248607c751ebcc6e4054b050e85f3b445c144c57fa44cf0267c0ab20ab61543960c10bf80ebe07dd01fb0a02885b1a087040045f3a9900b04a89ae04d781d440edc0f3e027d29b80a0441001129ed1172c00a11200894089603b1216c4910885c92204313d80eb2cd0003ab21458ac30844402210a8856e380dd746ed21bb90de286ec06ed837780de40dff070701d040e920731074757b085af8336d0ce3404e0950d11721f6824be87455fc50eca0f4e03f603f9dae4e85b102aa82abe4475445cae5257d64298014c8afccd01447cda1f590b62447ba38957dc2ba4958a55442d7e003bf57a882d8831589d8485c9aee5511703b123ad90eb285b1223dcec282002253da22e57ae440b01120112c04b004ab0256c0ec4d6295543816c49d84886e02220a8850b920dd746ed21bb90de2c4f603760376c1bbc06f203aca37fc1c1c074103a481cc41d1c0739227301d59a2c844a11d8f57a207df81fa40efc56295510a2d7ca22e4e03603221724188e5ac208008be7688b816c418ac51c442e481728aee8856a056b03bdc1f7444f607cdb5df08512243846ffa1bb01c5e0e3a028c15e2448ba3f5a166e497b44dd9537d0abc051519e381f190fac8a97027507c75938a13ea10dc101b46c321a381b7c245d0323340547eb55dc90ef0f516a22e56294437011105442bd6246eba37690ddc86f1627781bb01bb60dde0379156f51dcc8dff070701d040e920731074701ce68b2416c40ea807b62b9481ec41ecc511703b894789ace885c91510b10211bae8dda437735cfc6efd445c09aa571b03d8a3efd0a6405b128e1a1f310b9313da0dd80ddb06ef01bc089ec50f046ff81d041c760e8e038c81255f75c14580a2a075664f58eaf82b201350134c567f4222c44f82d8d1e187a3a16c6abe4253d19b685d802ec81e041e9c07ec07fd95c6c1fce85b1243c85f18447567f8200a17d10ad2056c056d03afc0ef807a207dd83f6c0fe207f22b84a1340156e079167b4d5bca88b95a7416bf3e4e0c555c0e111c0539ab11040042e7125d092ce04a14250227dd09f8883e042d125bc207417d10c3c13d6080285f4426b01368136e0752075383b780ee007a007a301ea41eb607986b5295a9d0b1056ce4315014d0adb2440c03c521354174c496103d322d7c83d90756129e886e220781e290b9c491e24ba124600940c976222684b1a2252311c277a8dae436c21b651a2c068e068f035781ace0da603570359816be4efc6a6a017240f14d117220781354ad60d69f0d3981e990af01d430ab9b557079d41e690a2c56ac146907a68254222ec22eec0de425910fd83d22315a2254297816be4efc429c81e290b9d520a0b6a48ff0f4d0510028881448144c079803b901ec4ad288b5fa47b0f6603aa81d50a3525117065f95a110a720f6e0ea3a1dc40f5c8f6729cf216c00b62fe9a0f720f6707b7159fc0ee359f6a22e0588998f07b442d8923f9a9a805c92a915526aade158b00f6885b12883923f9a36a85c903aa83db8129ed117046b81354ac94564843dc910214870c4f60623837fd1ebe95740a02853247fe206ec02a08381c1c2c0e2f071d015710a300a9619e381ec1889c0a970258b1b901ebcb33f218d87b582aa959040f72511703d7310210a2c0c470ec1c2cca88b81ee48810a438627b143c1188e0dff4381238191ebebff1037601bc00de41f1d03a2839ec0e8807b0488643ed83f0356c90b63441e144c05d002002253da22e55e444478112008940eba075f81d981dac076242d89476195b6c90902542321817ae5117026a913d84870c28903aca37fd0e008701668001bb01bb60dde03ab2381c0e60074503a60379c1c1e074a06fb01c800e5805162117a4430abe005b66281222d8091225aa42d50233c80b825da0950866e688b925883050b6982480a98d012ec8cee02f50265cf5141001129ed1172ade156e911dc0478074f01de40f040f0e0255025680efcaa8702d894761a1ec04d5227b090e10eea8dff438021c050dd80ddb06ef0381c0e8a074a06fb01c80221855bd67d9a1b790d180a869f8b44f91dff07ea42d8cfa8aadba32fc16bf5352ab6455af43fa216c418ad0a320fc085b1248154f9846b95681ab5085b11eb134711162f1046a22e0ec607f701e4909aa0b5f2473a311d459d445cab328b372ac603b181fdc55960f250b5f2ac613c347f35102116be0c47a205047603a703b7c1df40772477f228980b623d6268e222c5e22d41620aafe558305af95566ac05445c175e0f069389557caaf55117077d03f6a663c1d441e7d36b60950d1172ab8211d812de074e03bd1535033009a2aaa7704a8688b9331d0ecc078207e3012d01edcd4d4051301e5111ae4189462384ef509aa0dae468b0369886a3556a0a8208faa9b31f600ff104a843373445c0a200ace2a9d9331d175e0bb602ee02ee80ecc078207a783f181fb404b4025b033bca9a80794446b90625188e051603e0b54f491fe1fe2a22e0b375dc504a842fa219b9a22e047604b781d381dbe077a07831535033008dff470321bb00de4073603a281d10206a29e86941511703aa83db888103c5a0f72077203aa81005190c0bd7288b912591ebc8f6e078b21354a9f68588121c324241bfe87004380a1bb01bb60dde037b0381c0e8a0e0f06fb01c800e5840144886132580830892e02329243c32121828202485b6a88b932f03da412a10974075e077b03ef80fd00f1f429c94c8d0b9254ec6a7493c343d9553780fc0d4e8451307b2a1a91539110dc3d620f6504d5244d9445c1ef48516859909ff8779058803d9228989e44888ea9af0532223c54d5a5ce0740a139428be1dec253d0950866e688b824dca73c8a260533952090a7c0a7f03af03bd80f4207de07df01fa00cf24f2262028f9bd803085c903f021a38188e0695035081ab80d6006c603660f718096288d72474816640fc485b502bc152683f302eb65d55131681c8c86ec039b10fa8a93c0f7a48bba2b3c0ac93c0e0a8849d5431a8f8544fdc3218a22e0dd746ed21bc50dd80ddb0379039180e82071603a001ce454da059461f5015f8160e0bcf02d4b0f300c8008bf050f07c584a7b445ca3c253c11fd52f9bd803093bd42e481a38188e06da434a81a840d5c06b0035e01b180d9806d41ee301a4009628d1f04c38547011ae48e902cc833eca8a287a907ad81e910f4c85b502bc151545f22059442bf02f3c0b5285f142633dfa829c029b81e74be730f3d04a8433733ea0a81a54172a24a2ed81d9ef786a22e5425076303bf81fccd4292203950ed0a2c051507bf23e3d0a8806357c2b094f466db445c179e05f1431f0f7e90d0409fb02a60131893aa0faf47bf222ec30169972432a49cf829c029b81f3cbe731f5f51172a1021d910b6a541b7c5751172a0d21e010b6a3e6d4563c9c7a88b94375158efb4a0be8866e464b0325c0cf4076c07f723fd97c32c4095d6d540b43b62a808200a12a1a22e53fb423d011f012de0efe43c0216d40af03abb429c029b80eecbe731ddf53f8076301fd15e4c12a10cdc8c86288b82218088a53e045db0177017740ecf03fc27e610af005b506eba1bb01c9e0e5a039f016850b40991e045d8c768200a12a1a7968897022601134089c076442bc016d4179e05f1431f031dc17763dfa43ac21685152c05151e5b0e4fa88b943753f30bacc4563815907d0a8dd7437724c7284ec100117ced11702b4815a815ac0ad703b003be81e8c0fda03f801014081007e968f6a1724a094886e286e27e611bae86ee4378a1bb01bbc06f203a083a380e72110c081a8a4650a700a861f37532907b31445c0f64532542e481e600f72075503b903db81ece07b46996a2978158e056402b282aec0a703de247afb4cd011ae3dc403daa1690a530d3224288814480aac0558224b225dc0bc2047e07af34d0c0800d286449d14d951b4c8da7436a234580d18068e0345035188ae488a70207210a80c780c7b8aed05f1694ba1798113c04a842fa219b9a22e0cfb29a5825d91c0e87044382a1c190dd80ddb06ef01bc84226874d073781d20199c0654282649568200b445c119c04714b9c21be5103c06ec30a304a8688b840d50e6c8e6f4376037780df2070504bb2233808e2889e294bb11e826054b0c80308c47296a13d703dac16040b68f6bea22e4cbe443714b0e873547850b9a51cf03ef5323a91e33b4a77e53b4a79141001129ed11703d901e600f72075503b903db81ece0f6628f0947990f6885c9296e932f1a57c8a5e0563815900aca0abb029c029b87bc488d7044f0f7101ebe87b5694c214440a24055602ac112591ebcd2f1449d1262108340d27468b01a281a7e4959420722318258d445ca5285286481aa333c0e6c8e6e43760376c0df20dfe03989251d08e28592046701194126c05c842f3162ca88b821b8a586401868732311c0aca053829623445c088a1f9846eba1bb90de286ec06ef01bc81bf40e460727839680e820e4e039cd052a96107b5828852c0856394a610a220512a2c75117265e22978158e05381ef123d7d7b8807b5694c214440ab052b042f6529682002253d0bc005f146d32369d0da88d16034601a380d140d3f03528363c1a7604b162262247c118c040e447f8127908380634167d498c803105f145e7018d29324253d1b4c8da7436a234580d18068e069f81a501a7604b1422b2247c11fe127a08008cdb466f033ec0c6805e0293222278a4e8063c293aa34581a4e0d8e06d301159083c5902a4ae253e08008be744bb8229ca49a8d160345036b8081c84900b35a34e90d1806ea0683219408395496d08fc457246a321a910d180d1e06d381b24ec5c253d0c78524f468b034fc0d4a06a8035b0371c09628caf05e7994d86c703698ec5c12a10cdcd117034e01ba42cd68d06424701938422686ec0703838580e8a09765ec30cfa83a8cdad82002253da40488160447811200894074e075f81d981dac0e9f43b1348b5144c1d520ea88a67288b832fc9bf0886e0a6902f99177651170443011143f308dd7437721bc50dd80dde037901be40e180712072781c140e200e4e039c850a0206a52034563814e00eb2cd0003ab348200bc03b1ea22e05b51eb6022ec0af1424ea22e5a6aa3ce8a2627d4147b4a3e88eda45339164d0d388d3b468b01a381b5c0dbe59e151171fd5032fc0ea00f2e076d81e52701d445c0ec00ef7077d03f680fe13a121ecc51e443b8ced2a7d401d540ee33b2e0b11476209a00ab7074f81e440f120f1e079381e2a821d46b4a36a51cc078b23d981e5e077103aa01ec6768413580f400f469b630a2628e2213580ea40ede03d003d187f541e2a9c66040045f3b445c9d8489ae04d7813640ea20ea603b703b7c1e7c07a207a7d0f782e683a7c1db4078903c803c59144c0c5688b50f4e03f60aa60a1f03c9ea2c6858802d881ec80f30066e688b83d9c1ecc0f2f03dc81dc40ea807b607af21eb90eaa07b803b903db80f624e3242e4817341e2c8539026a9102108842a215b8e0375d1bb486ee43760376c1bbc0e3e03a081d240e2c0705074704430a2ec8cba066b2329819f48aa6131a49538254217d1a22e0c0f4ed2219500c2005490342215a10bc8438e0be8866e46431445c0c38064046771da4a88bc80c83dc03d9c1ecc0f2f03cc01ee40f64077103aa01ed80f688f5e43d721d540ee40f6e03d882238110c04450fcc2375d1bb486ee4378a1bb01bb60dde0379037e80e18071207230393c1cb4073e03a0838780e2c074003a681c140e200e4e074701ce4a2660b5f9d97066e688b81724206a16b0488602aec0ac005380537141480b48511a0c9d3448919740c7f321705f4433723218a22e0c0f43202195019dc8426a22e08ce046fbaef82fa219b9180e0604067b81da00f0807aa03f203f781fee0fff05af84f08a0865106a20944059201140a21530f6fa1ecb3c347b7c1e491fcc8f7e429c82dbc50e88532029803e7989223ebe0b9b3b320f59367289e685300faea3bb966c4a2f20d1cf9be09508f5f452f81ec10cbc092f19b10e63c12ec890f7969058828712f4f9a1bd3162998ea86c078b30061188eaf2a5795331e129ed09244c3812a4a1500fd6684b8ea083f30888602228375d0de2bacc437601bc81c1c0739081a8af290ac00538053703e6d0fac854c048f815711aec8d77435e234580d18068e06ad01a501abe0d8f069d83558093c88fa285683ded08ac045c1eaf8b3a831b026ec3a6e84f9428509fba84a0ea083f30888602228af2926380dd743772eb31158e06ec06ef01be41c8c0e4f07273a9a85e7811884b04ae5262d840d6166c1686a11e0f9b429c3b45828d07e61110c044506eba37690ddc86f143760376c1bbc06f206fd01c300e240e460727839680e7c0741070f01c580e9a07050388039381d1c07390886040d45794c3ea055d8158014dc07d6682903f59a0b6055c454b81f190bc0505e44bb840151a2c0d8e031a1ba69d662233818ee64ea1aec8d7746bda34580d1806900802a363c0dacaf960af005b5271f21651178e048d61a90c0f463f8cfaa62c22b1c7b880fd6522ea311c87f4bed608008be7426702678133e04d0026881564156c501342b502b5815ae0760077b83be80fbc0fda07ef01fc0080a040803c8240151a2c0d270360836381b76053907b33406ca0288fd64fa2816312036901f05ef1262059d414e4a0289f4502c6219190b94063592f74ff60fd34fac6807940390ef340260f054026a014876c078701e21f715400428108d3f4350a34580d1c0dbb036c04ef53ec41001129e84760477011e01d3c0784076d214e49fea858804474c5883bf2aa1c9d8485c9227b01dd59fac886e0221011105442ba2006eba37690ddc86f1477321bb01bb60dde0379014586e380dff070701d040e92073107471303090183bfe48708dff438021c050dd80ddb06ef0381c0e8a074a06fb01c8022184fbf67e2a1a300dbc674a0cdc86b4051da193833c28cfb32350be7477fb3ecd1b7686de468b01a301b5c06b4031e02fe909c0147227f2063e077321dd10a2c4901531a182883b881ec80ee407557dc5040142fa215a40ad80ada03b081df01df60fbe03f703f7c0fe44f934a04234fd0d428d160347036ec0db02cf01ecf4f6842e483d9d9f1a4f0d27c48fd782e68f61d0f22886e8b0d07ea42da93e149ed21e46126e40185f37a299c7c168c4709dea18a07b8c068e068b016511b5e86da57c8a1a840d78069c034601a400a700a6e246b235b81a3e07ce47d7254715c04223a48fc32fc9eb68f675fd513b080f22888e0fd505f4433723258192e064c9d8f05a493193f5c462393ca57f544ec209dea36b90db0a9c1468b01a380bcc0d5e06d301ab817cca9740a0482eec7be84f44279caf820763410050950882e04b781e201db6b717429c8a6ed9144853288f1040142fa33cd50ad91bbe9e640f2e03ca4e8482fa219b90a724f2a464b0325c0c98067a9d893de19d094db103aa81ee41ece0f6f03b903dba701c12a10974075e077b03ef80fca07e804b381ec97f540f1f429c93c189d8407e045d713c3d188e4f0782b30bae278633064d39c1f8909aa2eb661a8a2b3a781d37e9b4f421b87ac4088e0fc105f4472321c950dd806f0039b03a1e1f3c10050be884da04db83a9c0ee007a103d483d581eb64ed803cc2fea80f1484d5029c91129188e0c5603d222eb89dc8853011fc079e85d7110dd277a8dae436c2a7051a2c068e06bb036980d423dd017cd086e03cc2fea87ac4078a444707a4851301e62767cf7d676641ec81ece07559d970588919507b907b781dc81edd38ca0a724e8b03dcb3a9d9d808588062b48ca87f72fd71175c0c4709dea13e019aeb3dc06d721d050e888d16037601bc81b4c0dd707038381828124978199803fd97e3c8fa7666b07dc8200af61c7a7cbd8d47f72311c1b5ca9c145d70be411a2c05e619ee01d051d0e874446d301bb00de006f20a0481c941c0c0ff644a7305ad0b6a0426165f086e03dcaf61c7a7c8fee462382eb9538410019c648405020403d99144c4e3303f4a32fc9bf0886e271a81e4114ce4e671a95a36990da88d160347034ec094084a1672587e610de286f2039c840d5eb6c311c3f30844506eba1bb90de286ec06ef01bc81bf40e460727839680e820e4e074701ce422184e4546d321b511a2c068e069d812810942ce4b02e92bca829c029b81f3687d6423f0247c802c2f99177605d40faa214e09c7c05e01fad04a842da815e054da0594459b0c3510b4284c1091b053905d71f48a6d80cdba7152162091948c471efa831581e2c8ba788114e04428801444144c0a2702ab015600ab4449647af21ed1197e4df84fcc2af451bae86ee4378a1bb01bbc06f2037c81c140e721428081a817507ada8538053703d7d0f60c94203daa22ec0b6a08e744673aef865f937c49bf007b45fd501e490a723f5c46238a5d256dd2f8c2aeafda2998e8a5e0563815900a70053905374d378437137080f68cdea200c0174076423c5a17ce85f443372311c9b888c770617865110c101f9846eba37690ddc86f143760376c1bbc06f203a081d341d1c073908860303d7ada8a5e055d829b80f608b9f065d019a5194c0cfa4687a17980be4bdc24b090f1654c7286c9e9f24ef57f540c4706d721b6153828d160347035d81b4c06a105f32a5d07dc6abca452f3dd082c448fe8fa28f7296ae4361a08008be7420681358135c09af026c83a980edc0edf079f81e881e9e07aa03d613671144c3cbe9aba85c90797b362510dc3d3e5ec38311c7dc6bb2103c4a299c7b8c3dbc4354a345892420f3b45372bca865f935d40f1285cd053383d1d96fcccc74623814e014dc3dc603ce23ced92428d1603548359c7b78893b35cd053926b9131547a3c336d18ac04d5227b01e710a6404fa4354a1aa91aac8d16034601a381a7e06b4036a036f80c8cb6cb42a1019f851d43cbd144c0b5f26a481e259aa08a5e0298014c81e76879c426a82e9d1d6d2d0d0c540539062b03d1d175c3b21998f093722028299c1e8ecb4346239350110dc3db67b794c584563829b81e7685d21ee3124851a2c0da65fb54d24079383c590f1a9d4603c723c781db40790074f8289816be08d7223b24ef51b5cccd6068b12f6878bc253d19b6cd182688a17600bb2076503c081fb01ff407b6451349ae83ae01de01f7407e603d8a289893b86e423fc6040044a7b33f5102c04480225022580ea8875945130174816be4d0003ab2fd748f283b1e0a8209bb254f0500a677a2898144e055602ac112591ecc077107afa1ec10ba40b5f1fae925083dac100199b4840c03b8a1dd58b268eee42e901a711a748d160346035681b5c0d5f223c04ef41dccbf5d077fa16c225ed33601ecd333299a00b5f7f550dae436c234580d1c0d5e0357447882e902d7c7b8849121fad05d405af8ff1d188e4c5b7da549c4262c03d981e5e075403b881ec40f7005d2265e2134262f42d7c98c885100288912591ebcbf5d0200a12a10cdcba822646240d50e6c8e6e4737a1ce50dd80ddb06ef01bc80df20e0e071f0385c0e0a0e8e037884430992c041842328642412ec8552024c015a17b0c8fd60950866e445b011c5119c263404bb233e90a90091651a7040142fa27f40880e48e21eb6931cd103c058402328ec7108e28af6022e0303d51f64c56427881548093049525eeb22de80dd807416e79040142fa2106115ee08b602cb211c5160e08ce0607b3159760e891603760379a014d318198bcc0184623ca0183dab317495ba3c5a80308c4721fd498c83a0b0578743c28983fc73156879c12a216be4b6c25cd130e509a04c4e656f0f1e94bb1312d95ba3a7e98868ef707bda1e4195b814085fb0867687eb530fd984014085f5cc497a61dafb891dccbf611dff0f175fae8f2682002253d97864bd4260b2103011dc08ef023c012b8100e080e025503b990ba44c281fae8eff859b9307c897a44e2661083b6910f69266981612a295ba3b6a188e4adb247103b695d6e4c17434b0da664eb3f328643c4bca608a1d590ba43f5d24bb8ec7a604a3ded0ba44c0c1fae8fd6859bc977a56db2df481ac253d97c889371fd52f82d7cdec01842e4834580d1c0c47031404ef50d220d27034c035d80d7c0da6035081b180d983dc6036d212c50d200d1f25ce123a40b320bcf0c44816a50afc48e21eb686101f50d2e725f0d25f5930c4ef697ac0f17623ca1458277a8dae468b0369852e83ab70d398f2685d712b7223cc1d700ef00fba03de26e411aec8d7a468b034781b5c3e0b06df84ef41e3c8ba61fb0842c03f0c299c0a60053224fe1285094004bba478f32e243e652eb9188e1035439b239bd0e7286ec06ef01bc81bfe07050378c9f9a5d18235c93a20f1754ba112a1277a85161d5b836b97b983c9a0b9243c8247112e70895093bd49dc4aa68c398a429e9f4100117ce840d04d7026bc0ea2076e079f01010101e079965ba12e2114ce053203c4a1e71175d29fe96b0893725bf2311c0a2c05d4175a90fe87da48c8747454b51129f07364737a1bb01bbc0dff038287d74129cb357094d04d0026882ad828108d3f468b01a480d5268d208008be744ff92d09081a09ae04d781d440edc0f3e25aca267c09a205590a04234fd1a2c0d2706af29aaa5ab92b783c4c253d126e0a6702e912d19188e04fa4354a35591a2c068e1fd7034fc0da80dbe0258adaf4323523885d6c48ff0f4b357409f54a202570a24dc09a04b3843ae01de01f741b9049e03e0b82e901001965c840c253212a0d961448e2175b123fc77fc1001129ecb27440b0112008944a9e863b094f6586850e494bc4a9e1f05af9bd80308d1603470311c277a8d2706bb01ab80db4bdc60348012c51a3e4aa302a20157184f4054e04fdc9d5a57b83e6d95e69035439b21ce10dd806f0038601c680e820719032b0dcf108029e8c432f02a3c0a3205204290a1094833c150413764af04623923885d6c48ff1fad1403468b034fc1ab406b209fca1b791b7e868c068f0357c0d680d7a02ae218d4a015297095b2879045d7098921e44311e1e44a2f03eba907a28724a5e253212a7895a28eda54c6129fe541d2af852e84acc474fb29fc3acc502095908c4724e8cac68aba12a10a2441898277a8dae436c234580d1c0d8e03574a0382a0826ec9544140814ba12a1995380c4709dea1b610db2868e068f01ab81acc4478051781e3948a4864e255223a1d0de00725175b066cc7934197866bc5454a3ec1001129e84480225050086af329886afd29d8950c8c4709dea36b90db086d9468b01a381a3c0d5e03570359888f00a2f21dea914911f4064e0e9e82539159ea7fe2ae83a204a8ac8e782002253d11dc047889f12a1e5aa8040d50e6c8e6f4376037781bfe07055441040044a7a13380ab214084477011e0877a077555092d540206a87364737a1bb01bbc0dff0382c9f186b3a1ad11a2c068c06d701b78a19c1a857d7050160800894f466da29d80a780a7a03ae01de01f740957078f22eb8946084ce02688d538271087cc4617026ec947a93bd46d7234581a4e0d5e06b3814050a00c3bd431b10da85f3b2440219287e14633816d482c00bfa44a7236b911f40d1606b3c3bd8dc8235d91aee8d7a468b01a301a3c0dae06af836fc277a3d8d62c48407c930e063c22350ab60533814c00a6449fc250012850942a87d4478f2fddc3e6450e65084a6341d3e8eb65aad8759846b911e5188e062609dea36b90db08d160347035781b1c06ae24e8866741e4c85b5938f0eda43baa3bb95318d56e0f208f9b5fbb87d6846b850a093dc49f1223ca1e411f368bae92f10eda43baaa6324bc4a6341d3ec9780eb349e746d7234581abd0c76277a49e342aa018d6241c2f9d18f40bfa64bd2357d0d180d7784370d76435e234580d1c0dae09dec968887093bd831a8a63d140c84de115d0bae026ac3bf83372381d0e0c86ec037901d040e90110c91d505d42471149489f686bc866da19d80eca078107a701fb01ff407b64513126bd206a8e6f46ef01c1493660f2745d73358826802d7c7c16913e20f50b5f9357498b42f824ee09ded2699099c04d00793a2eba1dfc41e91b4c8da7436a234580d18068e0345035680d640dae1f058357c0d680d5609de83c9d175c2a1e03e8214c8931a07c05fb084edc7f7c150620ecbb1dee74134092d093b10be11767080105b27a930dae436c21b691a2c068e034801a580d420d1f519b3d3e6006151594630f7b84df0319c281429bd4ebc18d15654af5192de54720d388d3e468b01a401b5d25a60d148d1f468b01a400dcc06da91ed06e891ed068d7a9706a946aba34581a3c0dae921b051688670b3702d8028980c543d3e625e900302a2b138a129e8d3f0352c5738337217981a1eb94250d617d20be884f1021b237b91bde8dde0378038b80e640a1f461f0b8f823aa11d108b808ce0232baf5a49f050250da8bdc2299d040044a7a50251b4c8da7436a234580d18068e0345034fc0d4a0d46069d924a5123e049c0214812c591e088a78ae5040044a7a24fd106c047e0207212c50850f75e1a7e06b6416545860f230d3f4350a34580d1c06e6036c48f686d321b511a2c068e06d70373a47b42cdc0b490f3e0c6c43260be8861e92150dcf91ed0a9711e0c25f861d843686eba1bb90dd80dde06ff81c143eba90e20b63236e8b3a19ba0b9b23fa0c6cab2a9194a1f546d721b611a2c068e06d301a8646ccf6392114066545f3a32780c302fea0800840e4345234580d24069c42e512fa0cd5063402d23dce8254312a1831284b204bbc49f872321c950dd806f003a283a1c22190fba0b980629919548d544cf0267e468d234c4a7c2f99919e17ca1d7e077c0963094f43aa48cb83aa01788179e094f43b884b1a442229780ab40ab6245b2223c0e9c0752075d03afc0ecc0768076b017400ea88a67029903a7d0eb284d589ed48a7423b03a781dbc077903c101e101e1c48ac10d30eda83b8a14c00a640eee62488775a44d122910c78f55219b686717eb904014254211f01db68ba70777a135613fd10443d9522451b768dbf468b034780d1406d51eb7041ea444c2f9d0c8c8c179119053002994490a44532221eb741ed80f62fd720d148d1603608369a1be4253d19b68cbf243c217600bb2076503c082f7d90f28a260f6d25ca0f6d094f466db20ed0a740a76053b829e80eb80ebb03bc03eec1f8c0fce242e214480f628be764229218089348be7430c8186890842c7a17ce887a09fc226f883941ef1908c4852078f21ec5908a4854547490b083f0a2dbd463413400ab88d76435e234580d1c068a069d83618665c04a162cd84a0851307b1836d316390d20f52a0d8286c4468b01a400d1406ac12f889f7a3c8a14400a220512051302adc8fc6860803d901d500ee20f6707b781ee40eaa0f6e03b901e60892c8f5e641291fb878b414e409aa0ba72402a21b85442844202220375d1bb486ee4378adc700dd80ddb06ef01bc81bfe0e0e03a081d240e620e8e240501ed57deab69880550570058fa36190d1c06d4281305f44337290c0181e8cba063b910214870861e06ffa1c0533c286ec06ef019a0194c0e07038a81d141bec0720067d298d0873c253d8f348d1603608369817cc85f245a781788179e10087f210cfb23cb81d500b4847c523e9214e41ece0f6f03dc81d541edc077203cc01ed509aa0ba7854b0f1663cfa10f08f3c479a5997234581a3e9532035f01b040d2006da8b35086e03d9017d10cdc8f6707b781ee40eaa0f6e03b901e60892c8f5e63d0214e4174e2a21426a85ac11bae8dda437721bb01bb60dde071f01cf00e820716038283a3822180cfa465b898d019ac861130670f1663cea18f14d1c2f9d8b28863c50fb068a069f8ccba2ca42f9d0bc01c1917cd05e0031a05acc5f341001129ec6f1465711d850812088f022401128112c074e03a903ae80ecc0768076b02018080c095623bb82f9d19b68cde030c02fe98ec836be8ec60632032321b791b7e868c068f01ba80daa46b22378117c9099c04d0026883a7d0a7205d62309c633834621ff8633015c146ac1001129ec6fa423b023b811de0478023c83a780ef2078203c203c38100e471b426701340155c0eda429c8336d19bc45fa2394236ed0dbc8dbe468b01a300d1c06b606d70371c0d680d5605f3b1cb10bea06584293217588e6a886e2397877183b8b1cbd09ec1ae603baa1958f8c42f9d163e8c1e09f90be745fd230d80a4c196617ce8cdb4323218d00d000632030c02fe91b5c8d1606d30fce08bee2f7e17cec7140323218600c640bfa4870bf9c836f236f91b7e868c0347034780d680d3b06bd01b548b2c4593429c91ac80ab88a3b02eb02a580eea848a032b0678467b8094e4437095fc3b8cfd7117ce899e0a0421a850c30068e0bc601b622edc2dbe371c2ef94c3410050be88ada056d815b80ec207ee07ef81fc817fe45710f2305151ebd040044a7a336d19f64673423b023b811de0478074f03b780ef2077c03c101e101e1c080722fd11a380c8c8dbb436f236f91b7e8d16034601a381a3c06b606d701ad01a760d56036a8502d0c1046b2234c233f814760775429c11acc0be484ce02680174089ec3b6a0bcd1abe19b6855903410be685f3a336d8d308cfe05ed028ec8b268775429c817580cac46a0058fa307809f81dc610dc2a1e42fa27a30181e8cba030e0a66627b42f99383084d00557019401db48a4f03baa14e489223bba0c64063405f3a336d8d0a464a05f321a002334191a19b684ce0268015641db4853902eb117e08c9a8cdb436f236fd0d180d1e035a01b5417be8cfe8b3f45f2426702678133e04d0026882ab80ab2260a42002253d19b6888f022401128112c074e03a903ae80ecc0768076b02018080c0e9f429c817588942461323199193d1b0c868e036a036f84b662f7e19b6c644032321a0017be8da646d3a34580d180dae06bf459a85f3a36ed0dbc8d160346034d80d6c0dae06bf02fe915de0c7a02c622c7d1d5e8c37043745a585f3a336d0c640646436f236f91b7e868c0347034780d320d5f035a034981aac0d86036a82418140c0bdf43ab233f88c320b1f460f013f03aa421b810fcc5a603aca12280cad17f617ce8bda22fda18c80c8c86de46df270610d18068e0327019400c1a060e06af836180eb2bdcd058fa12280eac886e04a7312461e4d17e10d82ba771b0d45f31306234580d7c0aef4bed119a17cf3f5c42002253d111e074e03a903ae81d7e076603b403b58100c040604ab0256c17cec5da46d321b551a2c0d1e06d7036fcb054545c32342f9d19b68be64340033f80d04064646dda1b791b7c8dbf4370234580d18068e068f01a401a6c0dae034c81ad01a4c0d3b06c3035e81a5e055c624f018f017f485d022d803a7d120c0539026a913d80eb2851e42700307810fc2c7e8b5c843e0ea90be7458fa128509408c1e0242a24990a4828ea09c0147a1d3e8491029c81354487405291d6d0a3b227b0775867d21526007cf62c20042f9d17f48aef030c858c866da33f85f34f5d1ec2c1001129e88ee0477824fc76d436b90db48d1603480347dea841001106e041a0a01040142fa215a40ad80ada056d815b8181c0ebf03be01e881fbe07f205ff915c5144c3d9e1ade06e5065785299eeb84b182f084c0829c82e9c09aa0b5f22b42311c763807ea462b0f67947583f5d50c629162296236ed0dbc8dbf468b01a301a3c0dae06a3035e88a9a8bbb1fafa12280f9c8cdb4341058150c7c0f8e521d03eb914be7502190c05f14effa179812ee427f067d815148a6c453a4376037fc0e7c094e6281a31d811f44518444f04c082542381c0e6040f912ed0be7431e02fe90c641c184327019400f9c848a02a33f6783372191927f2063103df296180be285e6045d914608a068dff438021bb01bb6073003a28396c0b8ac50b3235066e4703a1c110e0c86ec06ed81bc81c9e073103a402d190b8a8bc6323504a8465302df9177605e402f8a25d90bcd03e620ec12a2080285f4420c2161808cc092e1eeb264240c3d01260b4912f20eea8541877b048a032b0ce39e66414c00a640eee51d6877584370a8851bae87714376037fc89cc07754537c4e582993a20824501958671cf31289a28937225611375492301923b068476076f01de40ef8078203c203c380efc84d5225e21606047512a180308476074f03b780ef2077c03c101e101e1c077e625f913090c6c05a443950ee6625e2145a25cc21b857a61dc633a834ee17ce99d10847a1ca82da10fe9206a87364737a1ce50dd80dde037901be40e0a06f10a144014825423a7812cc406483bb079243a803b681db6078a03c89019213c418d00bc0a35a134f08b20800894f42240112423642fe918ce09be2193449428110512051307ae869fa34581b7710ca0bacce3a0eca0781083d236990da886d6468b01a380d20068a035c035ec7adca6ca17ce8c7a050b8285817f489be0280a479827d417251d6cf7906a34a5d2137c26ec8817073a158e05380537014e48818079503c6a1e390f220f2e223103c9988b886f943760375c88b407924fcc016d6228416c07a7c886e151201e4952ed093688b2079242d8c2a682c4111501e2e917745afc06484dd9102c16be41d427f305d2755508867599054c3e3b04c587c9054c048f84c88200a17d109b409b7076f01e801e8c07a807ad110ed0bac078a4268110140ba41e92886e84ce026a910303c54235c8846078a6212c43185b3917682d819d285af8a42450c604a862078f5b80f48c1dd4259025dc8844422c0f350515031f0f378268440c822e043f408ea917705af30ff8200226ec09f4a3a3027e21039106c041a21dea1401145e84ea13f705b10aba3d6e8437022387ac41e9216bf0062152e04ea279b0ace879b04d5516706f94874440382d8810f9ec3c17d10df28df6437e21bb01bbc06f203a283a191ea500651c8c8725437601bc01c0e07450743850a02218401b456390f2866d41978093232eb19ad05f4456702b1c0cd88cda465d182684a7b0f6d098804b14350af5790d1c049c0346b349a1e92f53a1eac1da00f5407e405afbde3866da1af00da8ab1619b68d7606d32ac5831a21ca907c09768c3a0669846382f3c2d4c3299f1641519e6950efd159e1f5d4703a1c190dd806f203a081d22032c17d153e619ba137614720950c39743ef03f780fe0243846ffa1c010e0286ec06ed837781bae0e07070f81c541c5e074506f381c341bec04fe143c30e6d873a0471445d025d918ee063e0a4a87c68232818f83e3410050be88418445bc371820022f9d86bc89ae04d7813601e7e07aa03d6090e11bfe87004380a38190dd80ddb06ef01bc81bae0e070717838e80e8a0de70386837d80e890dee4bec17ca080285f4543c244301e5e8c4721b3011c586ce0418457d0122480a2084e521f0303d139c8519061d019589cec1194d00c12a1113c08ba04bb2caa01e76853002a211e8a1aba1da00f083df44a05055d07adc3dbe86928c4721a730d440fc08c560f650401575b216d60b1490e11c0c86f203a20be40fa2417d10cdc8bd70a02855d07fe214c9219290c6d192e064c067b03c380c040678121c309e01bfe87014376037780e440730039a837d821442a5b49fca24b81b768b8e468b0179817ac85f144c3960582002253d0890044a09fca1b790d180d5f031a8151050341001129ec30143bc8201c0954243849fca37fd0dbc86ec034601d140d280d5f045701dc50cdc8cfb031a8151019f48a07465b826ec3e32678684f042d45eb701ec8080284a84337290e11bfe87004380a1bb01bb60dde09fca375c1c0e0e1603a28379c0e940df606dda345885b288ba045b825d98054041844c38119020988b3f216d0133515740aa70c14b73f82f32feb8200a11c585a204184232ad6984a7b0705842250a615f404890427226e80c7d0752859442a60f6b04a8433730a9d16ce42a9453d814f814fc0a7f07bd222ec08ea86f9437d237d90dd80ddb06ef01ec91bae0e3a071301c047a7c887a19e381411141ca9c604dd018c44b4440630c8d101952502438a152aa425eb7412a10f6407ae4fa2290e111760dff438021c050dd80ddb06ef0381c0e8a0e0f06fb01c80221836980238a25d9132e08ce026608f7c2b441fd152123d6e1edd0401439b21ce50dd806f206ff81bc4129c84a64244a275832f024bc094c8b8e4c458dff84a7a263cb16412a10b1042722137a12d083821e520950896720e08f1fa11e03cb80f2a42604a142381d0e0a86ec06ef039180ddc0e6f0ec183c990b6aea8e849b0976129ec21c09630cbf0ec18fd05299238fc078b22dbc173c0be642f922eec4c3685e602990d3690cac1e3614bc0ac70537014e00f1c8f1643c6af4f984861d837e8340392012a3c9909d405b51d550a62c3c6412a109aa41a24259025dc84581d831efa014e48460422e210b8f7f82dac219828b4014828b011721134253d280a04b15ff8907b80a73087e08ea8df646ef01c04129c84a644973f2fa108a760c7be9086a0a9c05440ab9421707eb83fd9d5b422e8121e0bc71252225390ac25e0a0fd4090f04a7237fd0e00870143760376c1bbc0dd706f38383c1bec072c0ec183f9983f688ba05e384ed41f3c85320f690fe6445d02f1c130c854002b08157108ea854e07c7a4fe574e889ba83a907a4429c8243c129c87004380a376c1bbc0e0f06fb0760c0f4c85b5045d02f1c08ea8561130d41c1475381dc00f4207a903d22135461fe8b6f839b0dbb436f234580d180d5a06af827edee6c32fc0a7240de148b107180f34851622ef094f4a028e3f0173c2be32eeb04014254217d183448415044b81130089c076903b603b1909aa41a342da811c90df286fa46fb21bb01bb60dde039b01ca00e4841a442bc016550b448b0721ff40670be91d830ec90401425430625105c047a047b01e140f100efe426a8251d1bfe8702437601bc00e6c072519ab0760c3c0417d166c8110c05972407450d219b20950866e60aca2ed8176e05dc05dd01fb80ff80cef03fa213543b0607f842da814e40be88c8602bc0fd7d0912416720b5a1bb01c8c0e4f039f02cbd0b40861018ed040146eb81cc029b610620a2c1177445d81be930aa168620b810472a690dff438121bb00de00dd7039b01c95d51d04411f7c07e503f401f8109aa053920a7a16d43b061f8a828a04a646ffa1c090dd806f006eb81cd80e4a10357b81092e049781f5582688516028a81ec91ef487c542980e31409d413f9427d236ed137c0d162245040142fa30475160e05810ec181f898246041846eba1bc50dd806f2072301ce4181e9035203b05f4482e30331116e0610087504758200b04550dd80dd7020c2122415ee25a9129d0401472310140165c938b083104014254217d109aa40f642b602b680adc07ea607c016551c8c8724604aa1bb01bbc0ac7070381cc01bec047444bb21330092a171a0b6a1d831faf4072606b83fb80fea1d8307f3214e4522c243846ffa1bb0129e84a84703825d9130e04950253301a9280a38fc0258aaf8d197e6da6095086f946fb21bb01bbc0e07038095c2a0388760c81a407b543dcbf279e9f302e90b2405842065014e59a9422dc64d811d61fecc0be445b814e40c7c0f96428a811d549488df65f97a3778c1fc100580540418603b0dd78200a12a10be8866e604b2297848604095204ba16d40b2a861202bd100a8094c8dff4380a1bb01bbc0dd7037b0381c0e1c073006fb0106112ec904c423201454086c861e0607a279d0c98f2961feccd4a811b023a09508e464392a1bb00de00e07038115c2829cbb1b8200217d10cdc8c97032603fd90b6a4078420c815e880ea85955d9b810a80e4a8f874378100940e040fa7429ca9fda0150eb010a7244920800840e486f887fa0382760defa4a2cd1fdc9d8307fb2bf657e42bada1efc8516045da796880e861d45974ccd4337500b1f9d410011b768dbe468b01a380d140d5651af05f4422d011c516ac40510607a32e8806e19e142e2a2ddc4c35012c2fa410050df20e46023aa10902cac30980c24213a080284a846430375c1c0e0e16039301ca81cfe041844bb216680b0c046602f48cc6d2105009513b500a20cdc8561056302ae80a9425aa423aa33e916ac0b57065f0d0f84370f4f94e2c24b9f43c22d9d844e314137623a3804738c504dd84fa82002407d0c6c09bb02a084a650dbc841a2767040142da3e8182da3e23849b8ff1d0b9205cd802304a8423aac8e0bac500281edf002e0cdc8cfa465338878ce8068a9fd740089f05aa421ef74253d0f6407b907b701d541ece077203cc01ed175043fe64a02812c57fda3ff0452f014e014dc0f5f43d8215040a98055c4a640d7a97630bb090c6c8256206a8739437901bc43f302d6a1ee2327083d7214587be604a8548b0bfb50b6a08bb175aaebbd60229f984222815940ac0053806eba37690de286ec06ed81bc80df20e46039f01d040e620739067d8239d0994ea4e6ae83fb84a648501417cc85f24aba0feed665c292519a02fe8dfcd4253d179e3fae09633fb21fd501d540f5c877203cc3fb19fd50f67828b0fe287f1efd72129e84a904bb8cca5ee34f82d1a2c0da61eff8be683da21ee47aac1ed666d8369705f3217c96680bd414a668dbe86d3036ed9a0c10011b768dbe4baba34580d1c0402021e036b81b0c42aa665c2c7a08008be744d7026bc652e1e2608008be75fae226b8135e0f3f07a781ea80f583f690797ada7909f4886e0299014c00f388f3b42a33f7685d7355b826a86805153e0ba714f2044300ad08e3e439021bb01bbc0dd70703bb3d852f19d99fb3094f9e69094e9fa1afd5512fc3f461fac846c826a81459df24253967d02dfe0b6afc8a19b6a91619bc25cb8a8aa347d0d2006da3077094f466da1a000c8c86de46dfa1b812f18868c068f01a400d2806d506978ccc5fa1434b91a3c06d557c7291617cd3f3e08010f2e078bafcf0793411b17aaa236a0a2c3ab744370f4f878b4336d0d9c0dbb032322ef80cfc16ea0daa8d1e06df99d28200a12a108ea902d037ca10610dd804863f37058802da8f7d00a7233527e37051675690ac70392a55c1f6b431587be83f17516724300b580624d2ae2a7961fdc8f8742da81458a70421b8111c2a2146eba37690ddc86f143760376c1bbc06f206ff838380e820749039881c141d1c07391f7e2f4f97b0e0fee7dc704a843dc83dbc0f5cb69804bb212540be8853908860a1f10948a63f461d830e8171e85be19ad0a5e0252212281ebe8a5f03d8244300aa09112188eaf26099c1408469fa1a851a2c068e06dd81b607db08c472c17160b50fabed594d2894e8b05a4ef453603c5a080284a842fa2f8ac7c323e6d1f5ba15b015b4056e07eba16590b6a0e46439221bb01bbc0e070398037d828500475423a222e87c3625da0d42a585277b2fd9076381fe81fac07a503daa1f841dfe0fef05130fa3416be3e900faa0fa441e4c8a671f37a1a380d4206bc036a0253d19b6bdc60258a261c179e05f145dd81a080c7c055c43e4231dc152c054c107507d8826aa88182670134051023c9a14bc0b5f1f44a1341f444fa180a723c9a092aeb32126e0a6e029c01f617cf43e7e7c46a8f7072321c9161f486ec06ef3d929f05a34581aec3e6f434701a847aae094f4258a1530150c15720d1a06d87c1304014254217d10cdc882e023d023d808f80edf077d03c3c082404b503b921e01144c05b502bc0bad91c8c8e47439221c950dd80ddb06ef01bc00df0070e039b039d80e8a074c072d837d80e042ebe42e0a2eec178c0cfa5f16215900aca0abb023a245dc128e0ee7476da13400ca80cce05370303d7c6008d645af831fc287218131a1f1175063f0160813cc311a0ca861a2080284a8444b811300ec885b5175b240dc473410050be88b2f459722bdc15ec0582058310f38266013282e3417d10c0a078817ec8ff684a7a299c7c168d1606bb036ec0ab8864642a7054649dec1a281b5c13bd7bdd040142542225c089c076442da815e0292895120b430a671ecea986d2a3892b8277b0a6709dea36b91a2c0d7655a505cd7ba733750cdd1035439ca1bc80de21f987bdb151c7a7d077203aa81ec80f7207ae43cc03d9c0a2c3aa264e1068c1b4f33740cdd0a6e0f6104a843372177017740f0703fe012d819de07f442ea2ee285e784c88200a375c0dec8e9e7afea1f5495c332e84a7aa23c66dc2cdd0c5414494c7c34581b4c502608008be742b502b582c64253d0952ccda0b6a05787515091f02483da78200a2cb9165e85843f99040045f3a26b8135e0f2f451304f98354a35591aae8d160347034781a7ef5c20b2884a842fa2c28d15ec04b20607a24d8c9fc1001129e8da6436a234580d1c068a069f834ec2858103a7b1aa9c145130f63529a40dae436c234580d1c069c0350bd3f86eb837d80830845a08eb108a0cc90a2609debd3e858fa2c79107e085b081d0a267ac308ce21e90be75ebf82c7d163c861905a7bd7e8627aabe820022f9d0be4a9c112c22369917f4885b068b02b9898b436191b0e868e068f01b500d3cf5824be2f58a0ba87d524b4888bb152a8233c13fc3acc49d72152073ce863809d105b1062b3d3e9e9f85f285dd8986869fa1a851a2c068e034e01a342a3812866d98253e0ba8ea8a0834116617ce87ec083d24ee05fd41aa40d82cd321a2c068e0345054719a4c347d2f8c13443720bd3e52cb8d768dc82f4f91aeca3c34be33d3f45332972951d094f9b4f217244fcc36f61e9522ebc1d9c0f0603d403f1c1fee0ffb083d2d2d929a485390299014c00fa0b38e0fb304a843372e66079b48bb605db817701d9e0f0703d481fb80ff80ffe1e6f81e510a72094f5e8281f450a6414d21d06012c50800894f5d91017c5131e3a8b027e227dd4d3aa46244df8276c0d1c068d081d3ce803ed224bc0cac040142fa212280b808e5a472da397d0dd80ddb03790375c0e600736038001c700b8c8b8e4252212950c40056202180303d148c84e60831094f429805348741804b142a609a7513b43a8b13ef094f45338534874183b3509633a671d9e229780a680a670299014c03b06f28e1bfe870043760376c1c5e0e36354f3cc446ffa1c010dd80ddb07178e3511c6c6aa20948894e424a824b8544284441d662375d1bbe8a8e037601bc00e340719354f06ec038a8a1e833728ead09488ca606ffa3819482286ec0379019a01c5e0e3a03a281d10665e9112125e065e171f094f4254219b977d889ff0a648e31471f814050258a261c782ebc8b429f029f80ebc0ef603eaa13546e58892f19e3a11082fdc129a6e5c040142542f1d9105c047a047b023dc0f0a0788020803bbd0eec84d5025221c0148228ddb0386838d820cea4ce095084d51e200ed0c775a3c6007cba3e7d0fa4092f032f0de2c12ec88ba048782f1c475684a45241232981bfe8aba6f2b3bad1e2e8ecf83ec412a178a00fb6024501958789809765c6a21c150dd80dde06ff81bb9ca7417d1475a85fe1e22b71e845d02a38178e178549daaa8852116383a125e08ba054702438178e920a0b10088e1e1721005095085f442b602b681fae87ce42da816551c8c8725437601bc01c0e070247f305f443372f069192c0c9707fb21f711f4e93a942da89000092c04a646ffa38190dd806f2070381d1070484132582e33d81cc80f9783ca83b6c1e5c0791078f81d401e4c878e43c6af0250b100b9e45e782ef82f8c1e490b94065e032b0ed3878048bc7729104a85dfa8335d19acb36205630443112ec8745445d0245c0dd80e0e130d04a843a0a1d090dd80ddb07038383c12ec88ba769f094f5df48a188258c12a10cdc898705e78df0ddf1445dd0b6aeaaa71683b8b5b970ee8876863bad1dec01f081eec9f231eef05f44337213540a2c3bc94317018c00ff287d2445d81518776c0a0e54fea5364713412a1777a0f9747cfa19781176092f1bc5825d90a900bc70487a48283372eed853c80cfb067d2a7f5196e9f767682844402210a88511763acc46eba1bb01c1ca19e0be8866e464b0325c0c0407dc47d3ad88467b8092f19b0a9fd82c40ee4009aa088e1dcb8b05c773433d81eed051619ec0eadc7cfc3fd91f0e8fa7445d816d40a2c240008eb040142fa215b015b43b440f7d0795079701e440ea00f2643c721e351e2e85461dbfa16d40a2ced1a0f24865e032b0dcc811760516067d87a3076e806465db81dff866da1a00769a93b80be30be7466da19191b7686de46df234580d18068e067f01a280d8a0d9606d7036d81aac0d8602cc841c908008be75dab2307809c2058e457f040e8200227d9183e8ae602c481039085816a6122e4ed665805d7e17ce85f44318818c80a108bfa42723aca9d5a2d540fcc4ecdc7ebc3f7c0fe4ce460fb08f9f4497b36183fca3ad8380b33084a7a5348741804b15d913354828b022398b5c1001129e8be745cb8ec880be284c504c78ea2c745a2462427e227dd093c868e041f01a340d3406d84a973b2019b705393e91068003410cd6c221e191a5f22165a0be8a430081a85ac053ca8dff4381238193a7a86ec037801bc80e8a072503a2044300b2c866c430a988a8272884e8200a17d11bae073603a281061181e910c048b013940ca8084e46f3a1bd51bb606f003a103979867c12a175988976457b8381d0dd8eb260be8888e0443011143f30bacc46eba37690ddc86f1422e015200dd80ddb06ef01bc81c8c073e03a081d241bfc0731074701ce42218103515e5214e014dc09361d49a64fc194c05e415ca8c0f8200a4044254430b8607c1005095086f90723011d50b2a845c045b01610808c10051bae0730020c224b85c7c17d157a01fd014902f8282dabab482542e9ad20f4eaa822ee94284703a1c150dd80dde072301bb81cdeea8e0df28df64376037781bae07360392040d4c49c22ec5d6a85b51d44040d5285007364884047582bc016d4178e05a14473a16510b582cda0be88c861084a1950181ea4854c9fa16d431d4e8b06ab4c4e0206abf661c0e87054376037781c8c0e6f66ad056402b3050a109a8070546ef01bb81cde1f98081a8bf6507c434580d1c0dae50010401464302f5c08e284650234010610b6c8afa109d103559b2239bd121e7b4e080285f4441781368136c09b7026e03a9c0ee007a107ab03d6c104c060006030e8a914bc0ac702b20158029a43a4c03cd255587440078a45378f3a84a7a12a113fe3a0c0258a261c7456078a453701e79123e054c1d168127911f43a3304bb2381d0dd807120282a18c40c8c8dbb51e1af589cf3a11701c4e86f003848e7a04c3434ed0d1c918a126ee88a73bc0f3a429905348743c89371d1001e6916de28c651eb09bb1c6284fc84a7a1e292aac079a428b0e830096289871d0a2e844a14412a1741209764703a1bb00e2431a6445db9c6869fa34581b76bd7e0950866e42590152008b839e74389238991c4e86ec06ed81bc00dfc0e3a039801d141c7e0709074b8443073cc0568449b0e7a0130cb9ea4653016f819f48cb706870b8e83372e725b9942f1dce341459ce2c19b90cbc052c42af0154419f48ca61b9939c583372e7100f148a670aab053480f34865602a3014810e348e36471ba1bb01bb60dde03a281d081d2c110c066b232dc19f4b8870d3987a6822e050486430e6e009140656029121c691c6c86ec06ed81d141cf407426c8339a3424a8e6d10944e69e0950848a1cd4a1bb01c0e09764547028fd1c6c8ddb038039a886ff822384a7415883eba8a3f54820e07826a8e67c091406563e37066e465b8e6690dd807455ca10dff044704a684bb8dc6114bc05340533814c80a600b6f730f335247f10abe0faea1c110e0a8ddb06ef038ec0e308f9a0950866e5c5f2e31471f8397345db017701d9e0f0703d481fb80f2887d1432b0122809aa05c0472d2e54872dce5c50ee0e2460950b96944b701e140f1007764777a7c8c76dce58472c8b8fb43f40e5887cd43cb80f1a865672bf0fbe1c7d87918254219b9729a8a7b053f01d781e3e8f9a4245013540a42871a471b21bb01bb60dd703800a8844a74e3ec0f2a075003c6a1e39723c848c0200210050950865e1a1c82e790b10392a437601d0419ac8cd7455f82b18159c110c59b105e5c1d1c89764fe9a377809d206ee04fb2106109bc084f724304004200a375c61f6841842748213c13ec84de09fca1039478636ee080284a842fa219b90cbc343905cf21620690286ec070381c880e60074503a60c3ed12ec910c02748154009320cd644fb21d0913740ddb071b02919151e0cfa42f50343d5826b8c80b9138c40da304a842fa219b971ca8605064b0325c0c9a076c05ff018081f4e87dc59ee01228700486ec0703838e812ec8550024a0a5a9c610e3891fbece466e5c04a85c6603ed81f2e848a026a8e3510dd80dff0252290e1092a10105443066e46eb81d146ee4aa2114e322a3c323467860be8b8c942ff371e832f37fd8311010d416b42c3e1aac868e06df13f99c18819584b4487ce706937ea1c5a0e244714c078e43ea81f701d6e0f97432b37828200a12a108f408f6047b81dd91db68ee742a3019580a428e3646ed81c00f8f412a10cdcb8911c4f229ec0a7c0a7e19e70f1f8200a12a10be8b89042b601d840f9c8791432b012286ed08e5a59be0e5b99c5078a9c2503cb80f2a0750078ba1e350cac0546032f3886831cb73f9b9c0dcc871008acf066b254383a0c1005095085f45c2b8e1850dd8071a03a08335919ae8abf056701a242218b2da0bcb87a301d1c89764fe9a37780c3c06ee0607a13900c200a464282a123013fc89df083104a8470381d1412ec910c02a8033591d0c8dde0390384b82542dcf10e828e864376037781c0e07450390025d922180550028b056882fa219b9706c8c96064b819340ed80bfe030103e9d1f0eb3dc02a3012280a42b802471b21bb01bb607006feb38305c1881958194c07d26f4b06560eb5372e032f0e08c1eec87d20cf08cf706feab7a003760dd8d0e820ace19ad04014254217d16ffa85fe030081f0967b8048a02a30e0090dd80dd707038dfd512ec870042a8012501bb62c0f471b013a4148c89ba04e3827d908308d56421901a38582686d45b090c8606ff81cf00e8237bf4b3133dc0cf08dfd50dd80741066b22b18125edeea080284a846eb8381c1c74333044bb215400928052e52cab7a68200a12a10be8866e45db017701d9e0f0703d481fb80ff80ffe03ca21f450fb487c1432b01518091405c0472d2396d1cbe86ec06ed81bc81bae0e3a039b01d080e380a4642720271c181e8418465d8125809e4d5da14f6053e053f0cf3c78fc12a10948894e424a04040a47c100533c233dc0253296546f5286ec03a083359157e0ace088625e5c1d1c852e46ef0217d1e1410051bae30fb442f84189bcf2de813eba870552d2a8bc9440a4e3dbb5412a10cbc092f12280de2c12ec855011f72de490dd80e2f028c296086ff81cf00e82259519758de29158c19b265b4a2f20802b2eb02a80b2100cd8841845670217d1d9412a11eee8f9742a3012286ee486ec06ff81c680a428519438c237780e0a09764faea59282542381c1c5e09764fae81464092a23a50a43286c0c8525918200a17d10adc07ce424505c182542678467b8374f43a0a3a190dd80dde0703838bc1c7407450390025d922180550024a015a114b485460a3104a8466ba335965b40abf05630443112ec97970747212501bbc04a4452d21c60091414620cdc910c0c0a0cfa866b2335d2218a95c206b0e1f4388a1bb00de00741074799db8389238990dd80ddb494d04a8425c37288254219b914fc0fbe6e4d076903b6337187cd21f550cac065e04978122809aa139d094905f44300b3b3839ca43150de406f1544314d26e1f04014254211e80f008ee7477f214e40a2ca4a219b6b6f7434701a341aac06d8027e227dd6df0064646dda1b791b7e8d160346034781a7e06b906a3035e80bc40cde02a2a6608a408be786df2f9482002253d17ce84d604d7026bc09b20ea6076f83cfc0f440f4e07a781ea80f58040405f7827d90d5286aa46ab2355d0d588d16034601a381a3c0690069f81ad01afc06d406df01b480d8806465b540db200f128a6702e68db2d0952cd4e129e8cdb5b5e04b184a7a24dc0a7236b80258a13546d7a8532029801e71475a3cee19b6b6ba034005f184a7a263d2314253d095236af42e503d1d67b0079c429901204d734daa41e8e99d5057781639169ebfae0b102e7a0a6805ce02e601e251e8eb6a1122c87a582bc0a0100c6a1e6608008be75b48a26b8135e357413ed08be50cf0d3f4350a34580d1c0dbb036c355f9a598da3114bc05391a5b2a5d9adb817406c36b68345d781ea01f8e0fdb07fdb5ab9b3ea14e80f400fbb07e303f39aaec12a10be8866e5a96214c80a60365a45db817700f5207ee03fe03ff80fa287da432f024bc171c87304398a39990dd80ddb0379037fc0e820e6e038f05231159e0abe066b2a7e50a5c86554881040142fa232186c80882f04db013700f420f5607ad81800180c0f3a43cf2d8340cbc092f052da38e91c7686ec06ed81cf00e820746062daa008254219b96c5e35b4429f029f81f3487d559e3a1978125e0e3a4376037fc0e82148c45679ae782fa219b90c0a0c96064b833d80ed8060207d3a1f716c1a33dc0497852310e048e06437801bc81cf607444b3d34b61b080d8486c2835b447e70d83879741e806c1c1e2a0a74360e1e3f0fc603ca2299da96412a10cdcb5fa45d782edc0bb80ecf03d483f180ff80ffe1a96214c00fb4865e049782e390e60b5c00e6305f443372d79d0c0c0c96064b819300c9a0cf603b603f381ff633dc1a96214c80a600fa743ee224bd9f1c10050be8b5d144db013701d4e07a003d081ea01eac352c4299014c01e74879e432f024bc14b68e3b46ed81c103eba8eb60950866e5ad5a14e80a7c0a7e03af03f1c0fca352c429801f550cbc092f19e3a38e91c7686ec06ed837fc0e820dda07370523c206a172c094d077a07830a56da964d6ad1f760fdb07ef8d4b114ce053202980ce443c8cd4f56b2c8ece07fb841e91b4c86d44a69234580d1c05320298036b81aac0d8603e821f656ab60fe7458fad5b858f4d5746a58853202980d5bd6ae8358e19b8a62682fa21da40bfc060107db21f490cac048a032f024bc6760b3dc05470129147788dff4703226e80dd806f204fb238e80e8804e9066b22afc2974336d1aac868e036a036f92e5ccde1ab3c100117ce90aa430c810b817f48c1e13ed0cdb43232d5851b5c8d1606d316599aaf81fd5aaf4d4159a0c3b199ca43aec0fc8d52a6aa0148f150f240d50e6c8e6f4376037781bfe07050faeb3308378a4e2950141354111c138843162a1e931303efd6a821b9046bb21af11a2c068e0345334e8299014c00f98b38e0fa934b61a99a3c7914ce1b9046bb21af11a2c068e034533499a962299c0a64079503a801e350cacd4aa29a4261b17cd350346d321b510daa94d24a1c834580d1c0d1e0299014c01e2e8dae06ab036fc0f1a878e42a30197818ee350503c92d0216846874143a12245c0dd80ddb039b038d8206a0a4644dd0139013ec84e936810be759b633ba85f3217c9177605e6130da14c80a6034da03c6a1e390f24865e19a0236f927da094f46dda36f91a2c068e069f836180962a979058fa261c1e4c8ade1a7022a38122e04d4045d0170950f4261a095089765a1c8cb6868e429200b8504014254214c80a60078d43c7219786810874143a123a1d0dd80ddb03780375c1c0e0730039b0396c0e4a10351a5e81709122e048c04bb2c3ed0830885f604b040142fa22bd815ee0c0f420c22c38d4743c9d20f48a6729a5097719b2a297814ce053202980a56c0ba033971a0281e390f1a878a03ca83c7c1e5c079103ca01d41a4ec1cd80e8a1035224704014254217d10cbc06561a118d0e468e4348143760381c1c2c070e039101cc00e8a30fb5a23225d9103c0550024c8d0240b9084cd431102c3d08d413d20950871a03a08335919ae8abf056302b3865b417970523225d913741fd3427489f68200a12a10be8848c1a2321bb00e240741066b2335d157e0ac6056701a242218b2da0bcb87a300e8c8e8e4747a25d91bb60dde0378012643fa68e17037701c4414b4861e020c228f8181e89df02190184013fc04cd4282817981e2e94c90be5040142542375c1c0e0e1603a28c3ed08308976424c010c80aa03409099b0401425422b3c0ac40cd643a0a1d090dd80ddb06eb8381c0e6030fb471b025d909d204990264827d90b9089ba021aac338200a12a16810874143a121bb01bb60dd7070381cc00e6c0745187da38d812ec9035027481540093209f644dd0d0240b90ae4f42c201589619cb9443374335919ae868944f304a843372cfd9176c0bb702ee01f690fa2865e049782e390cac048a0398297f82e0417d10cdcb3d6430281818192c0c9703260193419ec076c07d3a1f7167b8cf9a0e008ddb1cb733d9049783fb9091404a446ffa4e750dd8058403980b8f856787d752eb8335a67842f9e3e902624543d04a843372ce28678a8a7b029f029f80faa8f9a432b012280a42871a4376038e80cbc092f14b50be759dc8ce3157c68da6436aacdb01a2c0d1e06d7036fc52062fea0be88c0703b4817f80c020fb643e921958091404a8464301978125e24500252237fd0e048e06437601bc00de40e070717838e8581e8e7b03a2025d909d20cd75954227d918b68ac6477b0d56434701b515f1c98981f3cb38e1f5f076107d721f39125e2450475b337119b9b36f8200a12a10be884da026e03a9c0f42079e479d2195809140522438d238d90dd80ddb070381c019a8c36fd1a3c06d5301b0cf7033e2c1787d727c8c3e743add3e461d6a4c4c0f9e4f918faf85f3a1b510daa868e068f036181b7ea53a29a4af8e206a888e216f065e65b52a2142210375d482606ec06ff84a4854b015504afecd023eba90c250d096460b6a057850990bcf0be30977665b2430206b1f5d04bb21250252435581b0c04fc44fba97d4200410011a760d560250a128109f889f7441f23a885f329618323412a112ee05e104bb217c5092a0552046701798266c25dd87cc33690cd88cb70b42197284c705f2924a040182a88cfa88908400866dac3e5188e0cdf195381e900fe80ec6077f01fd40fc00f4707f70bfa866300fe643da2299d937c1548154e06410b5d07b442542299c5ab02cf60a8e055580ba014d207bf2145811762f8007d7a29b80cbc32c0196d025d909320550197b21bb01c5e0e3a03a282969221805185222215181d0c856846ef072082fa232180e24073c03a08cbac19ac8ac60bcb87f4d0c3ccaae0be8866e464301844194c0c5b430f030ec3fa68e3b438f2376c0de407460733033e90bd417220be8866e46430381d0e088705438321bb01bb60dde037901cf00e820e3b038c01d2022180cd6432b01844194c0518062da33e90c3c05510a5905f4464302b3c157c14284703a1c110e0a86ec06ed837780e780741071d81c6019ac865603088146018b6861e0a590c5b461301840284429b98884100117ceb28c426b026b8135e0ea6076f83cfc0f440f4f03d501eb0652a07a54cea83cbd14ce13ea0b6a0b9f02bc040d50e7286f2037887e605d74c4e25fd405d00254217d164d08a5e0533814c41edc075503b9018b018b407b043d901ee41ede079807b38303d0e6c8e6e4737a1ce10dd80ddb06ef01bc188bc760c3dacb3d82a3814d2339d06f94a12a1bb00e4c2cda080284a842fa219b9190c062c062d0c8c80f6407b907b781e601ece077203aa83db8181e87364737a1ce50dd80dde037901be41c8c0e4f039f01c141c9c06f104bb250a03f30323a42da815e06470059542c081610166c0418445b850750b428d0718ed07b549db99ce8200a145808ea8474445b0119020c4b56059ec151c0a6905558339c31e2191381fe00ec8078062e704a842fa219b90b6a3214190aa2ed8177407a903f701ff01ffc07c14607a15e0117607364a8785a198fe31cd8200a12a10be884160417011e811ec047c03c281e20181e8578039b239b90dd80ddb072d01cc45d7c85c145dd819980be285e6171d04014254217d108280415044b81130089a076903b60207c1d5c8c0f428b01cd90dd806f9038601c4811ce943158d3215900c7204e8432b1e8c8254217d10cdc8a7b053f81e841f7c07e503f403de90fc48c0f428b022ec0e6c86ec038901411141c89ba031893f08200a17d162e685b518e28c58d0ad80ada634104014254217d1110c0445059382c9863403189426d026dc1eac079a428b022ec634c8712471321c510dd80ddb03790381c0e4c06fa0394850a012ec88e7446782cd98ca41411281a8540055d018c45e32191a080285f4456d815b80f7c88bb02542be001f5c865e18ca2b078727c16890c62064646dda36fd1a2c0d1e02a2835e85e388a960ab904014254217d10cdc841846ed21bb90de28ddb06ef01bc80e620705039c825d962ea8c97032601715132c2e3e0be8a7f4181f05f447eb83fd80ff207a618b1a303d21e27e620b6a0595472321c910dd80dde0703837d8bb74c438625085b518ae214540a2c063e0f75315a57c031468200a12a10be8a7f40607a1cd91cde8739589c21bb01bbc06f202c8015e80df20e46038281bc449389048083104a842fa219b9192c0c97032683e1d0fb88a6e161801be40e82117745678cd68200a1cd91cde87394376037780de406f9072301c140de205954a140161008ea88b7083104a842fa269cc1fec07f90607abe000e6c8e6e4737a1ce10fb086ec06ed837780de00a6e03a0838ec0e0a0e8e038c825d922180550024ca4448200a17d109b409b604db81e695f00051603cf229b861f686ec037c81c4861fc1d830f4d08bb08bba15882824ba082544bf882544c0a114bc0ac702b2015940ac030874437032fc0a700a6e02e80c3381e5e07b443dc01ee41ede079807b381dc80eaa1f9842228375d0de286ec0379037e81c8c0e5a03a081ce4091a2ffa186a0b7457f6c17d1160e05910607a1950276419a608008be7466dac2d517ee0c8f0324019281f4c8fb7423f0150814768d67435a234580d18068a069b01ad81a7406aa06bb87e685706157260dc14d216ac0b3d8615207ea03fa03b181dfc0fee15e48be547d7c2218088a30a418512be01820cbe003ed4c224fcc410050be8af80162b23eb860860eef03ee01e781d6e05b502bc010611bae86f1437601bc81c8c0749039c81651160e0c0f432a0b061084c16040b68be9a610a8b9f60f707f607a38bfa814dc07b447d7ab56059ec151c0a692f80865f8c10060de0f6e03d903cbc5ff4079807b381dc80eaa302d5fdb3052420022f9d135c09af026c817e80a700a6e03ce23ced0a84216a46b3a1ad11a2c068c035b0371c0d540d7706d3813e50ab8854d0b02832bc17cc893a0a512d58167b0547029a4304b45370be007d74be0060823042053703bbc0f3c0eb71816ac5685370fb6853707da853707d585f3a336d17ee0c8f0324019281dae0f0f07ad03f3c0fe207fe029c029b80f708fa647dba7f880ff4aeb642bc016d42a4a88b7209d2f4e429887f8d810412600b082afc42cb22bd947dc17400cdcafce07978c05919ee067c160babfe8332a686e1ece300f580881fd00fc0bfb21edc07b25d9307b207b70c0151eb607a457c88bad80f4c9d8357fd19b397fe23fb95f20affa0743a1bc00e4a2eb60d398ff697fd0bfbc3da436991b4e86d5468b01a301a3c06ea06df858140a8a176d38352bd0175b069cc3dacbb243da458142f8c17385d5e8da6468b058142f180dae0b482984872321c910dd80dde0703837d812ec9428519d2fad575b216d41c8c87244376037781c0e0df60a14011d5116e549608008be757d621358135c09af075303b7c1e7e07a207a781ea80f580f4757da221b85f5e86d443470355809f4abd0175b8bad80f4a8c87431504f946ab21a380da82bca15e80bad834e61e965ab02cf60a8e053485f0085ce5d7304a846eba37690ddc86ec06ed837781c8c0e560382839380b28897642bc017a4119e059a16b72f580323231ec0c7899de5f1819ba0be8866e464b0325c66bc39190e4a86ec037801d141d0e110c033623369196e60a60b28aee40b83040044a7abd6d1a2c069c06a701aa41ace0d7606dd81b840dd22f5f49dea18a01b5e86d94346034780d740d6615f0012790920040e57b18bd9112feaf8a0bc4af860ca2854504df8ae4c2ae4336d4d480646466f267786d704ef42c16840046df21a381aac09f74cda2276809d824904270840e8254219b90ba02ecb17668bb3d14ce2cf60a8e0bb455e042eae429f029f80ebc0ef603d083ef80faa865e178b87e605e548e46579421bb00d38869e471d034581a3c052c46d70355c09d213bd13ef2eb60ff407e2872321c950dd806f0071d03a1c14b48cd7424701958093c847e1f350dae09de8582d1b7ea57f221d0dd746ed21bb01bb60741071d8335d14b4864e032b012381f34847e02a1012790d388d3a468b01a300d6406b457c904a842fa219b9176c0bb702ee02ee81d9e0f0703d481fb80ff80ffe025b033bc0fb4865e1771a7e611bae8dda4378a1bb01bb606f203a081cc40e720cd742e2a1950c3ac7fa0190c07f842da8bad90af00e464723a1bb01bb60e0703940396c1cfc05a142d0264782ee631da0fe807e05d5d0f6e03d92eae879f83d3d75743f3c0ffcbaba0f720f6f5d8d0c665385079807b381dc80eaaaf2a0f6a879807b38af4175b410050950847a023e2922828a9a0183150b3dd51bc16d150fc16d4ad5416d40af008bb0597a41392a1c391a0b9caf8e0950866e57260ba191dae0f0f07ad01fc41ffe07f647dba5ac03f30065e0c8c8af405a149fc003a0a3a190dd80dde0703838bc1c7407450390025d92850110c0fe9a12645c9e8a5a42f50146119f48a8f02b421454f104ba010f542e4345338f6f8703838e91d4c10050be89fd0173921358136c04dc075381dc00f3c865e16ab83ce914ccb90e5cdc2e6b47530b9b03aac1e881ece8a675c8716b015e80b9905c868a67053301dc96c1c12a10cdc8edf079da3d1d0cbc1f98168527f000e8286ec0703838e80e8a09764a14012643fa6ae4f42f5033ec67d4b1193f96850c582704a842fa219b9192c0c97032681db00f102c320fb90401425422f5c5aa62d6216158b8ad08f4047c03c283bf90eec8eef5490019580cbc05c142e02335d0af00742467d8376c0e681796080284a856c1ab3d82a3814d2067d817880be285e61704a1da40fea87d247db219580cbc0cd743a0a3a1d0dd806f006eb8381c1c7407250fcc025d9590e84990fe9a2bdc55f88435083116b00fe80af4052402dff56fea197851f68faf475bac5883ad0b1cc7cf412a10cdc8656066ba1d050e848e8643760376c1bbc0e07038701c541c740730073f81d141c6c072806fb033e95bc40faf475b8b17512ec8af730a3040142542b6b50aa20897022601134089c041107632b1555b78adc916e50b741160e2cc342daaa3582fa23218181e8642457b016d153541454286c17d1187e0a560607a13d115ec05151661a16d40b4488e7430a01588290417d10a5c8b8e461f8303d09e88af6028a8b30d0b6a05a142d12239d0b78061457cf04a84fe00b6a01f3c9f985a2504014254217d10cdc8656066ba1d050e8486ec06ed8381c1c2c070e071d038d80e740976424c87f4d5b082afc421a8188808308c0f427a22bec091804e602e121859148c8d0702b10b1550a1813360bcc583e09508f5f43d823dbc0eaa0656032f07f0019ae975f03a0a3a190dd80dde0703838e80e8a074c0390025d922181fd356b422a3c0ad08515031f0f5e82fa219b919f485ea0687a30fd605410050be889b6026e03a9c0ee00f56079d21e790cbcb55e312a51fe3f800656029627c6866bc10050be8851a023f015085a8889b6026e03a9c0ee00f5603cf219783f802ad00a5904a8568f83ebd0f6887ea076303bf80fea065e167b07f403f8005e20a8e053480be285e61688812a10be88cd7433621950158c0ace056784431181e99720bcb81d1912ec8ddb024c87f4d0e6206220b9104a8567d01ec11ede077203aa83d9c0cbc2c840fe80af403f301fc0168521d050dd80e070717838e812ec85182eb504a842fa2335d0cd8865408862303d32e407464583825d91bb60596424c81cc416f42e3e19f605e21677a54710d148d1f468b01a401b7606da09de960b8200a12a129a405f142f30b38859b088f6023e01e141dde865e166d0b8e8200a17d115b4056e07ef83eb90cbc05c543982ab38398c10050950aca5444b811300ed2081f075ba7f4052402bd0032f0b3090dd806f903a0819b1159c0acf0473a16d434e61d920be8866e45eb838bc1c74074503a60146019f4910c02a8819b11a1e9f64452d21d09187e0ddb0607a37ec0e680654057b012340b8285c245c3817950b6a1652095085f45639a17f81f6c865e164207e60592c86ec0703838bc1c740976428c2c2c838601c481c8c0741033622b18159c2c8742bc02bdc0ff284e80806a5559282e4ef6165e85b50ff407f982542375d1bb486ee46efa1bb01bb60dde037801d041c760705038c819b112ec8518055f975a8fe80af402d602c5a163521bb00e820cd74fcc2c508254219b91c0e0e2f071d01d1412ec8518067d26145154e0af70bad07e60165e85b558ad065e147da7e60203a1fe80fb10cd743a0a1bb00e8a110c508505f4432a0a3ec181e8b070faba16590de40b7a073305c58254217d10cbc1fbb0fe5a1bb00e820cd7433621950221899720607a1d1912ec8b0706ed812640e6217225832291a19ae874143760381c1c74097642a8175a8200a12a10be88ada02b701d841df607ce47d7219580cbc0cd743a0a1bb01c0e073004bb212645c7c123020c431b8c0a417d1180e060403b4abe682542381c1c2c04cd12ed04a84703838e812ec85500a5d04a842fa21ed11ede077207b701d541ece0f5f43d827d50308e065e032b0303d3f800cd743a0a1d090dd80ddb0703838581c741fcb471b025d93f7684990fe9a61450a18048c0273013350ac4291a0f0aa6c60bc26876145e28ee0bc42f9a0a8a0c871a0d040044a7a336d12f6047e04bd023ec42de05f142ae210390d0aad2e16be58221db48a674933088e1e2d0e464392a1bb00de007450743a91a8b581f98954a0ab450c5406280313031580fec076207df81fa40fea07a407f381f801e8e077e09dea36b91b5e86d8436ca1b691a2c068c0347034780d200d27034b01a600d3806a206a701aa41abc0d6706bb036980dc206e9069b835b80d7406c006cb81b900d5c06c606b30347c57222a990f250c6f0d0905b211b504f94a8b051c82002299c56f28538053703e791f5eab801543a11f80a84049e42ae21240493e040e44df84f9848f81530093c855c451b023fc257c149a129e8cdb55b78aa1d5666898e02630157116be06820be3094f42548ad6556ba054502002336d0ab8ab3643428ad3c0800849e42602215c081ca49f041d84f984a7a25ec094285ec566d2b3655aaa17b0566a582208008cdb42a2815710d0a2b47447d811f842de040e4683276bc0c6a09c609f30400424f2128509808b9705ed874d8190e0d064e95818f80ca289fb054f274dc0a4822fd115f0b5f2c1f094f42f7160682002253d550e89870a6c07d5056222b13454b015500a9804c407d7a12790940865e158d8ac743a6c05f142f00436957cc19140bdc341a0c9c0651451b8335d09f28741427481bb0fca4ab480c8817c60802894f42f30263c098a05e802ae21279195e0a8607cf228b8090a8656121c810641f5e8418432f0217808600cd742e42622c3a0c1005129e84a842fa2336d0be28bbb149007f4055a4855402a70131013f6049e467d81a000bc008fa050303f990b320f7e42d4a22ec0b00884f020c221180b8486540607a65c83eae89764a1401bc80a90070a130d2ac419b72ac9553b0e3a471da1bb01bb6074103a3112582d223a283dc01d501e5e2ac30f6905f04341055c82d88313c0b9a2a9803b8aabd955d21f583d883d9855128dae46d7a1b6153828d16034601a380d3806be0360836981a6e06a105f322ef80800894f554f212a40bc2097b0b04224f90a62092642010216c15de1636277c253e0f640f6f078b21e600a728c160fd80fe7483d24ee10fac2678133e2a87079781ee0129e87b103db01d500ee2151903da23d990fac18a00c4c0c5603fb01d881e8e077e510105f44337218140c0c0c8e064b0325c1dac0f0e03c401eb01f9c07f007fd8a8f054d8aa6507f7231583dcc2d9951b4a94016bea9a60b02165254a80f2e552e0a98519ae874143760375cfcc43fb90b9a07b94533853492f8428983dcc12a117ae0b0f02e2a2e3d132c2f5a08d0969219ae874143760375d510c2f9d09a00ab6055b850211e5c8d3f4350a22381a2c068e07f721ee50d520dbb036c016c44d4204fc4a400646852f0159551a412812c1004c509630a26524d058102bc0594829c819a51e5c874143dca13400dd80a2606eb8a8a50b62a88a29a42a230fcc03fb90b9a97c251d2674a18ac1f981fdd21eb08031f5d53af0581165d05f4550922b3c3eba8e074382a1c190dd80dde037901d041cdea72a53c8110c14e88a76c0be88dff03a08a75d19b48705438321954194e0dde0379039bd1e3c1bb9253aa7462218a7e219b4975c3ebb04a644a721254125c904e539217d20cdc866c466d232dc194e33ea486016b014f2a37fd1c0c9d3d437601bc80e8a07440886019b1196e0cba2d0b240508030745474721d210dd80dde0379037fc0ddc070653af06ec070381cd853880401425421299129c84880487151082fa2375d0de286ec037901d040e72293919b5066c466d232e91fb489e0200c22383da438190de4a4ee536665121b5c86d8468b01a381b4c06a12ed3078503bb266011bfe8e06437601bc80e6ca4ee185e2f9e0a6a15724fe81fe60f688f6e07b781ee41ece298e5103040045f3a26b809b0040421bb04890487958082002253d17ce88170206023b811de0bfa449fa5d646d7419b9159e0abe0faea1c110e0c8ddb037901d340e90647e0c6a5882175c3c5a175c3a7e175c3b6a08e8847544670119498e42eb83c5418c8193e341a17ce8cdb432321a000c64067e05f322fe90da8861803472977831a05da832343738663417580ba81e4a174e05d20f25040044a7a336d0d0005e2032321b791b7c978c434601a38098a0699069d83618127c8b1f441f84858337238e80e8a12fa14b510fe1d1d0401425421058105c047a047b023dc12dc096f03c281e20082005d052990b1f460b8646949203b6d526404d50252237fd0e008e0643760376c0de407360386838d8526e292903bb217d13a7a8ca7032aa3c783b92419c0a640776432b0522826a812910e008ddb071b01dc90a64077642a328f8852fa923845d813552524534947cca440aaec299c3b949044777c2dfd0af01e021cb48e5b43760376c0e8a07420886019b119b4865451f70da6436aa34581a3c0dae06df960b86d321b511a2c068e06d70361884ac54550d148d1f468b01a401b769f4a0dd81c6a17ce8cdb432321864163c868006c324ec45f3417d13fa0622a4bc42f9a0cac1486160c0466207307a007a301e990f5028eb49dea1b610d1c28d2435094088ec1a6768a044100117ce8dbb46df234580d1c068a06d7035581b0c25f104fba9b7c17f489db061b810390ae2406e4746103a3b0a191a0c8c9c84167705e4130d13bd46d7234581b4c69ce119e11d20800894f4c2a074d911b69f53045313ba859b8174450e88c47062b018a80c5006261459013554564381d0e0a87064376037780de40741073781d2143e4a1dd43c417d10c08078503f203f781fee9fd25148840142542105808f408f6029c88f402524a22c5142053944e9094f45f3a336d0f400f4603d402fe91b5c86d8468b01a381aec0d9f06d301a84173c0be642f9217880962868204c7855c85f3a2678133e28805440a1e801e8c07a805fd25460a044a1b143c42f9d0fd2106a4a8c0bfa82fa214e51ea41c211bbc1cba0a72907a080285390faa21eb9317a99004fca857813f30a1911df40f46500905393eb9061c030f0a1f83100c0f848790b182a40243c178e261a50ba9408469fa1a851a2c068e06dda6068200a12a150968416023d023d80f0a088e029c812951bfe8702437601bc00e6c072502da840d4597ca0d11a2c0da606dd819190c62283544370a0fd402419b90e8a074c323f040142fa21368136e0516026a822ec22ee85064b3106fa9352269d8200a17d11a7e0dae140321368136c09b707ab0253d09508516026a822ec111c117753fd21be50df48df6487ea1bb01bb60dde04c382a9c0e2a0e260380812c50a8a05064282218c40ac006464253236fd092804ca068f01e790a1a0d7a079ba2a5c2ae49ff429a4a00e111c9ff24d3aa7ff4347036f8b05c2f9d1aac9a8a10dc0516026aa5fd83372145822eea7ed437ca18e53f3c17d10cdc862e062f0317c0c6005fe2cb1066e428b045dd4c0a86f945e301bb0db2c19c466dc9bd84eb6a78c13e889f714be28d1f434827d2832b19e187df81fd40f480efe4faf2608281104d5028b022ec4f2c0539487106da2c1704004200a36ed0dbc8dbe468b01a300d1c068a0359036b80d680db606ab01b444be20fbf03fa81e901dfc0516026a822ec4f2c27a644dd020dc081c884f021409ea008308489057d021391bcc8de743760376c1c0e06fa30170dd74c1206ee820022f9d09f4a3a30207220d80838278e05fd22768145e0faf4d73014d81f3c848a129d0dff4380a1bb01bbc0e0706fb011c5117e602e0c64161a183f040045f3a19b915ac0ad7077d03d181fbc0539028b013541176243846ffa1c010e0286ec06ed837781c0e074503a601d281bec07200886011c5117e276346dda34581b2c05a9467d8179818ee063e067d21f19196e0aa61a1f066e4323218c40c7c07c6531a033e90a9260560800894f425422f9d19b6a6ef138f215a815ac0fba020282fb80fd2901b4360a1b091b0c86c4429c834580d18068e0348034fc0d720d4f035a01b501b7c06ac0a040191909f889f7463b8271909d20cde033f01a040d00246242f8a2a58131e0a17054f2291c096287c6451da25dc0a2808fa026a825391bfe86ec070381c54474c25da29a4271a134ea9835352436ed1b7c8d16034701a281aac0d86027e227dd4d3a840045f3a30b8186e09db04ed0275c081c89bf02100406c4b4e07a407d7a3e7909aa08bb029b01228129c8dff438021bb01bb607360713265f820022f9d10dc26ef136c23d184dd61e9208008be7477d03bf929a4269d5352234580d140dae0b05a36f90d1c0d5606c3264792c38d3f86dda36f91a2c068e0345035581b0c990a0800840144a7a12a117ce8cdb5352a15a815ac0fba02028102017dc05f903f4a406d0d8286c246c321b110a720d16034601a380d200d3f03540353c0d6806d406df01ab028100646427e227dd0d02068004e3218f80cfc246242f8a2779131e0a470832a28ed12ee08fa026aa5068a69269a85f3a1aa40c3427de17ce9408469fa18692d04336d19bc06714d2d0cdb466f019c40c7826770323236ed0dbc8dbe468b01a300d1c068a069f81aa00d6406b90362836580d9a0dae06e381a641a8c0d4f06cf035581b0c06d106e70502009f889f7523d21551295c2f9d19b68632034081a0017f48dae46d7a1b610db48d16034601a380d2006a20354835d80d7406a1068f813f113ee94081287855c820022f9d0be88dbb46df234580d1c068a06ab0361809f889f744dd030dc13b6040e44df8108020360f9e43fa81518181e86380a1119b944fba30dc13b625f2203719b9531c89f783380cdb82fa2303d3b488638030881524c0a4100117ce84e1060f04f38207412a1119c0aa604bb215202b44336d0ce025fb130fa3be81e8c0fde03f4a14e43eb81f44481aa39bd48608dde03829f5d866da19c44c16261044a7a336d0d0006820323236fd2f188d1e06bd01b54487e157217cc976606d3234581b5c582e133c14084bc601a850d1c06d82c170516026a822ec0b6a117745a3a615437d41bb072d416d449c645de19b6a5da12e5097c10ce29722169e1632163e8b1e42170108020748f002004336d17cc85f243388253d19b6a5e3468b01a000d04160543232263c887c96d066dc336d4bbe8d164b69094f466da2f990be4a5b22c0b040045f3a336d0ad40ad607dd016310d828d86468b01a381a7e06d406df050202cb2191a29a4887a4b5d0be74a04234fd0d428d16034701aa40d7c06c106dd81a340db019b943232183017f4861a030c88ec015de16321b7606800c8d098f067f091892768199608008da64a69234592d441110238c55c42cac10e898b43e3d0a283dfa21fc40d616ce08bb11cf053202980f97868b01aa44fbc17d10cdc8c86064b0325c17fc0c5b19af0d16034515158200a129908441292092a129208029f5c120f240d50e6c8739437601bc81bfe06f124910d160d53068019b7068e0db104a050cc85f2834b234581b2c16a608008be7466da36ed0dbc8dbe46dfa34580d18068e068f01a281a6c0d3f035401ac80d7206c506cb036b80d320d4606a7834ec1aac0d860368837380daa04fc44fba41e8135c09ba124e893684a9024991287a337c0800894f45f3a58150bc40bbe04c7813100be4a529424f220f8090a840e4270143a84a7a24dc49f89fe31295a1de40f0407840787025683604249044df013801dcc8775453781518091404d5028b01958148c871a471b21bb01bb60745071f911b9287a17b00800894f45f3a336d288e160542f1033f80bc00bbe02a701530098c05990517891544a2a85f504ef210b82d4c2f9d17f4a3bf061b830d80b1c921a0800894f42f8a263c09629daf0207220f81076130208840444020c2375d0ddc86ec06ef037fc0e0a11dd0949094f466da17c917cc898f0d810337c17ce9605423b03a781dbc077c1248226f8183c04e0077322c7c0eea877e42a3029bc0baa04d5477906f946fb21bb01bbc0dd7070381c040e48053929e1040044a7a2f9d0812088f03a701d481d740ebf03b301da00ed40ed604030101812ac095b0d81033ec17f4860804df01830183c04e0030701d593830875945df01518090a249f074fa135409140a6f125882c7c0ec48bae477905f442e481958148c9e8c038d238d9181e86ec06ed832e80e8a074233b705b504470253908ea9d030e03049e42928926866f0cdb823a22cb9271850a20800894f4477023bc093c3b6a094c91ff024b04188447077e820022f9d1b768dbe468b01a381b5c0d5605fd226b827e4331c5cf41c300e2404e80a1104a84252237fd0e0086ec06ed8381c1c1e4f2a08008be7466da2fe90c6404e1060f013800c1c06464207236fd09d8042e068f0406c1af4055c4341015142ecc84820e4b85f7c5cf4336d0d780dbe02ae21a04323418d00bc006464e421ba6820022f9d135c19d509f90400434c81ad11e3426ec0a8228ea159e0abe0faea381d0e08870543760376c1bbc0741071d81c600cbc0a5a466b2195828c41878607c263c2f9419b947dca3ab42a89829854fa3ee82a60a4f8200a12a1129c84a642448243c092a092e20230401425421cd91cde87394376037780de40dff038281bc4129c84a6424a824b8480225da124e0469099b04014254217d13ea823d004a7212990912090f020c2249d1ef41005251612a20be88dff470321bb00de4073603a281d102218066c497f832ec607c2539094c892e11fa2121820c412a10df28df64376037781c0e07010a540976849781978965c1954607c152467d41005095084950497025d947ca1062125e065e11d6812991bfe86ec0717838e80a30296a1c0e87064cb921bb00de4057c3a1305493d4509764703a1c150e0c86ec06ef01bc80e820e6f03a40443019b48654065323c782fa237fd1c0c9d3d437601bc80ca80ca6039b07d5c607c28e91476883e120d0d160d1506ee08310a870ab9043a336b0400421009c684dd012280cac0a46438d238d90dd80ddb06eb81c00291e253a0a5c97963ec9040044fba20dc27d412280cac092f032f1f1b8fe98976842d040e821b041884670a1f871b2536425244ec020048729099c099e04cf8134009a20aae02ac82ad84702064646dda34581a7e239243b51be2820028e350814081603b4233b91c4a1db81e7c0f4e2811040051c1a3bdc1f74040502041005919f21f9119dc311c46ec853a075d81de80f400fbb07e301f901f9c23021e3d040045f3a8d65081a09ae026c01d440edc0f4e020202fbc28108d3f468b0349c1abc06be06c7036980dd20501022b017801a0c859e459f2169417be858a31b5040051a7a3af81dee04050204040151a2c0d8e02f01ba691a621da00ed48cee467c8c8e076b83c3c1eb40fcf03f881ff81ffe07964ea301ee118ac22fe0fed233b43c203fdd111c8cd91dac0f0e07e703fed111c8bf10a74075c075d81de00ef407a007dd83f181e3ca302032324cd41b7686de46df234580d18068e06d70363c1aac0d86029c88c61111c0ba6118ca18b09c4489c41f7e87b1420022f9d3372a30b0207210e815fc09f7480da276c0ae02fea0800887a02b8820ec163e8bde167d0401422201108b58c311c0a721e4c07dfa2eb9138c20ec28e4253d19b6a23c42e482f78453a8baf02ed01d941d9c0781078301ea01f8e0fdb067303c9d455e06464623818f80c7822b9029c88b88277a1eda08008be746d7236bd0db086d9436d234580d18068e068f01a401a4e0d5e06c7036dc1adc06e40357035981a3e1b6802cf2167113f6040e422b218280b14050144278315d1fce89ee04dd82238145c07d0465787078149c1f66211485cc05cb031381b5c9c0b068b06da00b3886be15dd0be746dda1b791a2c068c06ad036b80d280d5f06c786da00b3c859c422b218f813f60501460f10728200289c00c8c99d1036f21a300d280d8f037506d9044468476074f03b780ef2077c03c10201c1db48539067d834190c9c05f4513a289e40efc9e8c0a05a18200ca01d914607a1dd53cf60c3a3e311e8c206b094e425321220125c106208029f5410f59f4484471f4482002253d19b68c4711168888d11de047803bc81e08100e0eda466f014e4197e2256112c236ed1b7c8d160347036b80da221f5173d063e031e225382e501df9111c882644a221f30efd05880d3a236b90db08d1603470349c1abc06be06c7036dc0dc206e90357034192eda161944fd8194515dc1d3741632235111b8888d1d740766445d077903c1222e84a7a2f9d19b685d802ec8176841c22f7e409a889a17ce9b644364a702d1a3c060906eb0d069111a3b690a72886a129e84b1469fa1a8533b48d16034701ba40db05d1e0800894f423b023bc08f00e9e076f01df0100e0eda50fc01df9111c0bae02f0087f9188e7d12440e12081ddd063c03b8a4ef50c500daf496201a30149e86e4195f06464e0c233ec0c9c1e8c081a9e9882c4087a40bc087d230ae2f9e43e48c560ee304014323270610c9c0ba70b5807a610888044208310c4703232470c276e06de434601a501b1e05d602f002f7d0bcc1c18467d819383740889e0f3d87a59159c055e028a87a890dd80dff03a08129919ac892f06570293c77741001129e9f614ff188629102e040c023b023b811de047802570257812be0e9e076f01de40ef8078203c203c38100e080e025521a7852f01dc50bc0219b42e482e5c0b9a077e50c6a70690c504ede434a8a670ee321984b3081df90bc0219b42e482e5c0ee2a18d43141c1a849fa2f99276234ee0c8c93b706df27e540d1c05d0069d824fd0b9a1f5942f0017c50bcc0bce36c1040044a7a2f9d41e084a904ab0255c0958097702f088599081a09ae026c8101017de1a7346d3a1b550d180d1e02a2836fc42e2191a08801286197e216d1e5f08fe023f065185338315816de691614bc053803ce211f828e4857017ce9a734ec387069276e860a0304818a00a8a705e17ce866e42b481d801df40f4603ef03f681fbc07f005f7017e440021ba64fca850250be28d8e46c7a1b210d9286ca42e4817380b9a05e6068b01a300d1c0d1e034801fa51a7e0d5a06bb81b700dbc0dc60352037580d620646467d8587d0a8a0c47063b818f814ce0d0642ae21f1913f6064e0328a2a583a6a047e07bda13010a28089e1080a15900aca21090fcc0844d0dd8074503a6033e9196e343e0950866e437c81d0408e286694467032dc12ec991419f5066e46eba1bb90dd80dde03a083a38323419a6080296b00fcb812a141f009764a140233832f463661c0e9972437602bd81c8c0e5a073381d04c93c100117cea0521074a17f01d7c802e0cbc7e2a129e8be7466da836d0bb005da07a7041e9276e8da74e0d21a300c140d8f0b39040044a7a2f9d413689ae04d7813600ea20f3e020202fbc34e68da646d3a1b510daa86d6468b01a300d1c0d1e0348017801a7e06a5036681a501abe0d7e06c7836780dd40d3b06ab036fc1af604b14b1001919179e20b01e5f053140510456167d0cdb4533813e518ac087b022b02cf90b3c8aee45a702e5c41408554067f813210938755a129e8d0642ae216e4098824fe412a875c03d8a299c3fd490e13fcf040044a7a2f9d19b6a04d0ec3869cd1b4c8da7436a27069276e8d16034601a380bea0608060b018280c120c470627018a019bc05e00345034fc0d4a06a806ad01ac80d6c0dc7034a0357c0d680d8f069d81b44382e84b1459f22abc0a88063e0c83858ac13f40456420d020e829b004a142e481e601ece07b207b781ee41edc16a703aa81dc80f688f5e43d721450cbcc100114bc20484205020580ea885e00db22363d35b0702e403c20290ff3a34581a7e06a5035401ad81b5c0dc7101d080e51e7c1fea0f630a6e0fb3094f4258a2f3c34e686d5468f036fc0c8c863e063d818f040588a6e1e77108a09de81960ca6c29b83eb41001129e8be744d7813641e7c0f4e0258a1530123e149a0800894f429c08035081a0f3e07a701e713fce9a73468b01b591a7e06900543012c51af675023ffa840047dd010140810200102f006e990be28d8e45e783458802c369d0d1805e006c79ba685f3a7f9d1a2c068a06d707fb00f6c07b107afa69cd3b0e1c1a49dba1780150c065003051c178a8e07fa1372093bd226d14d23fc90d7606d306e4020f469ce19be336e080085e102a1011f814768d67435aa34580d1c068a035b0351c3f3404c04453840e832f01540093214ba0e6c9847437601a24c8ec2bdc20c412a11c0e070e071d01cc012ec8499029721721160e058409e904a8455f815440aa0191212ed04014254217d10cdc9f7143a0a1d090dd80ddb0703838bc1c74073603a281d301c6c097648860343c09320cfa429722969194c04f004ef81461181e84184547813980918291a1c0e25da09d804900a51040142228221820c41778a19410051c741f64429721468091c049a024f2106108321216080284a842fa27dc50e82874243760376c1c0e0736072d825d93eec84f004ef8303d08308654057b024582e147d9136808917032b02bd82e1417d119ae866c4653019502218984703a32303d1bb60b070278039dc623438bc1c7405180a5905e03e2d076603c103f68d39c53b02544523d0de2938a3ea907e903bf1a1b833721d100e9061763ea417d208a2236e1bae86f14d19a44ad0dd806f20344032d80e820739304f148f4378a4e28b58431587b3417d13e6884d2024a87a61094c86540653037fd1c0c9847037601bc8181e874503a218b48254217d13e4e86540653065c8308e09764607a269c121e0cba0965094e825427a61159e09a73a7f092f032f012280cac19e1026a84a4852f815042ae4678425245e183a0c19583bac122833c2253a3af085880f88a75180a727bfe17ce9f0b45fb02fdc0ed41eea0f2d1eff4f80a6e991b1e868c06d381b7817cc8646458b9ef98f7821d44ec141e241db40e9f078f03c9c0f20761e08008be742b502b58374c8d8f434601b0820363d9a0800894f4f752112036c89d9138171df8444f079143cfc1ebe429d03aec0ef0077a07dd83f183db08dbf468f01b5417cc85c90f351ed185f3a19192ed01e01431290e286ef01c144bb479190f628dbf468f035e837208532029801f310fa8848a0497812951bfe8e06437601bc80e8a07443caf040044a7a79190dbc8dbf4346034780d2806d505f3217243c968476074f01de40ef8078203c203c38100e04aa067d87a4009aa1e7b0f4b214540c7c1dd20be8866e4643039fc0e8a074c067d232dc1a1e861c0c851d3d085c1d8a83372321817ae1812437601d14f41c19380cac1c1845430775833721cd91cde86ec06ef01d041d1c110c0ec90cfa8886033e9196e0cd64f020e86876f01e800f50761e080288d70221011103b488456420c232e80a880dd74377270610dd80dde032701d041d1c676e080284420222010611bae86ee4376037780e820e8e0f23236fd1a3c0d7a036a841e817cc85c90ec3a1f901f9c07b14dc8244300a64053003e621f510cac065e19ad0c560f631e4646dfa34780daa107a3b0f16610c8d0cdb433a019d41dae0786078783d681f9e07f103ff0787d3b52040142542321817ae06464effa25dc08aa0f86428b0135408840444020c2375d0ddc86ec06ef01be41cae070502db025d911ce88ce031f07ca820021005190c0bd703dc231580c8c8dbb4bb3277fd1a2c05c90453811540d140f8642072145809aa1812442781bb01bae04184244825390e028dde06fb01cb0c07436381b4c590a129e8dbb46dfa34581a3c0d3f036a93bf866da76443b1a8674033a81e180ce41da80eea22abc3b548dbb436f236f91b7e9766468b01a300d1c0d1e069f8353c1b1e0d56036a82cf90be2857102c502c58179e106e454381508138c04fc0f711dad02f8a2f3c3b968571059f2363d0d1806de3b55040044a7a1ee118ac064646dda1b791b7c8dbf468b01a300d1c0d1e0345034fc0d72069906a3035581af4040e4258a13010874048442990157113ee84ec04eb0a9e836aa34781b7e0646462b07b882e502b7c17cc96b2167d040143372321808840444020c2375d0ddc96b04376037780e78074107470316d22180cfa432a032dc66b45da10ae006de49dd8b3e8e0d0702c374017c6080296b00e9e92488ec207068d39c72102cf4313c276e69ce0edc0f3e07a703d5c34e686d5468f036fc0c8c8c561e5f040045f3a7529081a09ae04d781d440edc0f3e079f83d381e9e07aa07ab81eb00808080f07a3a1e2534e68da7436a21b550d18068e068f01ba81a4c0d5606df81919188e05390eaa8f2f85b705ba85d70752d155e0530068323ced0c9c1d3d026a822388cfc6d0427cc7021188e1c963a8b05391e2d05390f2d0cdb466f9d33832b012283a7a253a0a98157219b4975c12ed0dff470321bb00de4074503a2112384dd997b8a8a88da854381154503474590c48062a06270749438340be645cb02f9d38160bfa4d53236b938186da208008be742b503af81dee0fba03f606e991b1c8d8f468b01a301b4e0be6433018b38e69841e80be28be642f302f380b921cfe4e8126e991b1e868c03681b69872301d040e900596488601710336437786fb44ef51b5c8d1606cf9b6985f3a73d039da9b9046bba1a301b1e1640431e01828ca242f9d17dc05f90dd32315d1b1e868c0db91cea03b101df8cd9c1001129e9cd7423b023b811de0478025703a781dbc077903be01e080f080f0e04038203809540b6f36c104004d39a201816de6cee17ce8da646d3a1b510daa86d6468b01a300d1c0d1e0348034d81a7e06a5035401ac80d6c0dc7034a0363c0dd40d260697036fc1af61b640dd306e403834863e063d818f00c50060a02ce22cf90b300b4e02d285db50aa8054505430151039420400422b2641d11b4880e0883040044a7a1008100e04ee0258a28b809908caf0527049285b70b76820022f9d14bc0aaf0e2922018100e04050e41872210aea0628030481ec4e0bc2f9d38161b6848cc974989dd86de85f3a336d191c067507e781ff81ffe05f602fc01fd90f2c9c3305d702dbc08009c29434601a801a8c0d5b06af8363c38cc05f14b2022f3c083c083f0260106e836a21a381b740c574299014c013de063e07d323edd0f9489fb024502a7c32e6088e026a814541f0c9c2e129d040045f3a2dbc3852868c068b835f81b1e0daf037506d90374c1c2b464703b5c0f0c0f0f07ad03f3c0fe207fe07ff817d80bf007f643cb2103915dc05d50427870c90a681ee22c8086d44347036e8e12c15181bfe911f0e030be74ba1940b83680369c17cc8662173d0c574b58014c80a60148f07d323edd080296b00e04a122020c42f9d2332369a381c1b7a3822059c46c7a1a301b4e107a332b05980cd9a369d0d1806ea1a0d0d162e930be748cc8d8e84979a1c8323236ed0dbc8dbe46dfa34580d18068e068f01a281a7e0dae06a301ad01b1e0d9e06db01ba80da20dce06bd01b5420f405f145f321798179c0bcf02e486d900c781b8e0dd306f85155e0b6f05cf2198468341e1883746e403740889e02002253d17ce9bac4de9869cd17f488ee023c82b9c193e2dda0800840144a7a2f9d19b68c8e0647819240c940ed703c303c3c1eb40fcf03f881ff81ffe07f643cb241b9081c84be022a812f00a72084f051d83e1916ec8fa64447013540a2c10c5056f040d42d60041844e3914385f3a336d173c9ba2464781920663c100117ce856a056b859c820026e7c4a7c16942cf4686d08ec08ee0477811e01d3c0ede03bc81df00f04078407870203809541b600efd094f4dc38cdb82002253d19b68807020286de8370a8a76053b855c84a7a2f9d19b69a1b4258a323c0c9008a7066382cf90ae82e7a0800894f455786dc8096288a70260220fc59f4100117ce87e605fd215d4167c883b060fa198416de2e7a0800859c420f059e83a28cfa82002253d089008960b3d1b000d99018d0367619d503232470c1b7686de46df234580d18068e03540371c0dd40d26036883738173c863c0d5323278198e8d06432d215500a4c863e0277213f111ae21fe0be88736073b0303d160e311a17ce863c0d53231380c140b9e436821a301b1e68760c681b1a031e02f9d354c8c1603070191923860dbb436f236f91a2c068c03470371c0dd406d106e703419173c85540663a149832d42f9d0c781aa6460b01838183c19d10323258380dbc868c034a0353c1b1e06ea059f216711a0c85a605430151008ac84e2427b08da84ed0275c54f46a7119f606340d7da6a34d3cc19b935ca8c47081aa19190e6c8e6f436f21bb01bbc068c03a083a380d68110c067d232dc35cc0775429c0195866b42a1828e433ec0c681ad54537014e01ddc877543b8a2a1813b4051c4d5321ad10c50068c036f06468b580611c0c7804014254217d1354c86080d52065c830d00c0f432322c1c197406de46df21a300d1c0db6069d8127910dc0596456f02bdc183e841843270194019ae877543a0a1d090dd80ddb071781cc030a20e3602e42171512ec849a05bd82a380a32148617ce90e234ed0be74305018a02c80863e06c7213b91a2c1aa20c681a794d4686a5d0c501dc633aa0646427d036f90d1c0d26069d8127911ae11020934172217ce8c160307030780c8c86de46df21a300d1c069406a78363c0dd40d3b059f23419093c8a8602a2069dc27142f9d233269da10f6115a0d7c0d8e33ad13bd0ee3040045f3a50250b921a1b4cd9a26b8135e04d9020202fbc0bf41a374aae817380b9a1a5f45338315d0bc068ee0bc005f145e702f3c34ae8d16035f03638d1ac253d1a7e06b6035c8371c09628caf031a0151434760c574d22a1a300d540d77027ca157112746762129e86b406bf0363c0dc406ea057703419167c93fa0ca306dc4346035f81b1e68d63450862a1e5f0aee343b087f09f3066e46eba1bb90dd80dde03a083a3819f4910c3237110c4c2c0dff8797a315816de0b9e436821a301afc0d8f0577068750bd858b20c685902240e129608008be74cea86768342619ce44d7026bccecc29780aaa19ce420022f9d135c09af026c83cfc1e9e07aa03d60203c0bf41a03429a0f2f8d002299c797c18f879b4253d0f1299eb4254817840be28bce0cf7a18d00c8c8dbb468b034d80d6c0dc70248832bc29543ced125e065e0cf40f2f84a7a12c5179e58b213ec8532043701e71091406560252a37fd1c0c86ec037901d140e88110c19ad19d01a7f04fa1e5f0528031f0a9e8577164086ab21a381b7c06340c8d0dae468b018d08814253d0c6805e00323217c51b7686de45e7834580d180d3f06d70363c0dd404b142a28341917ce863c05fd21834b204100109f884fa4215021e82074547027e41001129e96610ccaa4ef50c4c062806d7234580d7c0d8e03748321c281285e002f8a5d242c80962b42cf21078097c59920c6c063e04fd817800a8805f1450321154b15c2f9d0c780c870cc5065110c1406090c59a34581b1c05e02c8104004845236b91a2c0d8e02f0059592e921640420f17428200a12a108f408f602528edb82a085018884047185cf232bc329a16b00cb4065c8c6ac1150281417d11c0e8705438321bb01bbc06f203a0839bc0e9062d608008401445f8119408308419057b81039123c04c842aa015540a98050103d8228bc0f5c865e051d022d81ebe865602460271c19ae884e489f874282002297814dc07b042a60247c0a5284c8421604ee85f3a2fe918ae8dae468b0db78583832e80b288b8f45bd06698254217d10cdc8c86050fa287909ea84fe45fd8188409d006694653018e819f485084687a11700bd425da0b2c8bd7032a0336919ae868905c301794c8f4343c67d419505bf432980e82336a194c336a196e33ea0e6c9847437601a240e8219b20e9086f20e0d066e4703a1c190dd806f203a081d20305219a6092c129a2850045c08e3040044a7a2f9d0c780c870c73236991b4e86d5468b01a301a3c068a069f81a941b5c0d8f0375034b81b7e0bfa4b192178008a21614045305db5081c88da4258a58ac0aa8042909910be74c7082fe90c14060931730dae436c234580d1c06a10c2f0606cb16416e0577410053138972b440f185185f3a630d1b5c8d16035f036381b4c06e902f0017c52c808be64ba4858ad0c14059e42a28229cb3242f9d277a0bfa47b701ec81ebc860a0304850a0316218b3468b036380bc06082181e910c304b163e02f0165683372369d0daa868c068f0363c0dd40dbf0b19233ec0bc0089e0bb6a11c50a8006f946fba1bb00de00745039098018200a375c1c2c04cd424c05a0d116c10622a64151c29a5040142fa24074165e8b2e4607a15e80b0a10620dd81cc21974303e0800894f466da58400b5004b1422c017c5098c08c605df01a080ab8840e42bb014c813de0a67027c0241c210c2c1c607c59b4392c4ef530a80dae436c21b691a2c068e034801a580d420d1f30a505f44337239190e4a86ec037801cd80e8a0e870c2e8c0f8c2d094f867d24430196c19b208c41610096306ec0e8b0c4f03128bfa86ed872889dea4ae0a8ac60d046d410050cdc8dd7039801d1408308cfa42c201260196e17220cdc87364737a1bb01bbc07410747183e82bc0596838091398886033e9196e19b209a2160b46dda34580d140d3f0a8a8585046dc17d10cdc8c86062da18700c3c0c3a050fa3359154c0ca619f508bb2ccd0cda432a0c0f865d066c8376037780df2070530170be74ba4816710c78060a17f5069606c7011b1114c063c0643962b865302f18342417982f8c321817ae06f9072b816d823ac17c9179e5e322850047142e805dfc2fea17fe0c01234581b765e262f2212a219f4910c05530568825421b610d1c06a10835225dc12ec88ce031f0f8f84a7a12a1130e04a905e7825d90a905fb62f0c37fe2fa88dbb46df234580d1c06a506bf81b141b2c0dae06ab016640b52863c2fbd065a198f040042c025dd810ac085b0217013210aaa055604fb87b482002100519b6978946d7236bd0db086d9468b01a300d1c0d1e034c01a701ace0da6035301b001b2e06c606b3017c50b320bbb05df033f80d04068002d4a18f80c78178507c7a1e4908ca058042010215810b604c842aa815580a98049e432323ebd145e08fa0242a311c14dc065e04c3228e92256070844dd010611bbc0afa037a084e871d238ed0dd80ddb071f01d1888dc18f81a7e0f8f483522338a0dc36ed2ecc8d162c0b17760b05a28983da41bb071d414e4121e094e44c321c011bb6383e156e1408469fa1a851a2c068e06dd81b602c1693bd0f6904b145e785f28254222ec08b807f803f109768a14117785f3a18c82e86191a0bc05d9a281017ca18cc5d6e0834115a1b768dbf468b034781a7e06d50a040be68567850a10cd4966c1c0f0c4f0c8d049914b50d160d39045c12ed040045f3a36ed1b7c8d16034701a281b5c0d86020722fe908720625057f8b1e86d3016942f8c2f9d0c7805e005fd2182468344229189c0dae468b01af81b1c0da602ce22f99172c2bba080296f60b93a32e822560418445b05cad0dd806f903a0811c5159e19b21c0e07450a1404430b6ac10050be8970e43760375c1c0e073603a28106128500c0f4886022d809ca04714b41a1be91bec854806ed837781c4c0e8602842309c66d410050df207410b7d01061116c0471456782af82850866c438221c150cbc0ddb06ef038780e2c0740073796bc837721bc51bbc06f22d53056402b282aec14dc04014b6a85b850dd806f903a0811c5116c041846ed21bc51bb606f2070f01c580e8007392d79040146eb81c380e2a0736073f81061116c047146fb237781d0c5af208028b07065d05b250dd80dd7020c222d808e28af706fb240d82cb410050df20e4603a0811c50b2c8669445b0106116f40dda42e2a376c398c17d10cdc8c860607a13d4143e8640434301950334c16792776369e08308dd7437721bc50dd80dde037901d041d1c07392d19040143d903db81ede075503b903d9c0f72079803da22218088a041846eba1bb90de286ec06ef01bc80e820e8e039c81748b46442290b9c0dae489f0be682fa219b92256910c065d032dc19b48c0f43290cfa8254219b9190c0e07070b01c380e2a0e7f03a2825d92850110c02a9011c5099a8df6424c8377809ea0e86050fa4a9c33641bc0743c1bb03a0c29780a720538078b259947afc50a0238c11f824f42bb90b70341a1bb6389a17ce8625062782fe91b5c8d1606d30321cb24c1a005f341fd50b6a580a0be28bcf02d2816791b1c8d8f4364a34580d180d1e069f81b701bac587e17ce8c4f05fd236b91a2c0d8e02f002f990b1405f142d2859c84a7a34fc0bc005f145e7816940962859c425f01b251a0c8d1e1bad0be7431e0321c17f4860a02f00b3e82f005f184a7a2f9d179e05a50258a1a850d1c06d805fd218280bc016720a881406129e84b14b02815142c322f9a193c2e7a17ce8c870683219800c12315e0800894f423081188a49416a00bc417c61a5e8690037002f9d0c8c863c2a2f094f45f3225ec250c253d1a7e05e2096314900a8da22782bdc8ac702b2057dc26389425023a223389e0c1005103c0b9f0a9285605080288660abb2442023a455bc0f2a95df4a04234fd0d4288bb068b01a380f848dbb036c04fe529be0c4729990401425422e982b8207c2422f022f82b9c84d204bb2381d0e0a86ec06ef039180ddc15cc083115800ae5a1610ac0c10050950841846eba1bb90dd80dde06ff81c1423ba129a080284a8426a822dc117415800ad7840b40830903243760381c12ec904c4493837d9094c8dde0e03051507b7a1f252b528c4702bc0b2f89fca36ed0dbc8dbe46dfa34580d18068e068f01ac80d6c0d5f06ab035e82b0486ec06ff82539094c848e0ac7226ec0a820532027d214010a121572145c158809d6a2a5c09d405300a4d084f024b03ed9152e04ea029812f88abb015e02cac100509508e464392a1bb00de00dd7070381c08216410622a4e10062a2a94040d150b2f44a721c950de01c0a09a0155c4aad255a928723dbe0af0142844d30381d263886ec07230393c0b408bbb05f3217240b081656172e542a2a621559045d87c2845b855541ede8a672891094f42542311c11740f6f453384ef51b5c86d8468b01a38292885d406b381a841c8c87254a92a1bb00de00ace070383a1c19b48976432701958130e07d24258a26ec0a84047e0a3d0e464845841885cb950d845d81f091ede951c43452347d1a2c069006dd81b68a19c375c0b08106208028e46439221bb01bbc0dd70703837d82098106222d2100229b894e62a1304b1480306d883190bfa85238a2f8200221bc10ec103a0e508ddb1c8f10b1083106ec1c9f10b32851068a468b03698177c2f9a0af005a24727a1ca10dd80ddb06eb8381c0df407000723853c00f2a9428023aa100129288c4707b7a21dc0870040e428b01a2928081f0a095085d502caa53a909a409a712ed04014253225390868491e158e0564023aa1be91bb60728285505392999051603e1250cc7b7c5318a15424b80b08171a1bb61c0208008b970250a12810900091e081d0da6468b036b8277a522e0940868e1a770bae026a8411ca0d41b551a3c0dbf27f304a84727a1ca10dd80ddb070381be80e000e470a14011d5158e051603e123dbd294e898704bb252bd1a2c0dae09de852b4a23c36ec294c4fe614ce053203caa1f49175c090e129d14a54623949484a7a12a127f28dbb468b034fc288e84b14533814c012ee079547db225d9175c0494094d0552143d057802ea0b2f8258a227c207421b8a3741005088c08870831048a09490be7436a21b550d1c0d1e06ab036fc13ee84fc4323218680c182fea172e0bbf17cd040044a7a36b90db086da468b01a380d20069603508347c11b488db4228011489dd41005129e888e0443011140f2a8f6f420c2134014ce0dd746ed21bb01bb6070c03890393c0e2c143103e1250a908e0046e098e2261c289093bd46d721b611a2c068e06bb01a8409628a8702ae22a58143c4f062808040045f3a1a281b5c13f946df21a381aac04fc44fba1378137c040e44ed8bfa86d321b551a2c0d1e06d7036fc277a4fe6172e2f9a117605160283228390a8c13a2096288fb094305780b450977096304a844d3013504bb410050df286fa43760376c1bae0728020c215e8116e168a12ee25da0802902d082e041884a7a36b90db08d16034701a880d4214080258a11542604283d0ac2141a20e42f9e18ac3dbe0bc02f9a129e899e04cf84b1869fa34581b764fe6129e90c94503a27ed152e054e0517812c5097814720c6a191a080093ec468b01a2827d4840e4633810e80c8c84fc46df21a386ab4100127ac2f9e08008be74345036b8081c8bfa421d0276c15fe09f74355235590d58868c034701a401afc0dbe03620407c838c1aa41b7604fc427d219190874061a063392ba8217101b82a0826ec27921572130c25da1aec86bc468b01a381b5c0d5609de84fa85130f6f831f07c9868b0d7682f8a2f3c258c2f9d0c4c49ee0d18363e09628460081d113e1b5d0da6489e86d58547098683470dce88800a0785c305c1834706d4827d210a827e4152050741005095087d249460fb68200a12a10be8866e464b0325c0c9a0fa743ee24e74094c928c129d040146ffa1c011c0c86ec06ed81bc81bae0e3603a20106119ac84880563052186ffa1bb00e6c40d6221240d60de286f2039c90358200a253d19b68a76053b814f014f4075c075d81de00ef40f3e03d003ee81f7607e403f303f3819ce127a09802311c0f628a26098c04d910a6007d4481aa1cd91cde87394376037780de40dff2513040142fa24d80265a129a080284a842fa2123816be132f04a724c810dd806f903890122408308dda437721bc51bb60dde037901c580e0a07390607a1840184c114403ea218f80f8885150816a16d40fc291c3029324ba913b404ca046f0476812ec87bc4261050883452347d1a2c069006dd81b68858410050be88dff438021bb01bb60dd7039b0379c08308c0f4897030980c24131a109d040142542375c1c0e477e080290130951040146eb92478846848e498ac1a2820744c390b24092e0253210d91bfe86ec0ded040142fa240c908e886ec06fb21cd81bbc0c0f438081c900c2404a6421a0595897c92e383372443019b4866c43290197067d44bc085c410010a4c86b646b7234580d1806a9068b91dc86ffa1bb00dec108d04970161021b413a813b407c448ed014540f788c7721cf040142fa248e421b20c0f43d8a1820144c12a6095b010610832105c45af016d40fc2920803ea24af825880526452721238195c04a646ffa38190dd806f203a281d10892c2f9d1adc91c34346018981b5e2fea08008be744ed013b017f4840e436d21a4068fc375d0ddc86ec06ef037fc1c8c07410747012990be8912b4886033690c2a05c40b2d06860c8104014298014c80fa887cc494d810610ddc928646ef03a3888641220240e253a08008be7420721a291a3e8d16034801a480d5206da043f82fe9137c13f20928090e02441011838281bc423fe10620cdc8dd74377244ad0dd80dde032e01d041d1c0cfa43290cda83140bfa8200a12a109d212460929849a50a2a04f44387238790dd80ddb06ff837680e0804a648ef894e82fa243640f628c0f4513048c10a60053203ea21f3124b08dff470321bb00de4074503a212388200a1299129c8a570244112c89288436481ac10050a2a04f44387238790dd80ddb06ff83768129c84890831040142fa2219c094c8dff470321bb00de4073603a281d10181e9238428a908c83d8a28982460853203e6240d42218065519b5040145f3a17d123e48c470313018a00c540bfa46d7236bd1a2c068c06bb035b80dc8055c426803c79175c11f50904a219c086a04a646ffa1c091c0c86ec037801bc80e6c0745039281d10181e910c02cb2185466d447e9233e8dff470321bb00de4074503a2044300cbc19b2095084a644a721250090c25da0fa884f5429321c39091c44920c7c07c44278110788b983c7923a886f946fb21bb01bbc0dd7070381c048f2c13e90a0091000d550ba60200a12a1094c894e443381061090c049512ed09f748a804fa85f3a18d8203e90c946dda26f887142d7c22ce118504fba13e9137411bd489c210010b6a07e148aca10a42386052603ea213c084641ad91adc8d160346036ec1b5e42c20be8919742da81f85233a07bc45d304364181e840148d3010610af8063e03e2246b00912253a1bfe870043760376c1c0e0de7210f0dd746ed21bb01bb60dff070f013d5125e0ba6094d0be7480fa26f81b768d1606d710728254211d108ea9133444f037690ddc8ddb06ef038780e0a04f44467025d91174045c03f0a45183de42f9d0d528d56468b01a381b5c0dbe0323218f017f48c66063381f850f7885b5045d847582da011a023a4100109a0055c46bb21af11a2c068e03450355813ee8438043b840e8200a213c0864047442da81f8522b204fa4354a35591a2c068e06d7036f885841001229e10b046d721b691a2c069003548347c8a4420dc207410011b768dbe468b01a380d140d560207220dc4fbc18d82202407e125e129a0910094e442721c011bb6379e1a2c369a1a2c0d1e06d7036fc85841254253444cd0baa40b61af48646468f0dbf8200a11d108ea8432020c222d8220a1ef208308dd7437721bb01bbc0741074704430336442d42534443066d443805f3c10e40878103a0dd80dde03a281c80221815a217ce8d7646bba34580d180dae034a0357c17f488ae06338a0686dfa15711a3c35ea0cdc868903440cfa88070e6f837606f983ea232bc52742278116e10ef215f0dbb0c8d10c7140d068c1abf0610181f0dde1cdf04a8437ca1be90dd80ddb07038389812ec85480a0905ea099b04184607a1bc50de41ce60fc286de431b01a301abe281a181e86f9437607368254211c5143e845c02a9097685fd234586d7436b885a41a291a2c1a4a0a008501431b08ae841d08ae8200a12a10e6c8e6f439ca1bb01bbc06f2037c837fc0e0a06f1020c21299129c88472173050143232357d0d181b7a080284a8439b239bd0e7286ec06ef01bc80df20dff038281bc4840c121883e424b8253425390e6c86ec1bff0c7a17f506ec1c0f04a64493897688480be7845b022dc0f7887e14289101f820022f9d163e8b1e485081864081c8ae617f50b6720330be743452347d1a2c06900360836ec0db40b1e432321864182e2fea17ce8b1f458f215c80c322fea0c8c863c06330bfa8232818f83e241bb06ebc2f9d0c480c4e17f504a8445b0213908e284860467097682532253908308486045b025d9099411c6129e8cdb42ec017642f8c1299129c849504878976831e0bfa880da2c790b942bbe129e8cdb433a019d4258c253d1fce0fbf096305f4461309cf820022f9d0ad40ad607dd01fa5200a901b468b06c18200a4144129c87014381237780de00df60392811d508482cbe080288470213011d5206e2cbe09508475423a222e808c825da0802903c025321c050e048dde0378037d80e4a047444330b2e8200a10c4086804744597237d91bbc1c920be88c5a03160c0f8200a1be41bfe0474421884a686eba1bb90dd80dde037c837fc0e0a04a644a7212a108ea84744260813284bb416c00c6c191a0b6a0579165f05b1062b058e8200a12a108e8847542330233c116e08ba020c225d90ddc8dde0e0b05f44337218b80c6005050f8504b14346a1a38350c1001129e868a069f810390fd812c6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18969 23064 == neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18969 23064 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 36 0 [37, 38, 44] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 3 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), (sz.lift (by decide) (m.bitC 47 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 3 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 1 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 50 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124)) (b32 : f 32 = true) (b39 : f 39 = true) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b62 : f 62 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 79, 86, 97, 106, 111, 113, 125, 128, 145, 168, 193, 213, 215, 249] := by
    by_contra hno
    have : (neg 32 ||| neg 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 55 ||| neg 56 ||| neg 62 ||| pos 64 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 106 ||| neg 107 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 125/2=62 by decide, show 125%2=1 by decide] at ek; simp [b62] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (61, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 61 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b39 b43 b48 b53 b55 b56 b62 b64 b72 b84 b96 b106 b107 b124
