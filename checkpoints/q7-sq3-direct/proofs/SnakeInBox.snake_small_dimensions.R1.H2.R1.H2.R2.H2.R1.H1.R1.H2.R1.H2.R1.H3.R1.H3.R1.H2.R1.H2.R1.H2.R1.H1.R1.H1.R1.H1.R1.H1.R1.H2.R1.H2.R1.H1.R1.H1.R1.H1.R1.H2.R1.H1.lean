import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 10939834499)) (.fork (leaf 13087318147) (.fork (leaf 955748349207967563039883952259) (leaf 81922811273347)))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 81923079708803) (.fork (leaf 90719172731011) (leaf 108311358775427)))))) (.fork (.fork (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))) (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300)) (.fork (leaf 79791760605869319544422404) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 110511187370119) (leaf 84122371432581)) (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110511187435657)))))) (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 1155085) (leaf 24740957921293)) (.fork (leaf 42333143965709) (.fork (leaf 42334217707533) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552966797))) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269272494218) (leaf 119691183188135269071143044)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799)))) (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759)))) (.fork (.fork (leaf 96217938911367) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 9346855575561)))))) (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 97316511015053) (leaf 114908697059469)) (.fork (leaf 114908697059465) (.fork (leaf 114910844559503) (leaf 114908697043081))))) (.fork (.fork (.fork (leaf 114910844559497) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83418980732527781374738436) (leaf 83418980840616371454885892))))) (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551)))))) (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (leaf 13745439023113) (.fork (leaf 48929945329673) (leaf 84626873552489231146975240))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378251)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 18143888236565)))) (.fork (.fork (leaf 51129505521691) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389)))) (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 18144022454287) (leaf 52229017165851)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915351) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))))) (.fork (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 55528894341157)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125906229436549) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724199943) (leaf 56628003266567)))) (.fork (.fork (leaf 56628540137479) (leaf 88858040197222780681601030)) (.fork (leaf 88859811120685952419553314) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))))) (.fork (.fork (.fork (.fork (leaf 24741897609229) (leaf 33538124898317)) (.fork (leaf 59927477723179) (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (leaf 103915460059277)) (.fork (leaf 130304812884109) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396))))) (.fork (.fork (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 34637770743847)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))))) (.fork (.fork (.fork (.fork (.fork (leaf 105015105904783) (leaf 131403384971407)) (.fork (leaf 131403384938639) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))) (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959))))) (.fork (.fork (.fork (leaf 62126769446957) (leaf 62126769446929)) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)))))) (.fork (.fork (.fork (.fork (leaf 64325524299827) (leaf 64324987412517)) (.fork (leaf 64324987412501) (.fork (leaf 64325255864341) (leaf 64325524299797)))) (.fork (.fork (leaf 64324987297813) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460773)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 1499191))) (.fork (leaf 34638307680279) (.fork (leaf 65425170161715) (leaf 30239992635415)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65424633258007) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129)))) (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))))) (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))))) (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))) (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 55531042054213)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125908377215173) (leaf 117111478853765)))) (.fork (.fork (leaf 125907571875973) (leaf 125908377182341)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 56630687948871) (leaf 47834057990151)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (leaf 57730333745223)) (.fork (leaf 48933166964745) (.fork (leaf 57729259986953) (leaf 57730333745221))))) (.fork (.fork (.fork (leaf 57730333810761) (leaf 57730333745161)) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 114912455614661) (.fork (leaf 128107132035271) (leaf 128107132035209)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (leaf 1679437)) (.fork (leaf 51132458688581) (.fork (leaf 59928551710789) (leaf 42336231399437))))) (.fork (.fork (.fork (leaf 59928551710733) (leaf 51132727140421)) (.fork (leaf 51132458639373) (.fork (leaf 59928551661581) (leaf 59929625468941)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793800333))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465414) (leaf 100949364581849158054887438)) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (leaf 62127843434569)) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 102158438020455122562727954)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506)))))) (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 46734814781461)) (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 121510330785989)) (.fork (leaf 134705007206611) (.fork (leaf 121510330785941) (leaf 121510330671253))))) (.fork (.fork (.fork (leaf 134705007206549) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254343)))) (.fork (.fork (leaf 65426781003799) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 122609976631495) (.fork (leaf 122609976533143) (leaf 135804653068439)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))))) (.fork (.fork (.fork (leaf 1777753) (leaf 48934106603593)) (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121)))) (.fork (.fork (leaf 48934106505241) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689)))))) (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173128)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 103972048137830297584173080) (leaf 103972048137830297584074776)))) (.fork (.fork (leaf 103972048137830297449857048) (leaf 123709622509781)) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 138003542139035) (.fork (leaf 1810525) (leaf 68725718556749)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 51132995575837) (leaf 68725718556701)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845)))) (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))))) (.fork (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591)))) (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))))) (.fork (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 141302345474265) (.fork (leaf 141302345474257) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939))))) (.fork (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 6913024067)))) (.fork (.fork (leaf 6913024035) (.fork (leaf 7718396003) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 876496006111077417330701516834))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442819) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))))) (.fork (.fork (.fork (leaf 64328477483107) (leaf 57731139264549)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 64328209031237)))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067)))))) (.fork (.fork (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061)))) (.fork (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65427989127267) (leaf 57731273482279))))) (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (leaf 66528037642313)) (.fork (leaf 108807751456828358694338600) (.fork (leaf 136904835915977) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147497805479605312215908520)) (.fork (leaf 67627280851043) (.fork (leaf 67627146567755) (leaf 67627146567723)))) (.fork (.fork (leaf 1941613) (leaf 68727060930661)) (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637)))))) (.fork (.fork (.fork (.fork (leaf 68727060930605) (leaf 62129722466349)) (.fork (leaf 148707174052606756505026764) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 62129722695729) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300533) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676557187077582389332)) (.fork (leaf 112434528969722038816768052) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)))) (.fork (.fork (leaf 139104933028053) (leaf 139104933028021)) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (leaf 69827109511223)) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))))) (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 113039213253971786519593046)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 113039213253971786519461942) (leaf 113039213249465437307715638))) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 140204310323415) (leaf 140204310192311)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440393785)) (.fork (leaf 66528440295513) (.fork (leaf 66528306077785) (leaf 66528305946681)))) (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8523833451)) (.fork (leaf 8255332459) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 17114833147) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019261)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245789) (leaf 139105067245757))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067049149)) (.fork (leaf 2089087) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313)))) (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))))) (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4260103) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4342047) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4276519) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4309291))))) (.fork (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4358447)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687)))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789)))))) (.fork (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (.fork (leaf 4342095) (leaf 4211027)))) (.fork (.fork (leaf 4325715) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4309351)))) (.fork (.fork (leaf 4227433) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361))))) (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))))) (.fork (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4358527) (leaf 4407683)) (.fork (leaf 4432411) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987))) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424069) (leaf 4440453)) (.fork (leaf 4473221) (.fork (leaf 4424073) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (leaf 4489613)) (.fork (leaf 4505997) (.fork (leaf 4407695) (leaf 4456847))))) (.fork (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001)))) (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4456855) (leaf 4473239)))))) (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777)))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4522399) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031))))) (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424125) (leaf 4440509)))))) (.fork (.fork (.fork (.fork (leaf 4489661) (leaf 4555197)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4407763))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693))))) (.fork (.fork (.fork (leaf 4522461) (leaf 4538845)) (.fork (leaf 4456927) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (leaf 4522465)) (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4506093) (.fork (leaf 4407791) (leaf 4456943))))) (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))) (.fork (leaf 4456953) (.fork (leaf 4473337) (leaf 4522489)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4555259)))) (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4489727) (.fork (leaf 4522495) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 1531915) (.fork (leaf 1532043) (leaf 548875)))) (.fork (.fork (leaf 1597451) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14227767307) (leaf 14362001419))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 876555) (leaf 1925131)))) (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 92368640737296) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 9664225296))))) (.fork (.fork (.fork (leaf 13087408144) (leaf 109960827043856)) (.fork (leaf 116557896908816) (.fork (leaf 117657408552976) (leaf 14698020880)))) (.fork (.fork (leaf 123154966773776) (leaf 9664552976)) (.fork (leaf 15771762704) (.fork (leaf 16308633616) (leaf 136349106503696)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14227767315) (leaf 14228283476))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 1794067)) (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339))))) (.fork (.fork (.fork (leaf 16643981331) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 95667712540696) (leaf 10201030680)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424)))))) (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867)))) (.fork (.fork (leaf 11275624488) (leaf 11544059948)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12215148598))))) (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1335363) (leaf 13422362659)))) (.fork (.fork (leaf 13423108168) (leaf 14227767331)) (.fork (leaf 14362001443) (.fork (leaf 15033172003) (leaf 15033720928))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (.fork (leaf 95668786282536) (leaf 98967321215016)))) (.fork (.fork (leaf 100066832859176) (leaf 11274772520)) (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))))) (.fork (.fork (.fork (leaf 109962437656616) (leaf 116559507521576)) (.fork (leaf 117659019165736) (.fork (leaf 14698217512) (leaf 123156577386536)))) (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 100067101294636) (.fork (leaf 11543207980) (leaf 11543273516)))) (.fork (.fork (leaf 109962706092076) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 11543601196) (leaf 136350985551916))))) (.fork (.fork (.fork (leaf 98967723868206) (leaf 100067235512366)) (.fork (leaf 11677425710) (.fork (leaf 11677491246) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 116559910174766) (leaf 117659421818926))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 109963242962996)))) (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 12080537652) (.fork (leaf 12214296630) (leaf 12214362166))))) (.fork (.fork (.fork (leaf 109963377180726) (leaf 116560447045686)) (.fork (leaf 117659958689846) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))))) (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1532011))))) (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312))) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 942147)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256))))) (.fork (.fork (.fork (leaf 117661166649416) (leaf 14698479688)) (.fork (leaf 123158724870216) (.fork (leaf 13422649416) (leaf 15772221512)))) (.fork (.fork (leaf 13422714952) (leaf 16309092424)) (.fork (leaf 136352864600136) (.fork (leaf 117661971955796) (leaf 123159530176596)))))) (.fork (.fork (.fork (.fork (leaf 14227955796) (leaf 15772319828)) (.fork (leaf 14228021332) (.fork (leaf 136353669906516) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (leaf 14362239062)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1925339))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712)))) (.fork (.fork (leaf 136354475212896) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3c9c1dce07a52c05a16a00f28074e03ba03d581e9e07ad03d703ffc1eae8f4e03a681e98b022587945631603116de0b7603c521eb0b0f88f5e0537d75e83d521ea59cd75446b0e6577f43f6a1e490b7856a11ffd09ce04e7813a009d2053a053b014c80a6a0a6f03d4216f00b740b6e08c2a1eb01ebc0f5f43d123d195e70078a43d521ea509682fca0806960b0b03035b00b47a1ba51bae86da036f01bd00e2a58424d46235ed29e0d560067383d1d1a4e06a2051f82a3914ac58120f49048942452d5b92d0e06cc46cfa19c80cf0069c035081a205caad51007a3a13b0147e0a8e4b4582958092487a444935814ac100d5b92d0e423c0cf321b351b3e8ce7033c01a480d1034b709791a8c46bda53c1aac00ce70bd0a349c0d45604a084814f2172aa6a31aad4247d18df36e618df439616f60b7a2c0603f58233554468f303d7e0e9a07ad07ab01e500ee80fff07abb60000e9c0f5e08c2d77f825a01d380f4c0f4e07af15dfd139c09cf0274014e80a640535053783d3c0f5c57ec03d4351c1abc057e2697147982bf2a3d7d150e0a7b028a95f64e30d1e601ebe86709b050f4e2bcea285c0a840a860543829ec0f28077403a715f400f5a1fe96be935e1109d23b5e1ebc1185aef7089e07ab07fa50f5a07a607a795f15158c0f5e2bbf2273e92ac1ea18f3007ac07afa14501ebc577e44e7813a00a740a760299014d41e8e87a247a331d550b58450743d535e7c0b0a57aa437a21b681cac4f8c8f5d048a6bd3a225ca06c10010914cf8c2354a10e810ee0816685604928b80a2c1e7c655e29139e04e803ca01eb41eac0fff07aba1dd00e9c578c63cc03d7d0ce007a608c2a3d7a860c1ea11ebd49ae0f2807ad07af01dd03fd2874eaeff0fff03ac81e081fdc87f807ab03c9c0f5c074d03d601e98adc48ac6077395d801e9c56da63cc052a10c0206be4e30819d40da4146907a783d7d0ce005852b7ca1e290b34096705bd915dd113d3b5a11f60f4e2b6d31e600c0214a84302030181af48d7b435f235f91afe86720673819d419dc06780342834f81a9c0d570364819e81a3e0d27035101ae01a2c06d2034f033bc239a146908d703d3c1ebe86702b829348cae1085a802b402d78ae64889e8aed0ca7630581ea9adf28ec66283a29ec144c0514275e81e911e8ecdaa6687036e81cbe0e7e2b8b814f1a8108525032d03d190cb2c23342e7081703a241225194e8530051b028dc123e8caf42380198811fe865944ef818b0140e8c660ca1344a28718bf02b7cc285c0a62050d2b7ca16b0adf007a945bb150cd160e4577444f4ee4ab7287aa82c2812255f4c2ec26b7581190098c080f448fa2ad815ac883742c894c18244abb0908c8080f448fa1118d72c2dbc9b445681a8670ee707a781ea11e9c54da2aaaaa9d8abb83d7e0e9c569e2b67a11740e920ee603b0b5b44ad6a1dfa158c50b5aaab0f2702eb23ffcad8685e4075b81e101fec876e6b6215ad47ebc2b1aaa347fa5ad68875803c081f800ff00ed76b5b216a0aa228ac62a95219b2b2c550190b111e261dce56a303a695ab91d8c8588827356692a923548d1dbcd6a82af30ffe864715a90aa8285150f25095f8c0905a803a6d6a0833655dcaa9aa19b2b12c2278acb8866a066b019b014ce0a6e029c829dc28d2955a036821b450da48da643390339c0cea0cee034281a601aae06c5035881af00ce806be069781dd2b4042c1e2f2d59d91e4e35eb42d407fa51ebe874d077381e981ead431a3fd284b4079381d340bacd66c42f201e101faed4901ff756672b34b5456a91d52390fcb54920ef4077c03c083c380f108efb42de02c58abc055d72a2e3826877381dd00f5a0f56aca907e96aef35368abb954aaac845635450b83c9c3fd2874d2b231548d8f30553342d403d3c0f4c0f5ea4f70ac62b21955087afc323aaf0c2c1c0e9a0f270ff4a2c58ac6ec7982a99a16a01e9e0f5eabf71073083cd4e5ab1983c9eb1443ffc0808075403ad23adcac428c8e23cc157709552d5e00e950ee72b1281eb6b124323aaf3558401dce07940ff4a3d3c1ebc074d07a7158581e4e55116a7e9584929c357ee158c561243d0216f2a18554910b5154d61ffe0b0703a69581d080c077203bd03c19162d57b60f280fff2afd21e641f3c0f9f03eb23ed8aa6a8b1602d401f4520f353ea3fd284b4058b03c9cabe80f4eaa6b05a807a703d7d0ce00f4f07af13af43d4420380ef80f0e03c4353f10ce005a89ddd0f4e23cc01eb40f5087742aee555585bd0217ea3841fe0aac61fa60a200f5603d603c9cabaa7fa616dc425ea8e1074d07af154910b50556e435f219d41a2c11cd2ae51182eae0416a0aa38d56e630b835e91afe971a0339019e0aacc6976194e87a603d423d3c1d8caf382a02a16a00b740b6e2a8e355b90f5287aa43010301ca3100d7a46bda1af91afc94f243d2219c819ce06750677010900d0a0691034c034f81a9c06b5036601b501a4e0d36068b034b80da4069e230104734aae017a107a3b56101e8c950c0266029585f94100d0e0621464147e052103d131d3032cd55cc132e10a00657a31180c9cd57817d2a11900b82048142ce059282980147809b8906a42231539aab8a14c2aa7555b429e555a5a31267a2351954725f4a85280657a3119c28411940c4c2ee2aac1067e0342833be30e41d600f0207d4aa8b0d7a435f235f90ce40675067701a441a7c06cc036901a7a0bfc1d380ee80f5e03d683d383fd28f4faa8f0489429e214700a3a091f4657a2e5e34bd180ea0342c3ea7fc3ffc0f0454c71fdd0f5eaa6d05d647afa19c00b78553642f28d5f50f24d470473da40a573bc3d3ea6d554c9158c55113fd3074d077381e50aa468f5e03ba03d3c0f5b549e1ffe0fee6a6d07f987ff83d7da9b43d5e1e9f501a1ffe07ea47dd83f5c0fd2077e03f6d500a3cc07fa5aa228f5e07a79501516dd54520b783d7e0cd805101a8307aa9ad587a8823281898193e86cc4366a367d0ce40ce7033c01a701a7e068804f72120533d084722a7354fda80b1073083cd4e382d454fb9af58efb9af587a883d303d7da1c006702a75223ec235c05ac2305953bc95b140c6142e0a26028a01e91a1c43d1e9d90078a428a942959dc94bc21e9e0ee72a5385ab40ee854d543d681d38a9b287f803f4a16f2a0355358a8e80f5ea80905a8a91954cd03ab03f5c0fda07e903f735019a9511cfe1ebed4ac2a5b153151fde07f8078fa2deaa035530d0b51521aa8e854bc43c8b51e50848085f1d2b876eaa02351c10f248424042f8e95c76f412290922075c075f03a5916f4546f42120217c74ae1d22a950074e07af01eb6a03416a2a43c19b00a720a770a34a1b410da28672067381a140d620f5f43ba152400eac548e42d402dbc28f08b7603f423f3d694cb554101f05bc03a7151d0a8ed48c2a90cb5eb2a4383d7d0b781ea20a2151f6a90854821ebf05bc19989478a3cc11cfd7a8c8b7a1acfb4779ebf032792e341ef334bb07ad2a03351c03f6c3fbc0ff1501a1ffe07d643ec03edaa1743d78a84007a503d701eb01ffe545a453b1518d0ea40ea6077b950b83eb47fa50ee80f2703a683d381dce074ea46142431e61877087ff950a0a86889cf0274814c80a6a0a6f07aba1d380f4c460b03ba03d381e4e1185481d236e80e9a0f46436e01c680e380e5f211eabf283806060108068d2080ba887aa5d7d017240f52d1cf07afb47ce7c8c1d3aa194323a93d41d343fd287742a15a1de80f320f9ea80d0f2707a703b9e9b8c27380e9a0774077383c9c3fd2874e07a7540683ba03ffca83684e9179c0f5783d2817551ffe541242ef02ef80cac075e2a058ff7879381d380e9a0f4e03d603b9ca80c7fa61dce07ae03a6d4068657a18a4d0943d580f4c523029b8a2c1c0f508b1629ea2285c0a70053129f103d7d0a200a1f028714fcd5e70d3e3a5df359f44b392ac9201a8741474323a1d0db40dba06df81bc00db80def173b8d03841bc1f0668d128f60ce053d5447d8259c9b40af3869eb338b18d0004452517133cc879441e5db654db83c554f11191c067029e7223eca6db495a0f148967028a936819c3c0ec6671631a00088a4e209c5d0f5f69dea255c12ce078a476334b8e92b54e70a720078a476332a410848423d4d46235e91af686be43390339c0cea0d4e036a01a881a2c06d20a0d9323ca5de0f4664df21448144e07a447a3ad2f87b240caf5a30218d567442a1c201a8741474323a1d0db40dba06df81bc00db80def29c7b269876354e348c0a1e2a35188ec646bd235ed0d7c8d7f43c5219c819ce0675033c12a4173a2340e02442243d75ec0d4e036a01a881a2c06d20677882c81e8e87aa43d22f64a35754db111f607a86935a26da975cd154a5e08c8e03d4210010f14d321450b81508150e0512051381e911e8ed33e07632d2e020749b28211ea36e80c021a8c436e01bb81bbe06f2038d01c701af48d7b435f215d115ce86720673819d47afa06c506d701b48090cc9ff420887154700611ba09128b0f297b14bdc847a9a8c46bd235ed0d7c8d7f43390339c0cea0678033f035380da80d270351034580da40cef0a0d8f64867149027029e232bd146d05faa60c8b0f298ea1092553ce78ca5f486010d46235e90d7c8672033a819f81a2c141b20d0128e81e8cd2ef24db240350e8286da0378038d80910c148121f0ec65a5c11844a5f49a8c46bd219c80d8a058422bc840e92274ead68c0a8538029a427482124a909a320d1a00a4a141b2937128ea3054718693dce7410c22086e2635419e83d301eb00f5c0f56291814b841d8c895f058790706667c227809680b1629452285c0a840a8729672109084bc528703d523d7da1740a26028a016100f48cb991e8f423d4fa226ca00c020dba036e01c701cbe348203d521610a53e0f5f5e60936a45cc82ea407a3a1e910f52cb9642928239c08ca52aa429b047350d12868a43390339c1a7c06c40351143c0a1de181a6a46c6315ba181a151a1c8a360339019d45efc068903544e34864706a310c0405ad1a32146201af48d7b435f247342f4286720673819d4689486c50693834d81b5c0d2e03694a85a93da1440a4f2842419f3b09780db887aa46dd016b41d0c3aed480686a3129e4d30e1ebe8670a0df05102134218043518ca0946bd256990ce4061103628161030d414680a78c9b882895256450b829bc0a700539050f014340a200f4f03d703d580f4c0f5f4338141bd160e52572688a54318434e7428c9a41a21e9e07ae03d3147280f580f5628f9948c0a47685460543012d020d086f646f7a36e81b7e0e5f074383b19934c0f5f6826b36a4724e9f435723d18ca917a257c934c0f5f433801610843439d02622228980a29399a0cd943822a180ec647a32bce03e889a3f2133836e8201a06dc038d01c709b408b7e1d7d01ea5a4248c8e0336109a116be1b7f4d46215341af48672035a9462022e25e86a1c00f5f5e60908f55c980a26028a1092c0ae887a447a3a1ea90a9a08e702329446114cc11cd4344a1a291a2c868c43390339c0cea0678035a836b80d7c0da718b2059484e7013a009d2053a053b014c80a6a460b211ea18041d8c8f4643d12bce03e889a3f1ad80700c84ce168f46dd040340ba89702038e02df80b9207a95a4101ea916ac373d68e783d7d6a4692506f811a8c46bd31a5d0ce406d47a8f042428d12227809680b1619f3a54300f580f4647ab01b712e022fca06dd01ea9201a391e5a61a2d5816fc4b851d76a53c835180f5f68d6213a00a740532029ab7c08513014500f488f47447381194a230aec248e6a5234342d466d139c054502a1054311eac07aca32907ac08c283b191eac519242a302a18a3144e141ebf518a07afa19c09b168a26028a518b8583ce668587ce66833649a69ec951038244b44f11ebe9a8c4301032580c940d7a46bda1af91afc86720673819d419dc068506a701b501a4e06a2068b01b480d3c11cd28b01459d08e404700aae0247d73208530051b15949cc8214c0140e8505579a02639082a23fe0a4a1a8c4325035e91af686be46bf235fd0ce40ce7033a833b80cf00d4e069b01a881b5c0d16069701b480d3c0cef029e3451409d80a0644c3080f8244a409c146c051a0657a247d132e066444a389be87afa6a311af48d7b435f235f91afe86720673819d419dc06780342835380da806a2068b01b480d3c0cef08e685ed4091289064240a203d082a5119429801498123e88c7027607b49191ee642a206542608ca04814342a1a191a1c86720673819d40d120d1e069301a840da00d3f036a81aa0738a510445270df58657d43b0244c122535188d7a46bda1af90ce40ce7033a81a141a9c06cc0351034580da4053c4813828d8195e9a56123f0465829705d545f7831d8282c14f1204e1ade451b032bd846a39dd123f2ce80aae1ade8286c79688398d52e74c419a819ac0a670537014e414ee14694aad01b410da286d246d3219c819ce0675067701a140d300d57036281ac40d780674035f034bc1ebe87ad07af14218a156d0b4a17f04b40a90cd8da85b2227809683825579c01ea11e9e424321253cb087632161a317446b8a160889e02c43f98a3058ebb50b5805859d470b9e2257509b45630d15438c24d8d685083d3ca06c8ec64583cebd82c404224230431204453ad14dce85423c9d901c610763342545e713fb2080085d6454b81530081448180f191c6103c523d3ca0de896705838e98d9a1aba7d66bd0c2e0a5403d3c687cd0790e3081e29a0de8967179c334359c58cc8f974d41b4179c03b19a06c84b42121909280f5287aa45ab3523a81ba1d38a09a4d8d43a681e941e4e50610773941909b781ea20b1007ac07a7478984af941711dce07ac07a7503987a701ea12ae20ee703d6016109bf8842408ccab9cd1b7441b4083ca1cb00c03087a12ae096708342d2811bde8dba06df83a1c0f4a0f2703a683d381dce07ac03c5340e40f50cd0826dc0b90270a41620109f08d20e9c07a503a693fb111f6460b0200212299f1e958f177b83b192b4c8f2707a703b9c0f58500f03d4255c46e6a34375cd98f3041b743a85437281ba01bac06f6039603a180c0205d45a8ea15d10810081f27c6a12a422742b18161c061127fb216409b548dba038481c380e400725073f13ff875da9e9102d6046ba5654180495988ca642d60317c1e8e8a1e27354755a2838ea1529508d7a435f219c80cea06c50369051a60a953b209f1e85400ac78bbdc0e9c0f2707a701e299fc24da10f510ac602c283b190e9c078a655d93ea49f988dba036e01bc81cfc4fc317e18243d83328ca643008ebb58270c8c86afd072c07430f6380ba8c1381d42a18042a504f8e28730400424521b700de42fc302442243d9f5c4fb5022d21298107e08164234146782452329d0dd48db70727032f80938172208009c6202070f58574ee21fe080091695ab80d7a52808341a1abe0115010ec0dba040b21bc8121eb47d1eb2a23b882700def5ace8ea151b7e05d4430083a1ca1cc71840ee8074e9b1b2fc37ad14df908b5074e07a701d349f0e07749b050a7b028a828980a281c6148c2a1ea10ee807ac07a321e891dce0f4743d231d550b58450743d533d8d29508acf02b4818581af48d7f4339019e019f4068506af033bc101e8472047fa231c0870cd5e194ecf584212046b98d880671433a219c80cea06c50369314e82eab3c049e7c86714673219d10ce40ce7033a81b149e068cfb035881b081b5c06d2054f02b1c177eb1bf4617a307c195e8639193088480224d3cb90d8a8d8e4339019d40cf206ad0a2f0175515ae8a9e05dfa203d08e404c40a3ec5458244a17559e1e8a9e056382efd101e84720262030bd183e4f13433901a1411fe88c7278c032bd1b4eb1a5433c02238b54c18e464c2850546c3a33b86a3c1ac00d8206d019300caf82eab3c0d0ce406c103680c638177e85580617a307c195eb261101f0d5718c88ad786bd21af91afe8672033a819e00d0a06c5068b01b4819de048a4407a11c811fe88c702e2041a962b6cfae0f4a0f2703a693b19142e053907a701eb81dce074e02eab3b610f0a0baf05db01db5299a84b40362b36810ce435c32a17460b23a501ea90f5087740763336818af286c54339035e8687c3aed609c216b095761e2a12ce04b40ec507ae07a701eb01dce460b03d421d380ee80ec6673fa28980a281c6143d223d1d9cd4475542d602d789d2e1079083991e403cbe11ae274c2335828d286d04368a19c819ce06c5035881af0091285d547ff818650c1c0bbf42ac117a115ae85cd457733eaa3afc77e82b4852a10c080d7a46bda1af91afe86720673819d40cf0068506a701b240da80d1f068b01b4819de146923c3a409d0a4c478820d5474a25c2256990c224e6e03c532aec827035244a54235e90d7c8672033a81b140da414690c3508fb273512bea69151d3ca54447356a968d1648cf343e8244a3d1d0f1487a443d603b9c12be462e60da106f493104e484339019c41a3c119920f2309449b4c474b4340233b80d524e4a029e3190c146c123a5dc30526052746398244a19f80d1a0d4e036a1079123328674433a81b489c6885300293029387320891f4657a32dc086c08c7093504894813814f1195e8a3617c2891fa11eb32ea0b9ce74198d4086e20bca299c14dc05390a34a556867c4845244433460853b91a02510410900e9c0fff178f07fa59bf08f2703d3137e41d8c895f07a7016189bfa90685a50237bd1b740dbf072f839f83e86b92747438b9309b602fbb25ce81ea50f548f4745ab011966dd5368183684ccf20fab9d0858b4dbb879383d380f4c34552686b36f1160e0adf179c2e98d9bd68a7719f11469a6e501e295ceecdb7036ca1b711b7c9f4e43d22cf8883c886da06dd036fc0cfc8cfe4340239ec1d0c073003390339c19dc0ca665ce81a240daa06a9031083d1d7320851a265d39d084ab829980a6c141b6686a1a251a2e8672067701a601a5e4dbc45839363d9af536843c5412d172cc161a6d2c11c11a6c397e6cecb9dd9b3686dc453f015040a8a0dba8c5b0a8608342e49d3e868def49ec2fb29a502e94828a0e49d973a7d0e9b461a167142890743394ba28543425b828ab3b4a559232380f5d3636724eae473e870ca7573babaf10db286dc4fa721b681b740c7f073d83a18450a1966088a4680943d0f2707a713445139e04e8029d014c80a6a0a6f07a781e940aea4d7e08c2a1e51b86c2b18161c07ac08c2a1d340f280f46477381e899ad8078a640aabf0d0db8b6ee46dd11d287e74c52e11f64d59669201759723c8dba03928397c1cfc4d5a22838ebb58eaa060107a3a1949194c8bff29cd4d4f194f118566920e4791b7407200392839f8194e879426a23352875da85ac03d530fe63c9c180495988ca642d60317c8eaa3d1e163c4d241c8f236e80e4a0e7e03ca03d190f44cd271d76b1d540c0214a847a3a1949194c8d7a462f028fc18be062d03390522038a887a9434281e9108491d360b58450763ca87aaa68d4d2282d634db83ca11d280f5485ac1d76a52a195e614f00f5311ae4677a19e01afe14a81d76a16b00f2845e30f5507a507a781e52686c171613ed2e109a0e85860a70acd1c7634109179b4dc340f50874d07739334d0a7005390298815d40f584ce64763333548d0004452679826f9132eca2e1d3ebd3f834d234dd0ce40678067b019f80d8a0d6625d3211490c3485782517842a8763331950a1a0a1e0653a3d190f488f475a2e229581b740714074302a390a420659463fc22782868287a33f531d9995a87ac07632175512be41b4230f3086899744ba648cca19c519cc867443390339c0cea06c5069b034b80da4155f04cb92e9e2e2c17550cfc86814339019e00d2a06c804cb8557c8b8a861a45f78307cb5143b190f584ca2453b8299828368689433901b1482a40445943d05d566478e95d974c867e4340a19c80cf0069506bd01b400d9014690aaf82efd0c348bef03088307cd03c111474facc83251711a0082e68997033f21a050ce40678036441588533829b828d2955a0368a369908a48ce70677021b81a6c0d2f04cbc15983d6131a198e4895f1d8d4c5a42ba931a81e8c878a64bdab9dd668c1e8a0c22086e8bff4c45262d215d498b8842407a321e295ceeb34603d12cf8828d305e61e8cc8c00f15048a43b121d9192f6b3b459fc8b9dd15be06d9436e236f93e9c86da06dd036fc1cf60e860398032995f644b9b7a4d0ec665f721090233284251cd9819c519cc8674433b233bd2aca06720673819d419dc06780348834f81a9c06c5036a01a881a2c06d2034f035fc28d2423d6608b089d18fc0640032103d190f48c15203d1330751b74bc5e0bac8e5f1c93a17990c420c5e1cc823d1d146c0a3708352be14657c17591e8c87aa60a901e8997f2314b43d4a36e81cbe39274fa1a188418cc4bef03d2267a068b8064107a3a179908ca0bce04bd09efa0e5236e8724e9f434310818b00c5c0c660a4401e9174fc6b7a8c5c860102ba906f4836841f502eaa175983c8c98819f1109440cfc8cfe467fa1a010d0286720673819d419dc06780338834780d4206d5068701aa40d900f4643d132edd97724ab803d22c52d1b740e5f1c93a7d0d0c420c6603200e6410bcc853005e703178177e8f4745f7828d88a0814165f588dba839507aa65d401ea583948dba1c93a7d0d0c420c5f0316018b81e8e948823a5b2e843d242d5a12e42fbe58d4229d114c9064021b14baa1270d0e84738e6415dc285308c8705d65c2c8ca782480597e40b52e5914ee382d28d308e702928545c971a8672034481b40239a35bf738906850362824190c3491cd43088203d111f287a0a72d3be158c0585258f81eb00e9a0ee725aca109096e43aed65bb3141d6b54c74a82714507447d92d1482728d220c020c060a54235e91af686be46bfa19c819ce0675033c01b141a4e0d3606d7034b80da40cef0a34846b80f14c13003d532a1492f43d1a966ccb4665a8b1d282e024b4f57e18180609852d348270ebb6723cafd06b5514a843d4a1ea982700d7a43390355e59251e24763412298e944aba209828f1c69148601047b011e04cbc0492571da29e82b6289b692ed45071d76a1804295087a943c5235e90d7c8672033a81a141aae0d1608e691d340f48cb2203d521538155e2b5a8e9406421a0db91e82c812aec0f58074d258c878a88502f88a57d03b9c96163aed657e216b08e94391e46dd01c240e1c07200392839fa5654180429508d7a435f235fd0ce40675033c01a141a2c0cef08e692b491b744af3723d3aed42d607aa842703b9c101e8cef433c035fc2950e8260c020c060a5421e291dce0d7a46bda1af91afc8d7f43390339c0cea0cee033c01a141aae06b806cb834580d680cef08e692b491b740e86256b917943d54329d0b580aaf0e1d21988b11c39f895988ca642d60317c8e963d1e0c022fac0f55107903d52beb195860ee703d22797e16ec17590c842ee35af1a11f07b168bfb031642df847dc75182cd1179615fc190814ac1f4346dd01c503de2f49a9516842403ca01e941ebe8f2703d701eb0954b2a9a080a47980eab04e9953b0f4e950d4aa247a792a388c2c3d3c951c074d077383b19161e0f4e1d2ba6a311af486be46bfa19c80cea0678033f0345819dee3d674aec13735190b1619f3a48d9c8f41e501e4e4a7a07a703d7d8f301ea20c348611060f8265c195e90a0429401728082a0664431d098f8563126f894304a67454781d500ef807ce07e301f901eee8fce64f9a273c161e066c1a340d190283728f694c8078a59f90ec68244a227809d20f5f43361294d145c051803e683eb80fb20f17581e26a311af68ce7069b39a783d612921080a075d17eca6a311af48672067b019f8161f17d61e9c07ae077383d190f14b03c5a5a0d1a068c8141b20d04a3aa0d00d1b9733686020d46235ed0d7c8ce7033a8349c1a6c0d2e04cb8d71e0b9c10582c0c1a550d2c8d2e4697a19c819ce0675067701b141a6c06be06d3018698c907b1e14cc141b43452345d19ce0cee069b034bc879423ec1ebe866c028801d3493de49f303d283d38847a860103d7128280f592826139e3d1a35188d7a46bda1af90ce40ce7033a81b141b5c06d207a323b195e701f4446dd01b700e380e5f1a4101ea90b0846015f11040042eb22a5c0a9926a209d2095f24f3a2a3c0ef807ce07e301f924d3527041e9c05d5611ea180893ae8c17078383df9161e14cd4364219e0835049880340c1c883d706a311af48d7b43390339c0cfc06850362835580d6249a6420101dd934848b0f02d681578088a33b24229215e030d41f341f5c07d9937909b603d2c9b682880257c847ab9334d46245dc6a743b9c080085d664d122a3c152e054c03aa03f180fc80fce43361268d934c076857c39459827482c3c12bf070692f61e320f58497d03d701d340f14c98c07a703d7d0cd805102134218045e700ec65c8f2dbb884ce36fd46dd016b40e3834820f5504e904af816181e9d26060d128d164339019d40cfc067408ccc1e4a0de906d01ebe9a8c8c3d08fb03d7497a83d61225c1ebc079407a792330607886010793816101e9c486245630d0ac1dce1185076321d34926089260244a3d7d0cd81a8c46bd235ed0d7c8d7e46bfa19c819ce06750677019e00cfc0691069f01b301a4e06a2068b01b480d3c0cef0a0d8247d6714c1a003d1214880b8a07a9649f01ea962968dba03790e7380910c17f02348f478653a8f1c48e40a8e4292029580a5c07a4553b819655e04065a0657a18d60bdc3d7d1dce066c060386a311af48d7b435f235f91afe86720673819d419dc0678067b019f80d220d3e06a701b300da80d1f069381a880d700d16036901a780d680cef0a0d8ce29834048e702002f4990f528dba036e01bc8739c04884487a231811bc48f703d5305fc1e8e84ec046b04094102c87a44413031be3a84122508f404781018317c41e8e897a02152df5891b43d92020a8209c195e891f4aae85058244a12290b20058d02152209c91ac045243d5210d87afe891f4b2406f0851b014f109eabd9233d10489420b0209c08280452421b0247d172c05a14325059ea46003c9c1e9c48c6918b06f445a3a05c8587adf683d4246140e9a0ee7209d0ec697821228c4a94048a6450abad9915a04884487b22ad11dc0492437b237bd1b740dbf072f8e49d1d0ebeca0de0c61f80470400446b820590db2b346036d01bc052ca243e46e42e4c82613d2646dd01b700de40e5f1e7021221121eae4c212d1f83844f03c9c1ebc488345838e4796ddc14560ea0250bd38aa0dba037901c70910807941d5a871105c0a2a3a0b0ae0e20f28057507a78cfc890c4c878532f320c908d4060120118488a435a164063da46291777ac79c6e183fd523e1a1221121ea91960a1c7bc9e93236e80db806f206ff039e81cfc04886430890f88cd303ca42e216688260c5e50300b5aaa425229e890b0aa3441bd48551517a28fde90c329d112e08ee10b52a27d0db4070503a0871d80cb28cbf7d7f04005521921050a5a089704770d6dc102c840e08b3048a4653a1249545e86f446f7a1b681b7e0e26074382a390a5c06595f5fa315d785c12290920265e4300846694a5ec1300b2f92059904c8dba123790388653b20591b740ddf0379039d80910890f5316011a011f4a2b91190a1960af3c3eed5f0ee08e839318b61e9e0ee703d12cfc80f50c79807afb1f180f52854e23f6a29e8147e052205230b8ed1e8ebd2646dd01b700de40dfa06ff01c800e4a0e5f073b039f8889015e74244304e0179c08c61af5a180429508ca646bd21885d22d1f205de83d264e2821e911b7406dc0379037e81bfc072003928397c1cec0e7e22240243d0f54c138046f02abc6bd686010603052a10ca48d7a46bda31980ce40ce706ab8349c0d440ad64282ab3a04c74122909208d068c5247a402e2812294ea20492437a21b681c4c2966151d47b9458383d3a3d64e4792cbe1d404e1f8d6381b7408b746ef8225c11f4c68902ea2173a3ca41e508f50479719f907a8856311e608f480f4f8ea30ca7427401e891e9e0f5f4291029188c5206595aea0d7491b74f4f2158d1d265f0e688a2f6a241a62820ca742e20171484fa19661af486be4339019d40d8a06d20a3498258274c139846395628244a32bd0c520a4e1cc8228d8123e847002e62f108c12a41e40d8a86c646c7a19c819ce0cee068f01a540d240699069f81b540d524758029e31dad0c2276e60912853c5cc821498149c091f62a2a32bd118e04fe0627025e827ac1b410da48672033a81b140d7c14a8186d0530051b8bc74657cd7ad29508d7f57a5b44a85bbc12d8aae1ed2a22ea11917a6c14363a04dbfdae4428798b5c166a2f2c32380c0a0f2703d701eb0846c0fff07aba3d5a39fc547448341ea18e6a84b404b381d280ee00f1703b1213a40b10f7b60f4c46ac44e70273c09d004e903d683d781e9e46af03ba01d340f28074e0653aebb50b5c078a5ef521ea51d8c8f4643d131a0c7f2035d823582c0f114f60a7f236211b406e9c470d436d01bd0091485c402e285938f8c41001091485d64653a1b800dd206f0038101cd00b8805c5032cb1b907e14849246dd01bd50e4a0e5f06db81c180e8a46ec444b01154102ca25b446b813840cd28c8602f321555e9ec1001194e8459421d0205908f40486459746d482002329d112e04782362a1165090c86fa46fb210e8165c0dba036f020590e4a0e0f02d3216950cca084709cd0db6436e236dc1b7406f923638cfa57e14889721190ca742e73f6da35984008200212290e828742474323a1d0db40db706dd036fc0dd206f9036e037bc0b8a05d102492225c12acc5f308b346a82dff05a86b570c6f1674080f83c521d380ee91a86116c8ca74374a375d0db406de03a081cb5ba7c3d780e9a0f4f02c28d6ad0b50469943ca427683ca104b6348435ed0d7c8ce7033a836b80da411e9195f468b1d76b17b50b5c46830ed507f142d735ab872b21cb10db40dba037a01bc9ef0440357a5cafd01d0d086e0308c5f787ff83d5d0f50c66d4338a33990ce886720673819d40cfc06c5069b034581a5c415204cbc1c888cc907d40ee807ad07a781e508ca4111502452329d1ebe85bc232681e981e8e87a447ab01e89147e345c46dd01c501d0c42274547231fc14ae403e0a8c0f5f42de119340f4d19260dec8dba07a3ad1703d243d5883441755203a861a45f782f3c5dfc12251ffe046504638c5740b62891f4407a2e58111c12960ce206d008cc832bd183e061a62a2a11c9d2f4239c0a4a119d0903398974c706f6038a03a18829ed6c60e828e864743a1b681b740dbf037801b701bde2fc35fa51edb5c990b0f04afc1bf82d6846645c7cb5005c5414de85af86a311afe8678067784665c73c1b653da0090f42442f5a90a8af5ce09683b1a0f148967230301e5213441091d274b9de13441619de842de83c5410544c7c18d00a5105420a6c141b4344a345d0ce40cee034c034bcd11c11147a14186a0802042a2179043a047b881682002122911ac0469247306051d76a16c00b5c3ddf0ed5055811dfac84856bc32381dce445c46dd037580dec06fa038801c501c9e0738074301d1889808e7b439f21d010db40db706df81b641bf60708038601c600e480e5e070b0379c8ade860103ba45c182eaa2efd0c0cb3e31af5074d03d301eb80f4a457842c50d5f80f508c0603d603d380f1494a846bd235ed0d7c8d7f43390339c0cea067803428355c0d8a0d27035101ac40d780d97068b01b4819de11cd0a34846b88b0489ce04e7813a00a640a6f07a321e89628cc53d422b1160c1e8eb16b42b28bc5d0cc4052e063b8cfb87e14b5e84583211f011bc4235028287a4862fb931830d2307c195e86621a1b1141c0f52854e0a2f0ad6a0a915a688c281ea10baa8604060303b190f580f4e1efd0bbf83a681e988a6e452644e70273c09d0053a053b029bc230ab57e03d601ea10f5c07a5199ca3d190f44878a6283b14f5084804560244afc2967d285c4049f884a97c5c8a3f046f03d1d8a8a314d43682369d0ce40678034281a3229f412250d8a8d8e4339019d40d120d0e2269091f9a128fc290b8805c5044b8bc61ab441001091484600230811881df40785078781df9121c07715ad5a2d781dfe85d119f4a31f82d341eb81e9c3aed628e21eb00f5087a5201bad5f86b1e1e2a0f5807a5228c100ddef1422786afc07a8628421e2916bc050d03d4a1e9167d285ce02960fc2908f83595444b8956a28281ea516bc1e2a8a06cfa608e041aa080085d64653a19880cb00c7e02e70fc290b8a093f052f0d5a10cd28408083c8797c101e878a42ac8d52c15ae8a9e2265abbdc184c089710952179988c68956431704624165c08de023e02778132c09fa1a8fa3d1d89a206194362a36390ce4067503448343820d488c711ff0c1f189322bb8794e06d1482a858082eaa18541e8c86144447817d8177ebe1e1a3f035e93d1e1afa0e9a077403d281ea10f4c4481223481eb01e9c07ae03d4aebb516bc078a6255a2738139e04e807a321e8988eebc5e0bacc03742c5041e43cbe4470421208dc88260c49545ef8bed888da8bf7224b0329d0cb285c842e7019a50a7c997a197c329e09148ca7516a8194518fc065945c781249173c04780487a1bc10db40718071f81c90163c05a542b0a2098407ccfa50bac8c7e02e7019490ca2bf0a45ef82978226511b60bac8c7e17f0219490ca28bf705efc46d847d904b485de1ea60bac861502f3267b4304c329d0c0206524653231f8197c196608008c7e02e7016910b4c88460ac3435b1aff06dc0379037e81bfc0709038701c800e4a0e5f073b039f886f489ce04e7813a00a740535053783d380ee8040043a6846150f5087ae03d281e980f44858a221481e295f8604884487b04c15b68047a0fc1a1804163c081660c581bd14cbc3584021d01b68832e42c243748389a163c1759230a87ac03d303d190f44858a220221090235c86714677a19c80cf00d3e0364835fc29503aed45af023f80f52afac5e8a0f4481e8ec3f9220490fe112ec05f11e8984f8832d018b021928bce0314ba44a1c30ebb516bc07a957d62f4507a2443b421e40171087f08c7e7ebb0400424521759194e865943a0a1d091d0e86da06db836fc0dd20702038f01cd00df207060737837bc7a8243d802f32428c8796a3c2021d011540924881645cf014b42c84255a091485d6430a8178017f40bfb030910f2d47840455024921399129cc55a091484da5a6e0459824521759194e85f10864a13095eac043a21da819650e828e87436d036fc0dd20def022ca225c5f3a124a0b2cd612080085d6422b022bc875a840c02f884c282eb30e690bc022d545fd82fdc5eac43a15ac4a14b81d1c960709cd0ca7430a819650e82c392436d01cd030941759194e85e64f70a428c18fc43880b11a1d050e8486da06db81c080e0c0e6f026d2f50414f4139a0800841e132d05d64300852a15f580652465321ea50c800b5e02f32d12818bc3d1e0bacc33d43008beb00ca48ca64320019080bcc8c5e07a701eb80f580400424530d6508c0046103a483bd80efc8eff43bca3bbd6b1814a8428601dc51afe8b5e0232819e05e94d4020f5094a846bd21af91afe8672033a819e00cfc0d16067781e948694874d08d7434883a690d0c0f4c078a60982bf0c7c263b1a11f611cd03d4ab9001e8e8b5e6895074d2183a10900f508f4e03d601eb80ee843335d0491ae820021e947f3087a603c5216288580412d02442243d0f4887a9446f011e83f069079040b21bd111ac04680208010380db4080f47a3a1c08082a050c10d22175918cc064002f32a27c214642c303d12146886122fdb128aa29396744299c46b051a60ee80f4e03d601eb80f5087a51fcc21e9885e8b82945af10bb50f52850d050f01e911e8e8642062f865183c5304b40f529e5f083c8153828bc2b5e0bac8b5e03d4a797c20f2354b17d630b740f4886421771a194517f62f56062f8fbe4b5dd0b5528d286d143692339c0cea06c2035f42d08c12a1b150ce40d7a03608203d0baa8559056ba2a78177e85f602620c854f70c29182b968a8e512a845984eb84da8653a8f1c32cc23d9af1cf6397efa42b5447b036e80e12070e039001c941cfcd78e194ebd8e4b80836e80ddc06f203848385c0e400725072f839d81cfc09de058f0d610851e42994b2f90a814576395a091485d445c781270121cbf8505a3a4e882452329d84fa049257dda19650de886da072b01986144c1001173c04781ac621695102ed766080085d64653a1751197c10c94328a17c4168e09f71ac62205c237412290e828e87436d036fc1cac0def27c305882096a3ab9cf181eb084d887a50aea2d2cd0a8a058473d30ec65b25257510a8ad2ce795cebb61cbc8e5f439821b681b740dbf037481bd81b7c58fe0968170167cf2fa65c7d1068437a21bd91bde86da06dd036fc1cf60e5f0743afbb835ca1ae90ce406750338833fdca45091dec745c047b1cb3e706dd01c701cbe2e4c69052e9446dd01b700e380e5f19f3aea49e86baed8338a33bd0ce406780366035fd725c1815ec7c20bcaae41eba116c17590b9c0c7e0334a309820b61942843e94694369219d40d7c14a874c741bf4300819491cf68e7e436d036e80de908068342ef420a8805d445bf0172610ad07d523328671433901b160a941ea10ae88ae742a682ab8841239d04308821b883ea8afe58049199822282c190d6086b143390339c0cfc0ce668e941e120fa907cd73a0c1e4433f21a050ce40678034a81b20132f05620c2238410c3507a603d683d580f44906819f1107910cfc86814339019e00d2a06c804cb905620e5c229d114c843668bd11994338a33990ce886720673819d40cfc06c5069b034581a5c06d220a90265c838e07a603d683d580f44906820e403d19624c186a0a5cbb5e83881226132e04895ce821114739810b63db541bd0d46041e42332e58e1af486be46bfa19c80cea0678033f0345819df06a614ce0a6e029c851a52ab406d246d3a19d40cf006740346046659c541a691a6c86720673819f819cc119972914137295106110437105d10ce40d7a0d46052560bb419c07ad019461bfe87004380a1b681b7406de0378038980e4c06dc06f70c5a5e64410010e048e06438221b681b6e06de036c81bd00de20e270394300382d54151848fa18d45e042ce80aae05058308821b882aa04525d0a88a78362861a822281149114c84361a3021054082c415f4339035380d8a061a42bc0307c3e2ab3e646b3214c00cf00d375d8f0489434481a540d34091f44cbb9cc9d23101e822286815183e186a0d0286780364061a8308861a8313414c82e506648245212c00964124a3572d0f60baa85e902f404f88200215d115ce84113db339ec0a79048a577a223bc08f20a460249302ec0dec8dba42d507ae1efdbded8ac187a986bd21af90ce40675033f034582836f7be478e23721792afbb82c801d340f4c07ad1fca0ebd4807cc0fa4300818140c080c0602b482b3838c24104601181eb81e4e0ee703d60f5fc121e84885a1f21ea911bc046a046b835ed1afcbd614673833b80db406b8035a039ec0b1a065246330b3f82eaa1ff81ff4078803d00fe58177e8edf46bfa4110844d03d40f5807ae07938fe5a01bc32380a2a2eef58f681eb01e4e3aed42b301eb8806e889e02c503b9c0baa87a51fee041e40f54c0b4429c814c40a680c3659f781b150d8c8d8e43390339c0cea0d7a036801b5419ee40c61758a7b600bec0f4745dfa183881900caf42e50dc04c764313816fc197a0bac8615063308b58195e865a205d81e910a180f4742364047863f819042910b43b114aa235c0aaaf4a280f0090f42442237808d408d702360f5851e8e86da073d9025d14ce1469436821b450ce40ce7067b01a8843488c6602e20166045aa22954214231fc59d01e92186c86c54363236390ce40ce7033a8359c1ade0d7a036081b400daa0cf702c69020c195e85ca02d0a31990d241755183e0a3710d22319846a485c2032f210a1189c04155bdb0ca7437821bc51bce86da06db836fc0e820e4603a0100652a1895a64a6a842a00c2206194362a1b191b1e86720673833b80d3406b0036801b581abe06d50354851a474e8404e0e18219680a3a0659429e21494768e87a44310943a8653a19880a5005ca032ca19910c58c64e18be0488576aa3799804685f0036f017f01cce18261e4e3f9d4647014545ddeb1ed2018403583d601e95fcc41eb00f4a07ae07738f8a8763422780b14401c43009008c121e848842350235c7ac286da073d8166065341bc11bce86da06df839780e8207405f733aed5fdb01eba00c49979feac1e947fb80ee702eaa1ea9155e10790f2f82b5d153c080f5ff8051a4186c86c543390359c1ade0d7a036081634177e85f61758a319817ec8987020c813102a182edb03d22997863ce0caf463f8ff540cb40488446ba29582eaa1b410da286d243390339c0cea06c5067d81ac40d8406be05dfa17d85d628619463302bb817ec89877a570fff02cd02d990d7286720368051a5286412290de086f146f3a1b681b6e0dbf037a038fc1cbc074103a201b900e800492458f858ac4ea2bfbe446b8f5846ab816797a2b05d64653af8d44df205e6432ca18f80ba2522a0baa8fff0305030581e0e06194362a1b191b1c86720673819d40ce206b006af81ae816cc8aaf02c0a1100101e8b7e0447815f92a167b3e0f583f9608c381e940f5c0ee71ef68ec688c381eb9eefcfd6d7efa3f9008c3bf8a97e1afdc51b6c86dc4b80a1739fb2c3c9c0f5807ae03d283b9dfbf410010de4090e420e823d87cdc840c20193d3e1d8d0670028a82e1c194ebf6c1fb88fdd02c4686157dd7048a4653a2e79f384329d5f8686dc46dd33e89ee28659863f017387ec0afc346db21b712e028db706dd011580df2108c7e153ed80392839f86b0885960ca30f271fa8a2a1c0a2a3f201fa00461c75dabddf1ef23e689fa2a3eb80fb23f4b07dbaf791f34c1229194e8615033802e1c7cc2fc520f583f1e5fa0219c0170efcfa0ffcbde67cd3048a4653a18547e28afc34216821580db28db6436e236ed1b7c86da06db836e80dbc0dbf037801c881cf606f903a281bd81d0c2e94439081cc008ac0458058fbe4587fd2f795f34cfc690ce0066e066fbe1282452329d0c2a0b871f308f9a17d7c3ef81f39219607e148dba1f84211a80924becc0de9048a437b140d82002377c0de407200723839f8121c8b1f020e8fa617c6a3e6e4a44014b0081afa560b8a4f7e0800848a4653a18547db68484020e825387cdc840d1f75017100cb2becc0e8306151f66017591c7e0e5e03a081d10163e3e9646dd0391c1cfc2ed95f1a8bec8a45cfb5c6b1886f246dd3e9682002185411ae046c1f372107808383ec8452f025590df086da038f039580b18175267d28dba038481c381cf40e7e02770e74c0b3022d538e5040042452faa90954094f1f4b236e80de407090387039e81cfc090e446b811b07cdc84ee020f0283c0b3072ca0bac8ca75f47219a00ccc3e9646dd0377c0de40e7e0f70a19490ca28bfb062f85aec7d300598121d0400420e88fa830ab13f82eb2377c1cfc2ed94f70a23e95f7c194a08008ca75f3d0f9f46b18841d1f372f9b10c58065943a123a1d1b6e0dbf06ef037bc7c3e23ea0de48dba02e8ae948245211a811ae046c024921bd10db406ec5e65048a4653a17145e5c124a0800b4de0861040042068d0d576cc1815d76cf98d0c0a33315ef40f8a9ef5c1e207c543b7e5f86842d042b01b651b6c86dc46dda36f90db40db706dd01b781b7e06f00391039ec0df20745037b03a185d28872103980115808b00b1f1f228461deefc12290bac8ca75f19212107c6a05e6516aaf87c0b882fb21160a19650ba2065244a7113282eb218b849e216660914b58c4235012490b8805d11095229e84ab4f4f929508d7a435f235fd0ce40675033c019f81a2c0cef7c273dc309150a670a34a1b410da28da643390339c19dc06c5069b034bc84444225c7acf82875ea8faf03ed03e9d0fb8860505abb5ab821201e98194e86594743236e80db82fc308cd0ebb57bc83deb5ef40f7987bcae98e29508d7a435f235fd0ce40675033c019f81a2c0cef0a0d84224114c8886208d10790844ba638af30edf83d522d5c7afc1e0116ae1e225b701ffa5b6c3fea1f6e8b571f4d07d01d3187698f86048a82452329d6bd6bdc243d683d7d0f14879405ab816b85f8687aa43d4a36d90db8970146db836e808ac06f9037b03a187b8a065942e704230a06c329d0cb0cfa611de50360f2807ad077383d7d0f1487a5033602d5c0b5c0585083c8bf6c0f5487a95ed40cfc13e262db4437821bc90db40dba174a222b80b8805c53e310a170513814481e8e87a44c12acfbc2d6606c543632363d0ce40ce706770341c1af406c1036801b580daa06a91eaea2998149c34be195f05b06b9306f6039603a19a70c12290ca28e7b473f21b681b7406f403a081cb00924b4e142e287f18f89adb485afb8ef820021229108c0816440f811711bae86de03968d7b42ea412290db286dc436d036e80dd206f6045baeb6822e41b652158d1ca0914874050911cb5820021229107e08ee6b2d0400424521b640de8ba9a09128a27028901ea11e8e87a45ea7a307c146e10274623819790b843d45123f05d54657ad0550c6a0625109282efd3224bf62183eec1e283a6bda091284a1025005178583417590c2aeab6297ae982750ce95e12fe104a080086dc03790c629121e8488437aa37bd11ae0db706df820590e0c0e877a4f06701d7b0ebd5270c9550155e2eeb0b032ed5091129662c85048a437b01c501c9e2783092506dc06ef81bc8121eaa574b17853940db408fa46e381ba4112c087f08b30a566bad0621219305d6462f828fc219285f15e2b0ac61e5701eb9e8241b150d908672033c01a240d028f220f5807a507ff8f385113c04e9088a83d7d73660ee71a5a041e42d663a4e4a0d8466438c2078a5db6060954a18399b0362a16d116ce8f464339016400b3406951e70213301b743a1418a587a2888abcc18200217590db806f2071781c680e380e5f1c93a7d0d0910890f57260f338102c88460573217d02ab410010bac8408020882b9917fe158a0dd806f01a07012213ec611ba0f008b561dfd2f3807afad1340f14bcb646dd01bd80e580e861a61ad385e57c1b700e380e5f17260ba90690407a945ab07aa86470f245139c09cf0274013a4477af28e195eb3ee4368a339c35e41229194e918547a321e8938062fca1ad8040342d1e85d44374a5c080db407a9437a016a833501eaa779a058403d2812250f5c0ee703d605ab420f216b31e352ef7c0f148b5f08e68ef40304a8ec64a8621b150d8c95a643390339c73d806111cc3034980d2a069a036801a380d320d76036a8f0d9768204481da3953582eaa3ffc77e685ad05af847340f5487a94b808f0a5201a87414743a1b681b7e06e906f78ef40304ab3ef1d50a3b190d8a86c646c7a22dd0ce40ce70677011001a4c0695034d035dc1af406d0034701a641aec06d503548ed24786c09971d9c26815739804de48f6819500b9a3b4a177f048942eaa18447682064d5da38d55c137e891f57cd217e40b98397763370ca75a61a36e80e34071c1de8060951d8c86c543632363d365014561d7d019c819ce0cee07a3234980d2a069a034e01b400d1c0699069f835d80daa06a91da481e9177f617a107a3a17100cb286620296070c1151c8c1f028c828fc0a7887a25da0bb479d978265c7670864806238870538608a36230d078a5df10bf450a240a2703d223d1d77d48590760d07a9576f218d418dc2aa745bf828dc5b84609675ec3af51a4e07a98245215140a8439e31b5e01ea56938a3c71d7c2d2291c6c847a023c01b682cba4196297a107908ccba60858382c58764a3b6043d281eb00f5c0ee70244a74d42d5a3b6c0a862563c4324250c0c12acfbc21500ec74362a1b1929aa39ec03390339c1a3c0d26034d01b040da0068e034901a641abe0d76036a8ee5d16be2f4f1da081935768e053c428e814703860891f463383318089012894252a10644dfc122574e83b8f1dbc214940a7889be428e206f87ff8ee0c0c9abb47029e21474133e36be4e18250890aa006340b650fff03240ece80a78852804db832bd334e8bf64623015702d941755767086481d9d070792d3e853c44d3a2eb812f685280437a50b9d2ba4664304aba7d0362a1b190ce40ce7034481a540d32141b742507ae1dae232b81e0eed6a1dce07a576b307ac0e9a85ab476a88ec648ccba57979c260950d8a867203448506c7656878a42890289dd94417e858341494730c67aa091285300527814a0123eb3e4195f048943240dbc87674053c45278e62048fc19700a3887060912864d5d99214c0149e0528731905d54a090d55426ec18440a34124d091d9a019d31a46645fa21e2a1e8e87a45a39bb06854381514201a8741474323a1d0db40dba06df81bc00db80def03d601e940f5c1d350b5683b9c304aaf385d31a46640f14b4b31a078c628478e349c1589aec183e242dfc8c543ffc4a18182542d921b1518de06720326a1b40188e0caf452722d684eb0bf29c01c10016932122a150ebc66150e100d43a0a3a191d0e86da06dd036fd999cea150cd40a8702a2840350ce00741474323a1d0db40dba06df81ba40de00e36039901b701bde058475b3093638af07ae077381eb0759889cf027483d3c75a035c90f510ac603ca0ea8567ce4616753c07a51d63ad7ac5f0ee76e0f283ac15d61acf9c7634d72469801da6756888fb11e38d03863143ab95af58ead5d48c3b7d0eca876a450fb49c858b34a883c523d7d0a2015c81d56246b85d7e7a8e17ee309e2d5a318d064f230dd3de606c5433901a680d600d771b7e0bce01d8c963f1e8d07a51d31a10901e9e398903ca01e29478e20de18c503d7d0f52aa776939079c03c6a1fb9478e20de1a070c6280f908f8747e7a1431a4e441e4844ce0a4739488fb03d70ac781e9e079474f9053073213461733707ac08c28e8341dce3a4d74ed06da1b8f07a51d318ec68244a175514cc05360407a223c137e8987041b02efd160c84a1048fa125010de0afe42f693879d2e852f4624208a644431d368338880f853b851a520f206d04339019f9ca4441e4749c8a770a34a1b411b4e8672033c019f9cf6cc485cb1c10900f4a3a475d04271850cd85ab674843b1a082ad1820ce40691069f16059b9801225091498254362a1b190d9086720673819e00d120695034c81a042836399b1d090c0f14cbc07a85d0b8247d127e0492437a21bd50dec8def436d036dc1b740dbf1a3021bc01bbc0e5f1c93a7d0d1d0e08260487abed85c8e23ea086c04524413b4608244ae83d364c122573a0b35e523621470a3e43b19740484260773b25483d2907982a10289c38c287a507a3a19b127743b9c0f4a39f6453b851a50da086d24339019d40ce8067e06abb9ee8a5e874d473e4141b73df068943390355cf5bc797c739615b20d18ce2a0d528cee06c78c36981e2e58d733639d05364a6de8c12c12290db29531494e21b68129e8f0e0a520b97094b040042eb21854152e054c02f082f186a023eee11de0a57141f2e770f5107a242750f4687afad678aea4293c4df4c4cc4534e6b5142e07ae08c28ac79ce0c7cb5ce14409c70ae863a195f05d55cdb218281e0e076d43c8218657348095f0362a485dca341e941dce39b11d8d342b42c4b9af83c52257dcd74b9c57264e625ca04e4a5160e398147738e6900f4ae6960f748445137d07ae733d05d5430501db50f2084e91ab511998763213a473121e2a091290a808bf0111448d80452421b0247d68c08a4f020a9c5f8244a14f10a4c0a4e048fa32bd0b84a7ba20f2466610de395909350525029e214700a3a2f615f3511850244ae5e508bc08be024703c1c0f0cbb1a72ec07ae72d10419131f05d54305032b80eda8790430ca257c0d8a86c84339019e00ce206890340b38a9caea14e00a7207a50763241e472bc8672033f05acd9c541a25c514e5481d9c07625ab92f388244a2458092c049504970d5e0246a4e1e72940f17083c8e53514eec48667c439484a3494bd84af81e95ca042299110c203e1b1c86c8433a819e01a1c0681726904895c50a19c80d1206d00a34830d90d9092d6033c0247d0d025232724a241a09128a2e2b19048a451f82a390a5a0a5602492277808da13f20f2807a572490e5f073f2e9589a908a687738e3e114de0538029c8e4583c541c500e5805d442452329d67b4910d43341664828801434143c390003d703d3c1d8c8f5f43d6012296ae40f4743d421e9168b88dba02c20e0b070660f464886a24f9c3943b1923328671433901b14282207ae0587907983d701eb071e81e2a2836ce2a71dc8ec64274846650b0841e60cd8d26a230a38aa07632257c71ce2a761c1e38da86bd21af91afeb5004339019d40cf0067e03428345819de09065c6b080f9c5d8203d71a691d71ebf0489446f8e2a048fc241d120c88df023903d7d69b438ba1c63a19c80cfc06821c5408cf8244a1a240d4c091f424b0e2a119fe8680433a833b80d9c06a92cfd15c81ebf05d55c5aa1a2123ac06786ab1048942eaa241d120c8464046f8247d0d128672093e047285dfc3b1912bee2960912849509a904509c1c83d3c7078e25e297ace2a0912867e03428229d114c8907448321254105c04a221150f4642c30e22528d286d05c16819c81e8e867e1c392229d114c8a3f1a2987a29c40241e4687886854687219c80cea0689067fb38a87a3ae1c9147e052003d1244351b740e5f073f0e1d439b21ea23e86ae4c1c278ca682002175970b4333903d4255382ae20a8e42970cf691b740e2f072f839f85e6c9f4357260329918bc0c5f02f322ffc0ae0840d0aad0b8e2d510c5e0316afae8244a14f1204e0a360657a247d172ebd260c20845a0bacb8411c2103d1d68b80c5e062f817990f5285f603200d3bc5fb853f6705a41b60d8a86c84339019e00d02d1060b0c044508bf08a69c163833820021759152e054c02b88fbb87a32d2d009d407a24308821b999b4d34c3684d2d02150117e66c3089e1af581e501dce07ae07a7b80c82452217c0ae29459471b238dd0e38871d42a10275c0db40db706dd01b780de807410372037580e580de602ea21221093851c66e848a1702a1029fc0f508b161ba681eb00f4adfde08008ca74e018d4100ba8881642e202a9c280e86594ae7017382b14df5069701f4446dd01b7038c2b7ee03c5214483d241e29144e0f475bd1a62a4139e04e80299014d41e8c87a24e0185a3d0ba8970205bf017240f52ad5d4313018d40cc88c9f48b686d6860f828dd08fcdebd084833e7436e25c041b7407aa5a61ad43016fc18254274014e80a6405350a780df001ebeb4da0ac417a1828a0d48d1e8e86854343211940ce40ce7036801b580d240d3f035b0c59009f0859442a8097a8fa2236e80db80e2f038e0397c1cfc36b51bc88de6c1ebeb79c4c12a16102d5a06c54e622327d0ce4d70634565e86144c2e4c175201e91690407a943d5260956a96354c6a1909cf0274014e86edc0f5f47a3228980a28350257260ba90380607a447a3a2ab80ae8b48203d4a17510a9a07aa5a91a119416fc05c9047381a150d0c86720673835bc0d6c05a042ca2319972fc100133cc89761baf02059104c15391a6d05e852b1005d647a321ea96a083482455fa4ae82eb2329d0c2a0f4643d125a3d087406ea46db838180e6a04da43300574917cc184a0ba885c4287707ac03d28dd143e888dba036e01c706d6adcaa6980b41a6e5508e76a71364a1b9ca2738139e07a8458b03d196dfab6ee67cf36fe46470dcd10f508b165cb3372943d281eb06e5e1ea20aeadcaa162c15711739a36e868d4058467ad058403d28dc3c6e3210a8061b236390cea0d0e03d42bce00f1495711a1a0b9cd694ed4160f508b160ab88b9cd1b74072c02ea21724259ab3ef6e0308fb1b0087a899a387a8824527c4c5b6886f0436d01bd00df0049242968225c173cd6e2104e0416160d06103d9d36ef0f5109b638030fff0a01254e5104e0415020b04074137e8b06452785cd865b870c13ab04936162cdba60db88dba19ed244350a5c59a26d7e8424042f8cf9d0db28db6436e24a712e0206da06db836e81c4c072a174a0db546d9c0f5f43d4a19b1ab4c17550c140cae07fd21fc10f20866c69f30489428b014601f6e8fa64336016102d5a0c9f464f218d8383c0f664ac70c524886c1e95b5cc1b405b5ed2aa5d288dba036e2edd87afa1eb00cd836ae342704005ab9a2e3815fe087608b50d1e42b8cd9440f14858419f785ab4304ab5691a830d52c2d6621de18c6832790d8a86c646c7a1ea91e8e86720673833b81a4c069a06bb81b400d1c069903528357c1aec06a91b3c256992a1894025b41a5ac40a381cd80940a4a250890041528eb0489429e24934149e0caf448fa1888196e086f080e248d424d412290baa8fff171e0d9940a7885240b5782a39288c19a74290070fc0bf00492445ba24fc088005cd160d048942eaa14642d620a8e4e1827360434a9d58031a82f5c0f488afe452b024bc1e8c9281451f2112009a2bbe60b08356910ef01ea569868f47423631c08537814e00a720531029a0d8640f508b1607afa1eb00f4a15d4553ba14400f14b4b80812abf451b7415a64a8621cb0698685d442c202df80b9206110c12a1b150d8c86720673834980d340d5f036001b546c428649062321b882eaa197869548bae02a8017b96b8e84d015fd0c8e03d421225162c2fcd4ab88b9646c02b4341739a1e942b4c950c43d5236e869868b7e030881610304a94a0448b0119010deb7d2162c33b3172c81e351e2e33504ab88b9cd6868151f46dd03c790e5805d442e48161067de12cd42ae8223c5834253c168c23ea158c07ae6b93058a68d5048a45472597c09248b9e12ad05d643210bb8d0ca2865245fd08bf5169c84ee462f8b1e841f081682c50d068cf1c19086b16bb8e184c06655d63048a46eb01bd80e282f2b42492225c0a5a2d6008b307ac6b85097b134d05310287013752824263e0a62538e6b567fa618dc0635334f0d4e4354219c80cea06710344834398b5c11e04ab41ba51bae86da036f01d040e2a3423151d048a436e256951b7404902ca3074d6a49048a45bd899783a80942f481d2b8ed1b74094e036e0b988249414403c54409553bc12291cac872d436d01b780de80dd71a7d049282eb2185418fe0669450b22ff830a441e48d741001107e448a0a2a243a0ca284c95f7b05d657d6231f85fc08bf73dc305d642e7031f80b48865245fd1ee197e19fe48e5b8ffe873da1b680db22fc368a905d5460f01351249a05ec2631140408b905850f2fb0e497e1a3d79a0d4327d193cae4b46232d09999a061982c2349a820021229194e86d9037a01be00e82355c040b212490cb288f7211704004e1e048a834425611725c367c8c6414f10a3843ca0bf2263e0912841404138105809028464048fa2e585834239daa4429dc239a9489304b04895a9c051a4304a86c546c7219c80cea068906870120508c804650a9ca247d082a7cbe091286d04368a1b491b4e86720673819d40cf00685035101a740d1804814232011942a72891f427601054ab3c2c39998c1450144c0f47572087a486ff81c15a5fc1001091485d64ab8855105d281471440b2127808b4842102b8a2b9d6a0485f0072f251d82ab41b151b1c8672033a81a241a1cd29a0b08b33a1b74d30e112c1702116f05bc5cc106080ae10d7a435f219c80cea0685068b1268821e045a8244a18615cbc06c546c7219c80cea0671034483439a71c122514ee1469436821b491b4e8672033a819e00d0a067403460241d6276241a09148ca745b799a9840b240a46e34225d9edcbe984834d32c68940c9f4b690311c195e99f543692369d0ce40675033c01a140ce8068c62d706cc46cfa5a590ce406780256019c40d10686e0f5287a842dd2e9499f387a8826689c68244a311c146e0c1f032f21709032450783c54473408ca339234370b0f1d8d0a2717e8a40350e828e87436d036fc0de00def681d06d008bb21e39a52b3f283d52473572ac2a1c201a942f4487a71183a0c1229194e86f602df106883d5216a82d5ad1de478e348a423d011e0102c965d024921bd10dea86da06db81bc01bbc0719158284888653a243d283086f042e701b680cb286f45d9d040042eb215d15cfe2b9e183e70c20800890f48b4a11e8a01c22dd0842205a193e8c46031221a588cc88a68313346f824521751129e54c6681ad056114c8442082306a30966c3a18201acfd60cfc917e4339035e8d46434592150919e351910a82837080f4a9b842a822202218845417591cbe0e7e0fa1ab9300c8214e6194d09670f150b8e396b06d246d3a19d40cf006740346344c828ab3b38244a10d4aba435e90d7c8d7f4339019d40cf00685068b033bd8b5c229d114c84352aef14a80f51167a0c9d3420101f05d64653a18b80c5852120e38b9ce5f588dba67d3048a4ab88b9cd1b7406f60396017510b9c0b9e5f79058917388cfd568340dba038e34008245266a0653c329d19bc066d0cb3090744832c575105c16910d131c5d0ca506dc494e236e80dec0e865d7d06c546c7219c80cea06d003672aa2828920de8513af038362a1b191b1c8d8f43390339c0cea0cee0344834fc0d9c06a90f96864d8200217590ae88ae742a8815485d36179a5cee8589036e236e80dec072c07432fc4858b0bccd6314bf457fdc5a68358412291ffe05cd449f940d84a385818653a3a18b11cb95c200414f1261c45da0b84197a0ce41b12091286d046d3a19c80cf0067e034633d982910492979b910d84532229d088842da0cd40cd603360299c14dc0539053b029dc28d286d04368a1b491b4c8da743390339c0cea0cee033c033d80cfc0685034c01b141a3e0d36035101b081b2e0674069781a300f508f4e676309670aa22e8c8222858183d303d780f5a0f4f07afa3b9c0ee8074e07ab01e500b78336719c88bce01d8c84b417e6a14500a2a0f4743c52c5ad0848103346dd01b700e380e5f175201ea508ca153a0903338a48cc81e2912ce051519b28ce187a341225114c88a7421b15748212046640f14a65e19b10cda50912848a44370227c086c07a24407a247d668c0416020a024fc094a8b9619ab0124918ee07aa578081bd10f4886da032121a482292209c2154cd6966bcaec759b0a4664082a10aa09129064085b08a7826603d1909d415730f450ec64ad32184430cc2df857f417d817ec8c66175807b851b74c52e0f18079103c903c990f12077103b1212d0162cbf3a162cbf360db286dc46df21b681b740dbf073d83a180e602e4c0fa7232995f64c52e158c0f4e0793b3358a4a88a799989fe9890b86c58378037bd8c54c971139c09cf0274013a40a740a76029a829bc230a8ee703ba01e940e9c07a607ab03d780f5a079407a781e891e8c84b41958a1090660ab1dc03c5214540a240a2707afa1e911e8eb1230c548c8240ad4b18c44138c7e85aba857602bd30d898ee017550f14b2b6197383d7d6246320e03d4a15380ad4855805dfa35e90d7c8672033a81b300da40c9f464f231180c4c0caf47a3a18d00c6a07aa43d2216e1908c17550ce00b7b196402efd0bec0558196a815a90a9c07a958c62bac5104e0c66188b2c8f915dcc2261aae86ac4356a19c819ce0675033881a700d8206d00349034fc1b1cc9ee1af486be4339019d41aae06c503690c8240ad4854e03d4ac631082a082718de81ea962a09f136313060e054f0c631082c30f50ad532ad430702a7861ea15b60baab07b46aba1ab10d5a86ae58ca819c819ce0675067703d7d0ce20689034e035e80d8206d00349034fc1b1c0d0f033802efd0bec328344832241d62e82fa618ae81ea50f548f4745bb01450147e080f423901e9114ac11015dc7078a45bd8145464f6afc3436e236e8624c30be0ab00c2f460f832bd0cc4080f44bd0c98433d007a4577b22958148c0a3f0b5fa8a551e8e8dba021d013d909ea86e2072f839f80c4208c646bb0639562131bf4577020bc3c5a16021dce321442120c94c64a48a9e02b5210580f4a553e0f4a797e0f4a313a083c846b81d8c877403a701e981eac0f5e03d681e501e9e078a425a0c8c0644cb237108605a680baa8d7a036082efd0ab0318c420a8bf68a86256990c220c374362a19c80d34c83228d286d04368a1b490ce40ce7033a81b140d6206be6407080f42eaa1058082a056a42a701ea53b380b7707afa19c00a2a0c364362a19c81af406c161270c6617ed07a50f2fb07b8577061997fda409528f4403616ee31875ff705311904015a9082cc632153c14e358c62261c104e26fe0baa9e4305dfa15600ad4861945770c631104ebf6a0baa8635064f21b310d9c8672033a819c40d600d7a0360836383c64c63e0dd28dd6436d036e80de806f25fa5072247232391d0db40db706dd01b640de806f107138393d8b4c46b9109c06714673219d119de907943390339c0cea067804e78355c0d8a0cfb035881b481afe319242b2030bd183e0af60577032bd610a858042e60449889d04888617a2bb82c0c17551aae06c518d28c6b8177e8d7b46bf2339c19dc06b8035a01634209a85ca60b70c2f460f82bb8195eafda431c01ac917ec86751b0d05d54368a1b4919ce0675035881af8177eafda45770c2f8244a30bd0d8a8672034483478e7ac797d14dec48e18cc19460ad485d542ac02efd0c1c30be0c1cb30a08509537101f0b775fa50dba03792db48245240350e828e864743a1b681b740dbf037481bc01bde048843ca011a85df8849247bba225c174c22de0a9c056d46aba1ab90ce40cee033881a241a1ec532120cb15d120f040042452243d09109f635f6f05d543140313c177e8caf42e5018e033241225118e476a194e8def46df83a1c629a19660a5a089705cf02559169e8c7e5dd50ca747430588d0cc4c16e627a241a0e280e4f628d048a4248014896d6c329d5e2e865802970be242e4431f80b9c16921c7c058c5d2904894483a11908ed413a420f2108918990797c6244856c420c080f853b851a50da08da74339019e00cfc0d5703460229d0ad8843621870c1f0657a198978bcc1a02eacc45d2d66506e14ee1469436821b490ce40675033f019d02112229a297a229a0baa889e1883a29d828d286d04368a1b490ce40ce7033a81b140d6206be17ed2598986e23b9c61f42fe443390355c0d8a30fb0407a15640ad48af6185f30e20bab060e054f0c3a109d030f24356a19d41b1c30be0912856a42ac8203d0ce28672067d03578087084980af91e5f1872015a90ab27b3620f211ae3d6f0ce64677a339c0cf006b106bfafe1986d01dd186a4285c1dce30d203c5214545ff43d7e1dce30cf583aa14e814dec0a60baab077453781e29610a30c346aba19c80d600d7a17ed040ed8014c1ed084830ba07afac1015ff6b05a45bb815383d4c12250baa8b7b18438c23d183e30a002b522abc0ab007aa45dfa35e90d7c8672033a835781a2c06d2057d2c134195e891f4331017005dc01ea60baa854e02b201ea5101e8581420a81ac50d648ce7033a835ec1b0c0bbf45fb217d818ccbac60baab08a05dfabf6961121ac21af4867203628c2f854f051782b5417550ce28ce64677a19c819ce067806af01ac41afebd960baa856d42b622a79827417555ed830da0baa8c36581401b151b1c8672033a81ac01af406ad17ed015b5153c2efe1aae86ad4357219c80cea0cee06bd01b401b1c0d9e064f2c13d18ce1ec7185f05d542b52c1350ab00d5e46afa19c819ce0d7a036301b345d942efe0ab2c04e0baa856a457da15600c1c0c1f05dfa35ed0d7c8ce7033a81ac40da4c0325ff40f26581b0c0ec4cbcb83e16ee05b807f321fd90a9cb3a609128d574356219c819ce068906af8247d124c2df545bb83f990a9cc02a603e91ae4338a33990ce40ce706ab81ac4602485640b03301846aba19c80ce206b00407a15642c0c17550ada856c454f049540ab0411e0adab00f580491ae82b6a15a90ab0c022195e85cc0b0505c015f5102a0ce305d548d72159019dea35615f71f63102d05d546aba1ab10ce40ce706bd0357d31c499796f6417555fba860e060f8bf910ce406cc064f2bfa4177e8d7b435f2339c0cea06b103690b6bc2c14156018ce05814657a47fc358c17550d600d7a0f3c058182e7014b818fc19a65eda30be183c30de2d341a860ab016065fa21d2a195e9cd845270ac550a0a8b365e1d2efc0911265e58e90dba036e2fc382de0b9642ae22e74206704004743268fd1b74042e042b9259975f05d4820022158085a205a144c05140f830bfb062f96bb979b849283292bed8653419495f64329a08d4ba9a0bac8ca7463f01901721c1759194e862e0316017990c7c19660bac8e5f073f01949194c864020b708e6101f048946bd21af90ce4067506a703458239a4b7612fe04be02e295e78244a70c121502f4f061b2247d0d8a8d8f4224019c819dc0695034d01aa4137c853c428e899782910a8e8f63861a83b422c587ddc17551b1c0daf030d284950c1c0bee177f048946bd235ed0d7c86720673819d41a9c06c5069b034581a5c053c430d2247d23b00448137d05d54362a1b190ce40ce70358035e81abe058142ac02efd0c1c42f6091289cf082b242a0438286c5448fa33180ce40470022414968316818b01e8e87a9423282d780a9c51860a7416b3239b0d7f4a6f219e019de46ba0912866446d7236bd0db08ce7033a819e019cc068a06a301a40123e84700252a1415105e203e44ca3b1a2cd2329e0e382e730f5109df09d91c55285f048a4653a124908dc8def46df83a1cb11c12290dec0e0e0249214b4112e13961cf68740436d036fc0db206f406f39fe483380f578244a28d8123e85cc5e2523c7201b043a08b32ed7429696bf83848385c13bc27de239a04700252a2238407c141517ec841a08ed0ca7437b237bd1b740dbf0864a3a1d29341625745cbbf4244411d0407c141545428441020a88a6905b848a8245272ac08d4124a20ac9276340b09d61d8d265e07a32295854860a8e4487a44e838a4ba511b7406f2073f2e97841784498653a1be10df286da06db838980e84440e0c847b860a3427ba12be23fe194ea3c72c4706260c9b06f2038e2e9882e5015702d0c1c801c8ebb3e09149596194f06f04378a1b681b6e0e3f072302c7c2ccc122928308b9e05c7849282eaa327d0bd430be088a26fe0ee0aec25760214e573dc12010a70120a24c2343a0a20ba6a0914ae67194f05d6573ba36f93e9c8dbf0320953e8200212293ed01f434fa72eac8fcf0100109149ee14fd2836e8121e8488437b011a811ae04924477081682eb2b9305d4023be0ae904004ae72b930154e0ae742b008168933879a493fcb9dd5acc122108d4730e5c98329a09148ca7437b01cb01d0c05d442e201715732cb9dc091495810ab88b9cd0910890f46dd01bd80e5805d4424e0253c24942af8157e05e642aa0816853b851a50da0924f3485040042160217840b436e81cbe0e7e5ca9048a4653a39791cbe86da06dd039580dec0e8602ea22e380b8c10d609250e5f073f2e618e2306f485132e5497260ae783108650865703ad81e0e14114a4491cd82002551010ae042e102d146229c105d6572607d0d194c8ae742ba22ffc0be8179a29d0175a0baa8c9e464fa18d8a13c1759194e8641063f8179918ae196608ca68920f14850d0f49095f08cc8906858b14568245272d4221a8dba036e01bb80de40e7a02442243d39862e02420021229194ea182570da11e02c5e08ef04a7811b90ba8840e072ba36dc1c3e2e1c432c032fc45aa191a3934291e09148ca7424921bd10dea86da06db839580e5405d445a3819982e84b1d05bea8b070886a36e80db806f202442243d5c088b0f5bfb048a570002a392bc45ad23888058502c30769824522538092486f4436d01ba42c720b0e0ed32dec1ebf04894362a1b190ce40ce7034481a38a1a42fd85dfc19b05aaaade707938b6e96d9c100109148ca751b908f1c3e262db4437821bc90db40dba037a01be00e480744071f044350924847805cf058ac12ac85c4032cab724398c844a022a8205911aeb7160bac8c860334a17f85a7c17590bcc855539d706c54363219c819ce06d0036a832bd183e8f960f548b570f5107ec45ab87f587eb22d5c3fa4415020041eb85ab407a847a72dae86630caf83d2adac94198a8e82452b68108d80488437821b680de8049245c389d45147e24f05aad2d5656ceab3348c2c1eb0139e04e80274846151e8ead7e4e55a9d4539900dba037d01c4051488a460b5fa1988173e0f46444b87bb412ac9c2f0477830bd3d8e86d04c54819c80f9486cc5a1b04004245212490de886f5437b237bd0db40db706dd036fc1b8e06e90378038980e0c06dc074381221121e88d7040b211e8107e0422022ca21fd5abea96604e32135454743ded5a1cb436195e8c1f0623931f853781e940f508f4e07739ec882eaa3b9c5a8085de05df018700c3a075d03f621fc94762064c4366236790ce40cee033881ab80a9c056a4eac856d965083c9c59cc84e80274814d41e9c07a503d42b4450b3407a942d7010010914ad241652a1b680de004884487a11e008f40492437b236e80db81fe5102d0626064fa1b310d9a867206738359c0d240d3f035b01638594a86da037801221118c0b26427c22a7c4bd493840f582cf90f530aaf5a110c9f464f26a45188e063424f105d54366236790ce40cee06bd019f00d5c056a42b622a7808508bbf420a818d892fc1ea90e9a2cef064fa32790c6806360557815384574669e1b3c8cee033e01ab82980a5d608510aaf0ad50414020a850582eaa1e94598224e11667a15200a9207e207dd21f791f7e856a4b0e0355d0d5c8c374339033b80da00d9e064fa3279196c59ea599093b63de65aba0b14110d4ea0250bd22d47fca3d900fcf47eb05870438a0c37460fa1a58200212290baaaca5436d01bc00910890f4463011e008f40492437b236e80db80816446b0b2a50a900a9607dd21f791f0c85ae43a523b40f6403e1d1fac945a091486f4037c0b24c249429bc143e050e079381e941e9c048a5640236e80dec06fa02492b24c49c281a2080085d6423c02e78121ea108437821b680e300e3f0392039dc163c05a545ff8b2090842158612ac908c4f110400436e01bc80910890f563aa938508f408f6040b223583e0c7b210d4c1225158c2b5f420302038117c08bf024703c1c0f0c078843360adec58c4076042c30b02858ac3bfa09148b160fa2250bd3a808dba036e01bc82c729c440374a57888874227809d216ad16272ad590b122c471625877883c0292443de6327a0914a37211e3823d9621412295818a37211e38b090121e86f04378a1bc91bcc86da06db836e80dbc06d906e701bd00df00dfb06ff81c140e100e3f0392039dc0e8806e40703038581c3e0e4e039881c500e3a27cc092504004245211e008f40492437a21bd90db40dba037801c980db8048842e4220590cb408d60777230d90c4c06c54326a19c80c6a5a820f00a4912bd7040042452329d0b202b5715af21d810b1204e90b568943057ba8dba036e01bc8395604884487a124908d808d7037a237bd1ddc9038040b21b681b7e0778423d038981d0e2ba103c021dd918de296614b2a1935151c8a46062381965186c8662436d048a4653a1b940dd006f6037d01c001c0e0e0e038801c501c9e0738074301d180924a751428c829e85724077855d081dd9399e15f90330819650cc42bb702442243d08d80478077721e0118de064d46239c30837821bc51bcc86da06db81b780db20dfb038401c601c7e0724072f039dc0dc20e16072301cc40e74071d13e602c7d38f417551ffe04450292830d90d8a8672034d01a843e808a0742fc831bc0c6a05b23d8d0ca744778243d0de086f146f321b681b6e06de036c837ec0e10070c071f81c901cbc0e77070b039180e62071d13e602c7d38bc1229194e8a6f029c07bdd143e050e06dd03bb90ef086f6037d01c501d0c110d4fa201249160e076044778295c151c8a3f029081dd50cb2a46c45cfa08283d72b4b8886a36e80db806f2038e01221561e243e162c77860800910d4b80836e81bbe06f2038d01c700910890f55829ef08200212290bac8ca7557d844351b7406dc03770377c0de40e2f038d01c701cbe04884487a2378561e2b0a48b5058e4560a1038040b211b911dc047a04230124915ce857146f7a44850be00dbf0290817991d0e065942fb046141e4e0662158ea161876343d7d0cd82a6b153b8a66854d41ec6551987a9861b249d90f1c1f250f9485aa2c3904c417ed0400446b82059108c0b2f0ae32b05020021759102c8846495f04004204010442b9c057142b1211e011ec1f834c0395bb820021229160e0589058b0a0600910890f4463023785540859a023c011e811ec0492437a21bd90db40dba038101c980db80816446b81038082008d60aea046140b90865a07afa17550cd82abb1559a1520152c0ea703f101f791d9e8f8647c7a189855940caf431aa3bc8244a1b411b4e8672033c019f80d6a06c5034602c9d186e941b02e002bdc429e247e0fa4a83a51dda29181a7e84da467381830a1243c9c0f582aa84e6c2aaa90f488c6e11de218987a3c3ffc4a1816ca0f4887a947a3a73582d5a06260657a18d4326c12290bac8ca7548faa595133c29e81520071b454862a56446b0461454ae86da037601c281c4c0a8e4292025380a5c0492437b237bd1b740dbf03848397c1d0e0659432d032f816fc112f44bf017990bec2a76153aa3d7d0a1c1e920cd83d7e1ebeaa6a15358a9b11f4c87d247c725ab40b5457aa1e4ea99254181f7a0fe8941147cba92501b1c8c6f28632a5f03e4a3f7918de22d638612a584d070a8cc3a7c8c9e43120499c8b7c7358657c843c2454100109148ca75517a253811dc21354547219801c4c8e27436d036dc0db206e403768205938e2041009b5048a44778295891f4146414f40a3f052304614091495d407938a7b4546488ef02492a28037a416a83d54a8bd1ebe866c544904004245212490de886f5436d036dc0dd80dde02372102047d412290bac8ca7449f8253c11dc04a6144fa1b681bf60705072f01d040e88065943310a705184c05e645e70a8380fbca5ea54180662540705d542a482a581f7e8f8f42d5031bc2bd69405167f29fc475b03abd0ea0a4b20b5688198cf5c1225186c86c54363219c819ce0689036801b540f58091f4657a1704188c0c1f0cbd0fb747d321f490cd805aa4397040042452329d0b20046c046b8a6f5129e094e0477823b8094c27514e55a5818102c85190523036e816fc0db646df219651c1c074606db836fc0cc406fe039805750230a0f2714cd0175953828c2602f322f394c7c175909cc8669430009968200212290bac8ca7424921bd10dea86f646f7a1b681b6e0dba06df838980e0c06dc072f840e01d0e081654b302a392c8485190523057500cb2866206130179916fc0bce079384614531e84894517028bc1f6e8fa647c7219b018de0c364503a45b0362c175552f68549054b03a9c0fcc8fbf4767a3e3d0cd80c6f061b21b150d8c8672067381a2446a4868e0a0d9cb987afa17550cd80c364362a36390ce4067506bd01b400d7406ce03d602efd1ffe1c2f4657a16c90c6c064d46238f4794ac0ca782452329d52aea91913a8812490de88def436d036fc1c4c0e870547214b8b11c12295292894e02530a28c0bac8ca7430a82a39426a8e26432c01b681bfe701a0800848a42eb2329d0c2a0492437a21bd50dec8dee46f7a1b681b6e0dba036f036fc0dd80df70385038980e4c0dde038301c481cde0709038083a1c099a27190547229580a5c08fa432ca1020107e2191465f044bd184e85e00983118413a803c9c51308a7a1486a8b28653a11b052249cab46dd019840e20291e09148492437a21b681c3ca2aa147e0a4614692235c0800848a4653a1744165e28ec024921bd10dea86f646f7a1b681b6e0dba06df838d81cde073c03a281b7020700e87040b21965108c28d70573219a522641916080085d64477823b83956881646dd01b651b6c873803a305afd0db40db7071b01cf051ae06694322a2ffc22642b9a0bac8615030a244c80bfc2b9a0800848a42eb218544e32872647272393d0e5086da06db836e80dbc06f406ff81c601c6e06ee037301c100e6c04924267011b938e208ee02080104409b0861242f002f793844122951520492437a21b681c3c0726138ca11b14524a28d3956846c06dd01c400b88291e513c962f436ca1b680e4c9c66194e8661138ca291d0e528dbf0e23048a4653a71b450ea0a8e498b038991c4e8714436d036dc1b7406d9037a037fc0e1006e4037681bf00e6a0492506f01338426aa7510b17827780cb40cbe05bf099d8504c2767141d0575133bc1229194e852404a7012490de886f5437b237b91bde86da06db836e80dbc0dbf06e381bb01bee070a039301cd00e24070107438133816fc267613b38a0e8507685c402360196527be066213f0092210cd825235425270c1146e051d0f631c30460f830dd0d8a86c643390339c0d3806a1036a81979192e0c470324066b43e0ca099419412250a2c051807dba3b391ecc866c4d931f7a194f0ca745bf01721197c2676032c019684ece0a5f4812828382ba899e209128431021902198123c0eb6075fa3a3d1d5c8e9f4757a92c80cd816212c45048a4653a1bc10de286f246f321b681b6e0dba036f01b641b9c06f4037c037ec1bfe0705038401c300e300e3f0392039781cdc0e7703a081d100dc206e4037681bf01c0c0e16070f839181c9c0731039a81ce80e28071d0249224fc4f980b1f13a289f78426a8a8e429682df80cc004ce134483c9c4f0e8ebf43362302828c829e84e32a74b13a803c9c0912a7874433024781d6c0ebf4747a19b04d9226f8074f29c50b5fc1001194e847805cf09e454ea285c40b15819653e30a7a64afc8205911ae0aa713da073ad10fc8a3f026a89ed44f64a7a841fd0c8741cd1132055f0ae682eb2329d0bcc9ceb44bf8135409ac05f5456f02d3d132c0665138f040042eb21338089a84081005a2afc087c0c860643816950bcc89de02cb02cb80b2a0ae642f882f7813f404d8148f0ca7458f084214e3205c842d2a2a390cb00abe052b8644858f89d144ec02781429689c6454741225194e84ce13a809c64426a8a8e452b82df80cc0268913b389ce50a700539029a09db50a300ece53648f669244214380f6487b943b32111523641755182c0ffa43b6a3db90cd8086e44d9048953a589d404ea28519053d09d390a300fae07dba3b394dc2866c050f89b253524171109ac1f990cd890824df2271e441312cd8653a14b4399e15f905472198538f4329d09d004e908c223b1d0a5a1ccf0afc85afd151c8658138f2719820021759194ea6a2428c829e84dc2271b0330817444e328659538f223b82bf2095642670922108420a3f135802b9909dc113213778179917be166608008816446ba712833609c603eb4329e194ea6f8137c819650cc40b7e4e0f0aa702cca9c2c0c628a3f027c821f8209417590bc00bdf02b10ae682eb270c1183e0c374362a1b190ce40ce7036a819790c4219a742cca17d91df41984653c1001194e846c046b813b8102c88ee137781984523c10010c2a0a460b5fa59e5173e044c021081080165e0ae64507844c80c8a8182080084894517014601f6e8fa64767219b02d5a26aa03e929b241ecc96bf536422e7c11ae08164477025590880044c03dd2479861b421b9137c1001147e0a460b5fa2e7c4d7c8aa71358220592bf2133a080085d642cca18840c62864d42f002f7c18cc0c6f057323e390ac4884641cd0615055382a98087c0612026104d882d503279193e86360313070780f848a3f1ecd0ca7509aa2a390cb40524052b858ac0a5a0cbe033002778099c2689134721f491f6e8fa647c7219b00b5499e64cf024885247013f00cd89a160800a25b44d7a207821f412250baaa1a54b5982eb8439a891f4f6328771146c1a0e10eca6628b5695eb933b099d12444896d2b9610fa0cd826694ae582358491c248550d2a704924ce21cd460f140c821f011b944b609f7524701305179c86961dac876a42d505ab50a7412290920092612922335819ae066c0537014e414ec25270ff4a3d7d4a5ea54a12a901eb04c582637132421d744c081fb20f50848947ff8981108640867048f01230195e86d1467381ac40d78058242c0a2abc2e6c42f45dfc1018101c0786082d23bb90da086d24339019d41a7c06be4c310469024421bc10de286f2530521b681b6e0dba06e7037fc0e100741037e038580e6a073a06eb01c501c7c973e091485d542eb264d933e6862102f602efd0bec05e653050122108d00937457306f046f3a1b681b7e074103a025c192b5896f4091086f04378a1bc91bce86da06db836e81b7e0dce06ff81c200e8206fc070b01cd40e740dd6038a038f80e8025c143108973c0f5c05c512ea897940f4a51a60baa86d04369219c80cea0d57033a097690a90054911a3056a83d521ea50b52080f455b1e9282eaa12d412de079803cb2952c27b41001194e86150290018b418bc0a8e432ca2e3844c2230c4309013380810867a194ea2d50b2f88da480741225091485d542eb2231808d004690235024dc126c22b902f3217d84aee2597451781e600f9a07c243e923e99469425a04310818a045aa8bbf5156857dc7674175513dc8d3e469fa19c819ce0d7a03630790c5dfc95dc195e86d04369219c80cea0d3e033a01af84b14a58243108849116ac17550f2c0f8603e2a1f1146a80bbf454f9c5682eaa13e1096a255005dfa17b4101e87aa43d4a16a4156c87ae0baa861c030f030f80f8c87f251a6027b90d40867806b70153859341229478e2472024e0329d091086f043792379d0db40dba06df837380e480dd6071f01d002cbe0a8e45c78196546c8847a46190b9605578580824528dd072f417550a90054903e688d190f5c5a64657c94f11cbc8e5f439821b681b740dbf0378038980e4c06f606df012213f00243e430e86f043792379d3ed086da06dd036fc0e82071403a00597c4a5c2a3a2cbe8ac20bac8ca7466701965450a05e6465f22d592929fe9831686598b2fa4bf8b2fa4e7928da1e210f008775477725ab429aa0a1f35232488527781ee10ecaa4820f6316ad43b90611061ba1b150d8c8672067381b400daa211f195f12610d75048942eaa42542150091f461b2293c089006c546c7a19c819dc069a035801b400d5209bf4657a14f1188e04a10326a2c190bf20b37041b055e82f80ca6827407a28b568287d0ee41e780fd08fa603fa81e00f64471e42eb48d0d468424800ff4a93640b8a24dd03fb21fa10b5c3f7a49b407ee42d48fe685ab95ca82e28933d49580fa603fa89348497e9322139e04e80274a4bd87db81ff8497e24c844e7813a009d292ea0914849c024421bc10de486da06dd01d040e2892fa160e8ac249682a3a1ef68ed6525b87b683e023dbd1dbe8b160e2a254c4dac412294956718e1d7e8eae42d50eaf8573a15c50be0155a0b541ea609148ca7437821bc5431a86da06db81624162c0dff070301cd4171e0659429702df8093c05c502670896c46042491124723fe90fe885aa0fe10788477f216a83c049215491085aa07bda3b5949041eda1dbe87c052410f6f83daa1da91ef484450854246d91e388f8508f424720547214903fd28ca7520fa2b18171e05c5032ca333923541c51474a8dba023401bc82444506c0c22086e47e105d54b2ea2c580b120b07117f214b848ae9184121002ee817760eb6078382ebc176c141147bf249d8a71c12290cc4052e11d3a461008d00488437821bc50db40db706ff838fc0e4806e1070301cd4099c0b7e024f0896c2900a30202b70104912ec2420121d01eb921bc12250a2c051844790f2707a3242a03860a43003d4a90ac7afc90b9088a1d82091292cd4223091f86230307c186e86c54363219c819ce0695093ba1b54217c265e25983dda0914a3e4429708e9d08d00488437821bc50de486da06db836e81b9c0dff070301cd41bac04ce11f7a8635160e0b7e024f01714171c225b11d708ea8476223cf44e788c084608119651d988ed8215015e403b4a3bec0f68886e0a5ca506c259a861104138525422943ffc0ff40ff703ad03c181e7c07d503f081fa947981efa188e197a194e865945c79fe98487a1bc10de486da06dd038fc0e480714054727fa547a222fe4653a19a00b4c85c5163d0ca74667100e87bd21ef10b5c1f02139e118203b6210e51824506c22941d053e7e86da023d01bc0487c185410f608770b1905580b010aa60bcd0b161d8d16ad0c9b0489428b028bc0f84862613dd07de42d70fba91d587a883cea16b879bc1ff90fe485ae0fd90fb743e9216b83e8416b83d4c3fe91fac85ae0fe10ca7466723a282002389920821c5208008ca751bc8243d0de086f2436d036e80db20e3f0392037580e280e3e040b22a390a5c066802d322d3d163c8421055f817141ffe061503fd03fdc0eb40f06079f01f540fc207be43f52273c2304076c422ca22dd08782c5e0800848a423d020590db286da03781c63872f2397d0e6086da06dd036fc0de006f606df1fe48653a1bc93f4a8dba0667110082eb2329d199c06680fd2a194917f42d3e0bac8ca6516a817990be251ca0a0a953d0da30678030714d783e2a16a43e2412250d120d6f048fa2e582d0c1498503c1fc90b521fd60fa485a91f4d076a42d48ed687dd21f790b523efe4506a31d3fd322b0519b88ae4194ea329432c08ad50c7c20fc0b2f0f4682002102008d00488437821bc90db40dba06e7037580e280e3e054728c3119048c80457c840047a328c84102c86dc46dd1018823ca2d88653a11a0457812220800a2f94204011a0091086f0437921b681b740dce03a0837580e280e3e05472863545fc848a515aa18f80a5c1f68024f02e384606844e08b306150b19048942188219c44d83a7a201c329e0bac8641032922fec28541229194ea2b9116e21960456a863e107e085d1151c84690296014b8091086f04378a1b681b6e0dff038401bf01c0c0e16039a8133813bc049e05c70896ca994329d45b0903846dd1669916702e3d16a4172908cc43142eb4329d453e8659423501d053da01222194e8469024421bc10de286da06db81c200e820e1604ef019650c5a13f208008816492d88fa8653a243d0de086da4311140a0ad505d642f008ad4171e8a5609148ca75093a3338430a2a3a430c0a8e50c6a1878200239ed1cfc8740436d036e81b7e06d906eb0379c102c916808b3069406a31cd782eb2329d0cb2a29543a0a3a190bc006da06dd01ce4af3c1001194e865943a0a1d091d0c86da06db836e80de0073c036e040e03dc2890f4f780646862b8303c65343ffc38aa0488437821bc50de486da06db836e81bfe0741070301cd40e280a8e5132289c544e03d5e0f40883a0a1c89a60c220c3749c289a78308830dd43d815fa194e8b8f032ca14b03d242c583d443c9c441ca2543fd30ca74297029580cb289de065f04fc82eb2329d0c2a04d944d721980adec138026748635160e224844e7813a00aea0ca745c7819650a5c04ce110007b0912221f340fc40fc743ed05d55120a1870e06c88b509128516028c03eb911dc5a7c7b34329d171e0b8e032ca14b00a5c16ad07c721338193e8c9e463708800383c3d9a091285d5510aa30581d6c0f070a08a7b200d8a86c847eb219c80cf01f44033881a240d60068103b6a247d2836044402c0a756445341755194e8b8f032ca19883d8c8bae439f0fff03c403edc0ffc0ffa03fe23afc0fcc218d4583887e40aea215d50da812290bac861505c78127843d495bd135d0ca744e7886a83e04329d171e05c5032ca1f790cc41c1843060184443d43d9e24fa1b1a3cbe15aa09148ca745c7812780cb284d9429704ce82eaa35e80da006d6090a0bbf8623818950d2c327d193c8625421906cc4367219c80cea068903540506c29e41898193e916e164d0ee7108616ae83e221890e06c12250a2c0a2f03e921f090c4c67c23d900fcf43f42587088841225186c86c5433901a240da006d6048fa8494657c30d9423212950d8b0ca7424421bc10de486da06dd037fc0e820714026722a390a5c403a0a1c0a1f102ea40947c3c7360e9f4329d0de00726073d8122142ec194609148ca7449f012700b8a0b8f0547284780c6486594260814b0ac141844763c100108f2042202720a5f8653a1bc120c486da033401d048074718c245412290e288dba03791c6382002597c221a9cb506dd01bb80de4216a42442845408101cc308dd0cbe02cc05c88245212700b8a04884378a379d1b6e0dbf039d01d00daf410010bac8ca7436e01bc81cec0e7e0f70a20590910865142f0032fcff04122540bc8f6f458b018441dbe9495061ba21b80d8a867203448247d2836044408a5213a46dd01c50151c852d052b8851939881e920912a05e43e022c5821500edf448fa506c186c8445021b0581036441b700de4162f0aea032787afc122942548dba0379072ac121e894e05472389d1b6e0e4e0b910ca7438a03a18b5b412293f4a718e0a5284820914874046df8379ce31c17303324313cd03412290de28db707030127826cc30d90cc894680d8b05c10cbd048a4244213e80ca28e7b436d01b640de8162f09250c660f8405a6c0f5a83860914890f437821b680de80e3f039201249163c0b9e0b4d0b9e02cb05a68200212291c4c8e27438a21b681b6e0dba036c81bd00e7406f2073f01221121e86514ff00205911dc04924234811a83194243d0de086da038401c3094fc81c114fc0f5e41b904885059090f883c83d58080085d647ff8832d097004ba079fa19c0201a87a143a127c501b6e0f2f43868508905807fa50ce0100d43a0a3a191d0e86da06dd036fc0de006dc06f781221121e9f831059082d40fec9f8a0f99162f023484928f8a074f90c6c1f2a09149f8b20710fff105203d5d0ce00b7a05bb81fb91fcc9d3e42eaa17e03cbe7a4a0baa8c8e0f8a074f90bf006360633830d93cbe20894806a2de80b700b7705d381d050e848e8643e523f790db40db706dd058390dd2070d036e208187ff81d681fce85b902db01fa940d63f7e0880255a2ba8874d103c828592c9aa07542640564c7a34100108f208ef0ae388168200228592c9a8420045b8ec687af206e8224091f9033a3ffc40d43d5e3d2615b216f40b7b0f6407a887ab2065850f9ef383ca2062848fa1498813c7fdc40be7fa60c285c6240b674fa3d901fba3d901f22215817520baa85f602fc030d90d8a86c84339019e00d1206b003408813440948c6e1ebf048942190219c2c0c7b201ebe84004653a18d818ce0caf432d08025405ea0310487a1bc10db406d9071f81c900e82065943d52802c0b9c081642d32235c58f41ea911ec1e92194e8488437821bc90db40dba036c837ec0e18072403a081c503e880659500b01d991dac852c047b0173840160a164b8c2132909c47bb60800848a4a0d81ea90f4888f61005814b0102c8a8e449f1f2582e702afc5a7c1001194e87c843f4223d8121e86f0436d01c300e30072403a0819650b9c052c05a7a2859108e15863f2e10790feda7fa03fe07f8a1b7406dc2c731d3e42fb031d83f3c1fa50487a7e0c3d543ffc7abc1bd91b741fe13dc308d61e8f04884fc1890f8fef048882fb1d3e846b82358319417553f4a85f63a7b040042eaa74f90bec05f80f70a30d93cbe0dba06eb01bd80e280e4f0fcf07e940910890f4fdea7f10102c847903e421d44fdf4122908d00492447781f210ea25862211215b20800848a47ff87ed0102c84680fd60124911de3e5a0800848a441f823b808f2049243b3224d822cc12293ec6846802492443511de058a0ecd05d643782379d0db40dbf072f01d00f6f417590db28dbe436d036fc1cf607303dbd0fff0fa1a7d381b7406f6038a0393c3ed004884487a7e000eb47dee11de7cc20baa9f46063b032bd177e8c1f0a118d7a82002122908f47cca0800848a4fa8216243ec67de63eee553e0cd01742102c88ee2a530400424522098102c84680249223bc08f005d5461b21b150ce40d7a05dfa7d143d24379d3eb28dbf060701d0032941229194e84884487a235c08d0049244a702a390cc217220bac86f046f3a1b681b7e0e5e03a001799181e194a091495813ddf05d6436ca36f90db40dbf073d81cc029d0194a0c7274fa18ec1eaa162c40ea1cfc1ee146070652829289bf8200212290e828e864743a1b681b740dbf037801b701bde04884487a205908f0046809250474029315118244a28dc204e8c4f04ff0149813dc8466123f05d6424421bc10db40e5e03a087c610bcc900d02200155008a4843439d7048a437a04f80858c22182c0c31b8e9f412290db286dc436d036e80de006f602442243d08d4047809250a17028a81448144e1d3e461b21b151b1c8672033a81b400d9c0f5f46370319c193e923b0f83050e050f81de1204a3bba0c6c06343d8d165f151d047a102d0488424e110d82452329d0dec06fa038a03a180cb2852e02e704230151c965f092505d6472f839f80bcc865245ef8651836d0e5e84af845284230816862f811b00ca2848843a0236fc6f3c14190a6214120db41bc2086811660cc432be186e927f46c7210a10cea33de0e9a7b16183e32be3a9875560baa9eb54305030581ff48619433601b151b1c8672033a819c40d5a1eb60a2f056c8eac9d308f4583d7d0cd81e9a4f5227ab50ab01e5f3c4d05d54f2f841e4186c86c54339035e8177e8bd63ab51e690f508797c2b647a7d156e553e0baa8bbf46bfa19e019de517a3d220c3746c7219d40d5a1e7043d4a75640a9c15aa0ce286744339019d40d8a1560186f05d542c8079643cd41e770f40051a4186e94094362a15608bc417550da086d24339019d41aae06be02b6215605dfc79c528d286d043390355c153c15b6153c49fe0cd80c374a04a1b150ce4067128bd1e613ccd05d545eb0797c2b6c17550c1c0bbf46bd241dc35f4797c0ab015b21aae86ad4339019d40da00d8e20db05d54ea1876703c849469436821b450da486720673819d41aae06c50358819d00d7c1e4305dfa15600c32856a45771d2b8307061982eaa788c3c580c374362a36390ce40675033881ac01af406c1036801ab4195e9e1742ac0203d104e04150583233185fb47895186c8d8e433a81ab40ab01d310ad505d543071d3d832a07854183e05d5461ba1b151b1c8672033a819c41af406ad05dfa2a78ead412250baa8bae061b21b150d8c8d8e46c7a19c819ce06750677019c40d120695034d01a700d4206a603580359c1ade0d770360836581a0c068e034901a641a7e06ca036a81ab40d5211ae02c68307c0ab0080f420a0209c082a0b0645fb277890a60051e051b8247d2a220b9618f51dda3b6710334a17a36e808d406dc037905bf4e2c415600912856a4407a1050104e041505fb2770818f4859e4e9822e5815de0576048fa4071134e865e44bda133109e809bf4533049a8edc826fc2a788502426607059134e84f102bd065e8244a14980a4a091f4266021bc4d3c3ffc0ab0056a4407a25e83a608827020a815d8160c8bf6432f218a93b448c760eb5214982e6c122509da1d6f027aa14f1124e233a0baa866c0eb2a2eb8243c1cd8432a05ac42cda8672034481a540d3406a60358035dc091285d5461b21b191b1c8d8f4673819d419dc0692034c81b380d520c9e464fa17e00c6c05f90637032d8188e080f44bd8209c3ad49d6f480e2705910de4c1e09128997026f014a909482c1a09128fff029e22c19094217360baa9d3d42eaa499c3abe85ea381b0c374903836390cea06ad02b521058407c12251ffe0499170d05d54657a59b50ce40d7a0cd382efd193e917420b105d5436821b490ce40675036281b300d7c11ef186f0538029c814d0e9dc40cd2274243e0baa8bbf4b4d0d7a8931074183a68056a420b0203d2d3419c60ac80a9e0e94a2bb8186c86c54339019c40d60080f4413858182eaa30dd0d8a86c643390339c0ce206890358035e80d820d96036801a380d9406d50407a2efd104e041505fb212250b028b064577815d8198c0caf432f218a90a1809e6063d21268172c247e2d648672033881ac01af406c103680203d082c0827020a815a9186c86c6467381b54153c73d2094a247e0baa8bbf45fb2192418ce0caf460f819790aec1606080085d6424421bc10de286f2436d036dc1b7406d9072f01b841c3e0714040b21799151c918908251618186d1210186d098e0a0b05d5436821b490ce40675036281af8888c12290bac861505cf812a42d7e04cd2d59162b42968f7f830a82e1c2c64143864f4122939560492437a237bd0db40dbf072b03a1c39701752086c126a38b8329e0bac9ca5194f048a473da728c88741759194e8ca64328a17f00c4006660c8d0400436e01bc8121e848844771051861f81880328c12291cfc874046dd036fc0e580de702ea2253c487c1001091485d64653a44351b7406ee0379037f81cec0e7e0af40243d091088ee04a7823bc094c046e42ea210401cac8e57436d036dc1bfe070503a0838180cb284d84267271d80ca2865245ef86328653a18f80cca099609cd06460ca304004207011b9170e10fa09148702470321b681b6e06f403788389c092495d5121f049c0911049e09150f5f428a878a884fa49d8ac8c36e873f417100b300659433306518b1c890f8253049285579c51824e048a8653a68fc21e27032387a58020914903a4a17a57881b7404924ad281bc80de8890f436d01ba4b1cc1229285e890f449b858e5194e866121fd148f0ad506d9037a101a88d70473415ac854e02c68203d11cc0b3f44832143431e45a6c657c1b151b1c8672033a81b400d9c0caf464fa3279188e1c21451f83d9c383e1eda1f0c07c5431b19a782eaa18442d308c3742f6045e0362c19b02c1c30de091284d444d3210c426641ec51ede85840313019b02d5a327e2d160a8e4a65a1c55112c06de33dd04cd0382839b8b564395920526866207494560d94036e80db80709070b838bc0e34071c03900391c1cbe0e66073f06fb90f281a190a7607a882452329d36d81b99032ca19880a5c0a8e428c86ea137ac1bda472ba1cb51b6e06de070f8375c148e849d08b9048a42ea224f8173e6d720800848a42eb2329d289a05200249243f80de886f54a23011710db40db7058f8371c0e4c0e5603830175116fc0ccf0ddd817212d4684b8025c89c7820021759170e087f420481038103e05994310818c00bcc95ce03f721fb00fa00fd608cd019b00c224c7e0800848a43ca81ed1343205d4449f0173821fc08b7422e22258102c881f0af1945982002329d0cb405c603ca017100cc21a0c465f02e3c151c86f4452b01b6813bc0dc703748117110fe840e040f8207813f41b7f0daea13a0dbec18040ae8466a1e8e8f5f43d71b788266248fc362c19b01e9c1b7303e901fc0cfcc1898193e86ce433a83638282207a533f3099e0db4a1710dadc329d0cb29b4c429701640151c8a3f0d5921dc80f341b371e5d06320ca31b5b0f451aa109251b4c4dac26d543ce45a3d0dd290483419040042eb21854081205e205e3818200ae885c60aad05d64653a18540cb29b35029702a390a4410fe045ba11712d1e95bc044b021e80bc40bc703ce215580c1005620ae51a4903ca1b2182452329d0cb2852e02e702a390ba88522072b243f80db408b7437a164e83a0a3a1d0db40dbf0374839581bde40c2347e100d0d59250742e341a8b0d2ea6a4c35ec9b100d8886c4c0fdc8b761f9f05ba02de0fe683361b0e83f9216e83f646b5d0d9886cd46cfa19c819ce0678033881a241a3c069c03508359c1ade0d7a0360834fc0d1011cd02c686a3034568532029a9af483c6a16e83c74122534369ad8462386b74324c1ae44637813b413dc88c7023f0203d123e882705cb04a58d6f013b413dc847e0407a105859fc239c282c18d80ab80bf6459fa239cc6546a24d4f46a451af48d7b435f235f90ce40ce7033a833b80d220d3e034201ae01b5c06d2034f01ad035720caf42c6817280c68066442cea2cf90a600a4e02948106834de11d6188e0c9f43272301c18de04ed04bd163382452329d207494560d2e036e80cb286dc029706864151c85d4449f02e7c21fc04924b4781bd1148e86da1c3d171a0d2ea6a2c195e86d04369219c80cea06cc035f06a450fbc85ba1f7505d54d460327d193c862522e71a4b0bab07f042dd0fd682eaa329d0caa0662032ca693834b8971a0d2ea18d00b941a6f4366219c80d12069c06b3835bc1af406d602c6819910b3a9a1242ae018945dfc69351af48d7b435f235f90ce40ce7033a833b80d220d4e06d7034580da4069e0332247340a64694634821fa2341885c4037a21ed50db406e92dff0635023801939090284f2140f1a2b4d1b2301c4bd417103ef417552da48c0703010bbf83a601d551d5c8e9e4d1f816e8201a679233821dc22e3405ba1fbd0741474323a1d0db40dba06df81ba40db80def2c7f0489429e268bc195e8a4e0294813b4b5c4311c2c66864e44ff04ed8cfca311c193e86ce433a83638183e5ed211ce12060998269e080085d6454b815301f768fbe42dd1459848324764b4b439590e5a86da036f01bd01bae58fe3262327e091285300527014a4cfe418d00c6a1f2a09148ca745c7819842d16124a132e5a8a16fe197a0d3406d00657a14a04df41225239a053c42928293c09da091f446389ee8c98867d50ce406c5304b0d7a036818648244a1178117e27ba193e964413dd0dd7116f0e5e436d0732850f8c9e8407a265ca0941225145e13b631568f4e33c517022dff14042d4705d54cd60327d0d9886cd43672367d0ce40ce7033a819e00ce20689034e034fc1b1c06880ce523ad81e0e0bb60a08a4734139e649a336c19be0ce0867140e9a6712139e632a319493b6420a880f8244a1178117c12060a6c19b94c9b01de10a223bba09da11cd427b19ab8773866cd09884a82336089cf029d192683a6847343320649a09d8281e325866920ea285110ea105d445cf150e82eaa35e80da05bd632ee074d0bd0a3b9c0f5805d54ccb247350d1286720366032790bf206352df905d54cc2a17e40a0206350cc7a2618975417553222862202f5032bd240a86d1420a8339c1a4e263a193c86cc4367219c80cea0671034e01a840da00d8e0276063b5149c17b3195f05d54623818940f5818b20c9a8654032b085f9090804758186c8c9e436621b391b3c98ca4339019d419dc0987036801aa00cf80caf4294014f113ce0907458782c38214c1755177e8d7b46738349c098c898f420a933f82eaa29980a6c19360c9f219c80d980c9e42fc82efd1af686be4673819d41a4e0d1604c7a10048e6c12250d120d2608e6a10c810cc0401093b84c58c9704898c54832bd0c6a0c9e4367219d41b1c609608bc08bf09eb09cf029d014c80a6a0ee703d6191f83662367d0ce40678069301a203186263a0baa99074623818880e9a17a14c88832790d9886720338835e8177e84c4101f05d542fc81404177e8d7a46bda19c819ce0685069398f78c7301d342f4285d54c7a832bd0da086d143390339c0d0a06cc0693832790bf2050104c721054483418d4193c86cc4339019c40d3806a1027605ed4503c1225101e842942190219c0b0a160631b40caf4c6da18d4193c8d9f433c01a2031a489ff027904818c6805d582eaa1b4531520ce70c650349c193c85f9098d05d54c6086328193c96d242fc835ed2aa0131a0d988d9f4339019e01a4c06880262a10540832241a091285d5431a832790d9896f44339013100bf4067103580203d0864086702c20581869f234fd0ce40ce706bd01b400d9a61921dce074d314105d5436821b490ce40675036601af8193e96c5193d07ac0bfd260181e9c188f48e6a1a251a2c868c4b87819c80cea06780b2381b300d7c0da730c904894c398327d0d9886cd46cfa19c819ce0678033881a241a3c069c0368034fc0d1004ed0b23813d9195e8530051b0247d101e88df04832209c0b9812960c42062606238189430c684ed434e21a750d3c8672033a833b80d9806d206bf05b48657c122530a00c9e43662367d0ce40678034481b400dac06880657a5bad0a600a3604f381991123e8946090305d54c1ea18d018ce0bbf46bd21af91afe8672033a819e00d0a0d3e03628345819de0f4f03ca060a83d4c1755195e86d043692369d0ce40675033c01a141a7c06c5033a01af80d180bbf47a781e500f52863603d5216d4304804f5429a8161061b410010912848a44630231c101e891f4413024fc11be0906421204664235c0ec643d422c582e021033440b236e8154e0e470a2ca16650b8a05a202492175121581bd213f60f4e0bce8591c2d9a0caf4368219c80d980c9f464f231b8be2c5ec82f428f4e0bec8327d0d988d9f4339019e00ce206890350835e80da016c34344047342fcc8530028f16638244a17552fa68c6e031a82efd195e860d0b6524c7d0a64092e0a9e09078be9032790d988672033881a842f6a14120baa8c6e031a85f14195e8cb6031102efd1af486720362854250a645ed20baa86d04368a1b490ce40ce7033a81b140d440674035f02efd0bd417b442990140908e4203e0b0830de196c186209d8869c434ea1a790ce40675067701b300da40d7e064fa32792f460caf431a97a1831105e7c0f4885111e8f05d5463713e28244a5c3c239a178c42780277c146c0c9f448fa1b311b3e8672033c01a700d1004ed423804818244a17552ea29759431a85c55149c0c9e433901b350d9c8d9e433881a8419ce06750677014151a7e06a8033e01ab808e004720473814f1123e969644e7813a009d2092604638109009f086260407a2a3c0a900549079b01f791f7e8ecf47bb23d9d085285b502b522c1c2dfa5bfe1f1e04ed434e21a790ce40cee0366035f8b6945d2009da869c434ea19c80cea06cc0369048ec64fc12250baa9715433901a841af406d00657a311c193e86cd4367236791b3e8ce7033a833b80cf00d3f0354036380cf806ae0344013e1118e091f4293011c0204e85054483213a418dc172042a401524100e04294587056a82eaa2efd0c1a128d498fa15e4617c16d416dc3f3e194e874103a2167b834281b30193e8c9e427901400240c1a251a2c868c4339019d40cf006cc034e8369c193e8c9e4276a311cb3041714b7ec5671173c4a72206692362d1f05c421fd05d5468b21a310cea0678035f0369c233e2efe0baa86cc4366a19c819ce0d7a069f82efd0c4a13da091285d5464f21b310d9a8d9f43390339c0cf006710344835e80d820d3f0344013d909ea8625046382efd123e880f446f82fd9082c241a0baa8c9f464f2189418ce2efe149c063508219663831101834251a931f42bc92678312831b85dfc12250d1206a10ab3891f8653a1c501d0c166e151d07090387013b8284413d5118e247e0cb28a5e151d110e1c4d169a0d1306c5186d065d032e126486638327922e830da09ca89c645ff0c278346091f8245244840924852d088b15db8b4f0400834d01b40b1841b40657c1844b4c422dd08b88896280706d0493b0c368b1a06d0861ba4e144d3412250d98927543390231ca99c19c80cfc229a080088b74ade0225840b414b4112e0a8e4aeb88b78344a1a310ce4067803660369c193e8c9e4623167a829e23279198e14aa0cd219660c6832be194e86f0437921b681b7406f803a081c5012ac8a8e45cf8291832cc1b140d980c37465b0c9f8743100e824521b650db40e26049f0a8e835081b40140c8635195f093e0915052e151d04004653a16e02b3808164234012210de0906245c781b680b9c51e609148dd6037b145d844b8492820021b700de40816446b0485849f910e8623858cd193e86cd46738d3f820021088107e139a0800848a445ba1171112c089728530400445ba1171107e040e102d06721a7d0a1f0623828dc27b44280657c1001121e84884477101f82452329d129c0a5e0487a1bc10db4074102e206598b0e0c36829c014c408a4867e4339127786c7258390cea0634286106c546c721b210ce40675033c019c40d1206ad034095f08362a36390ce40675036801b3822e432be0dbc383e2c04100212f413e20cf0068108a507424aff0e868557857a48f1c36dc1b7406f9036e0205911dc044c12ad0d7a46bfa19c80cf00d57067784224a604203d2112141b02b6210604534143818de327a284c363a214606322193076945ab8ed682d714a48ae705628245244351b7406f20487a253c129c05d4454721cb91b7e1c5a0e2a86de1baf094e151d0f5f450f8f4782eb215d12b9c0bde0bcd05d642b8a2fe82ba456cc20043f3d0b541fa2243c46b6091487414743a1b681b7e06f006f78124908d005d209110be70c25043a08b9040045bd01221121e85d44208823e9168c15c6081c0410135d0ca7437a21bd50db40db70713039580e240a8e42ea219a052fc275c3d1412290db286dc436d036e80dd206f6022e221dc24941229194e86dc494e236e80b9c06f60743100f82760a0688cd046043d441a540d344a5a13ae3b1a1d9c89d71ecd0489428b03edd0cd814f211ce0c6f04832503c64f419e06cfc16a43d5427784fb41bc10de48de7436d036e81b7e0e5e03a081cb00e8053b209128671034485294407c21b80c22269e1c6c871c438ea1b681b7406de072f01d040e580e7f29d904700293050282eaa554d17de553e101e847211ff06d228d305d545e7861a866304a582eaa2fbc4c7419f90d008672067701b400d5214690a79080f44c72339919ce349e20f2203e1c4c8714438b21b681b740dbf072f01d041cfc072e29d905d646df254a11b7e0c0f060701cc02f34339c351419c42a228414101f080f4214a19c50ce433da0a78851c123f0689123f04c113ed048a436ca1b710db40dba037801bd80910849c092506d9436e24a710db40dba073d83a18a1cc275813ae1ec20ec489d61e2d047202380203d21148671425714ee8338a19d10ce4067503428345890ac1a700d4204ec0a05049242e7100e8a6b0ec683b6a27587bf435ed1afc8d7f4673833b80cf006a2034f033bc101e84ec0239050282eaa1e911dce0f2703d701eb01e9c07a943d521434177e94de4257035e929bc86720232140882eb216f00ba8943946070303c2f3431782f342dec11ac12220ce21417101f05850f5109064238945f8244a35e90d7c8672033a81a141a2c53121afe2efe13ac3d1a1af486be4339019d40d8a06d2082b04e6885cc17550c14186a151c8e26438aa1b680dbc142d06eb845c848fa473408e2241a128e167a0ad894ad455b10468340a19e00d9030da0884422a091290a8048fa41910cfc86814a4aa19c80cf00610036801b2085bc17550ada856c454f815685dfc17550c080c06177f0441123f0efe075703de923021daa091290a8030ca247d239a06c5452782e580890047128b70d1e094b067e4340a19c80cf006d00364147b8a34a48446abc19c8344c1110453417992264194a24ec1a260bac8ca7463f819040cb285e64743236e872fc17140ba20b1e0b49088e106f0444123f1469186f0dba1d0d07410cb30b7b02de078d836d0e2e834d01b40203a32be0be0104a09148ca74249212a4173e045a432ca171843fc3358840c19c836b41229092486f546db8373c22741190483c15b52330241e11cc422a0ab2203e09248897116f04a543390d1e881d215c51b741c721c4c8715438b21b680dbc0dbf037a0375c0e5c40c209148490044b822dd1bae90fe436f14338653a1bd11bde86da06df838981cac0e870547217510a4205ce0cb30c7f0ca30ca7465321949197c06660cb3049a123f071502908a8e833a81b3864f41221227440ea0800848a436c81bd0102c843909250624177f06750356856a83630c37893b0c3782f721b0119ce06c60c31085f0f510b7a05bb8fcf8244a2578095a247e20c4243e0baa869a06bd02efd182e124e137d05d54305061886cfa19e0344417142494189412ee4a360ce4355e222830de0d0a241e0b740aa70ae3104e0d990b8e22d50876102d048949e8a299827ae13f64202810c810cc0eb6093ba19c80d9849e6239a8689468b21a310ce40675033c01b140d9806be06d383279193e91fb02eaa18610c140cb60657a319c1e9c2efe0ba88b9e0925048a4653a295c0a580492432ca37bd1b7e3a1e0baa84b604b703a5c239a90b50d1505d549e6220180bb405dc262f05d549dd04ef4278a13b645d782ed89a8c122508640866075b010042586131748ba922a82eaa18280e9a4eda0baa880702ec82edc9814122523ae09064483a4e41118e0495024b04b0c26a2921e0407a10640834082e092fa319c273293a0433901a68273a137a0d980c9f465b12db834a81b40132e8610195f1200430c219c80d8c869a0673813790d24097b2713136149c004e10261c124d0657a4c189a541a54132e84d4430c2412834cc491024241207094f080f894204dd50cba04d208ec21a550ce406a40366028f913ce327e091285d5498704d810ce40689034a81a681af406d6048fa265d177e8a4f0251025180c2009bf4657a17e433244d6c9a8435380d98053c464fa14a08dfc1755269e867203660327d0bd41351490f048a9105c203e267e4baa240c0489434481a68123e8a4f24110c9f436621b350d9c86720673819d40d1206d50354048bc29e41755100c08070997a18280caa06184362a36390ce4067506cb034380d9c0906492c0c9e82eaa2efd23ae0d7a46bda24190ce40ce7020c8239808e4082e0366034d81b2e101d24af0c9f436621b350ce40ce7036801b540cbc32be1e4e4c0a0e148e16436d036dc0de807410713841a0918412250da08da74339019e01a9c068c25bb0a4f123f0c46032e0311c25c8233e091285d54975a101408640866075b0245c177e91d708ff035e90d7c89074339019d40d0406cc03690327d195e8c46062388cf87a701755101e867148d6a19c80c144802091286824683219c819ce068906a78247d149e14f20d0a06c90483a1190118e315a09128d8e4364219d40cf00d0e03408241d092a229e2156203e0baa854902a503ee9162c0ecf4222830d920a016060baa8bae05d7817600bb205da0937846f8235a09064483a4a81091284010473011c8253c849609530327d0d9886cd4367219c819ce0675036801b540d5046d60baa862202f504a40249a1294193d074d101f04ee0a130401046f9281836ca1b710db40dba072b03a1882e4265c80f44844657c32bd18f686d146738d978367219d41b1c47ee193e85ee4366a339c36041225091a0a4f0224047f4657c17550bd40c1e2485048948f1091f82b6a444c61bc339c6afc1a080d9811fa193f122a23f110b3195f069a137d06720d8b06cc46cfa19c80cf00689034412688244a101808bc08be024703c1c0f0c485a239a241e0baa8bd705eb0327d22e830de0d5a867506c70c36864f22fd90d9886720d830db646db8dde836e081682391256863d8c9e84730c7b82eaa2adc08340bbf4483235e90ce41a16105e13760a5006184362a363d0ce40cee034481aa4239a14f20cb8051d064fa265d0d9886720d2b049245472436837a4311c657c11c048fc1249102c86f646dd06dc8244a1a280d24091f4463897b88068a8e8244a293c0a60091f4497065e82eaa3279193e85f90633813790d348d3643390339c240086d1237f0671433a219c80cea06cc090021b488e1419c8338c475c24144734483432bd18ce1992242018620ce41b420d8a8d8e4339019d40da006ce0657a319c64f412884df419c50ce44802240086720344847342344241a0d8a186219ce1b460a5047e2137e8635131f11a30bab0624031288cf82eaa26f90d348d3643390339c0d8a06cc06bd91a5864fa17a85dfc17550bd4062208f40caf831a0664829401861137c86c54339069a82c28c3682eaa1a251a2c8672033a81b140d9806be234b091f446f880f8269099788df21a151a1c86884339019d40cf006d006c70367c8e1c1225095c04ac123f06894346219c80cf006c503660369c0c308c9e464fa319c196c32be0baa868548bc217550d1091a2433c017a81b3e327e091284960497014f10a500caf431110ff8427080f82eaa19c519de8672033c01b140d980d7f064fa2efd0bd418621a1c867506c7061883110caf833a86be829e234390cea1aa2230e1ea2084a203e1a1e8cee0d5d07e6075f81ff80f400fb707fd01e200fdc8edf48c107c085dfa189064fc311832f4130012fe291e0c0a3d7e0a5014f209d23b1a139e04e90ec905880839841e42100867e4340a19c80cf006d00364108f85dfa19c86bd414a0657c1861221e1b3a0c6c2efe188c327e0c4c04650b29059448b586cd833906cc833906a1867386b682e310fe85c71167841f890f82002122921e089d608ada2158085a0816436e244e41b7406f60925048a48a7041880ba8890f472b21cb50db406de037a0375c092484a608b50400424524500092486f4437aa1b681b6e06e903780373c08b4890f441f844e8245212a4129e045a4487a37591b741bca194e86d9436e21b681b740e56074310d882eb217f017ee19a62070048844ef027dc237410010ba88e564396a1b680dbc06f806eb82559083a22de194e86f446f7a1b681b7e0e26072b03a1c151c85d442e310e282e310e183380f5f82b6236390cea1ab6177e860e186f06751b1d10480925048a4653a1bd80e28072c0743012490ba884aa05cf82a390cc219661b740714151d060d0cbd048a4653a1ba51bae86da036f01bd00e82072d024921965173e1752132e26fa0a5c196609148ca7486c817510b8c10e1024921bd11bde86da06df838981d0e0a8e4334065982452329d173e04aa032ca2a390e8286da1c4d10d5091505d442e302e7c32cc39590e5a872e436d01b781b7e06f406eb81c58092488b642540a8e82eb2397c1cfc05e64328a17f065341225101e891f420c012b44534147432f42a7857dc12250862043208a3105608408c37882b0caf821b091f8673834d826ec1af90cea1b4a09148ca7437a01be00e82423a0db4395a0baa86714852907982eaa1a2520e686720305102882eb22f780be4329a0a50137620ac0c364842a299c0da28da64673833b81a6c0d2f209306aa46ab219c819ce06c5036884158842c12490cb28478052f0956880284898213080f830ca26f90c22265e0baa8619461b2182819ae32be0912880f422101098114c906404af091f8338a19d10ce40675036281b48836c1a250d188672033c01b141b4e10560657a335c61b412250f4a247e091484b104b30492837a049282568221c45341bc10de486da06dd01d040e58100d0ba9062e0bcd048942470caf866b8183461bc335861b4339c358c243d0910847a046b88168362a19c8358419c86b7c2ad80b3c84140ad90ce70d8d099709bb06da0de90bbf4407a35fd0cf033be0ce406cc193d06da06dd01b640de40816423d090f83070bbf874304034819c10010db806f2040b211e4487c37580dec072c022e222dd091485d4425481278249419c86af41b6836cc1b1430cc28dc0a1814f2080086dc03790243d09108479046b081684e784dc829409bf83080147426a412490894205a09148ca7437b01c501d0c100d0547214b40a5c049245c7865988008ca7820021b700e120e17040b2277811ac27da101e891f433a219d468b419b819be1966

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 18585 22680 == neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 18585 22680 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 1 (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 4 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 4 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 3 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 45 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110)) (b1 : f 1 = true) (b2 : f 2 = false) (b20 : f 20 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b55 : f 55 = false) (b56 : f 56 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b110 : f 110 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 4, 40, 65, 77, 79, 90, 110, 113, 123, 168, 193, 206, 221] := by
    by_contra hno
    have : (neg 1 ||| pos 2 ||| pos 20 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| pos 55 ||| neg 56 ||| neg 61 ||| pos 84 ||| neg 96 ||| pos 103 ||| neg 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 110/2=55 by decide, show 110%2=0 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
  · rw [show 221/2=110 by decide, show 221%2=1 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b2 : CertH5.Sinz.extAssign p w 2 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b110 : CertH5.Sinz.extAssign p w 110 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b1 b2 b20 b32 b38 b39 b45 b55 b56 b61 b84 b96 b103 b110
