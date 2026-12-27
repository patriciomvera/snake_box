import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 21442020302851) (leaf 39034206347267))))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 78624276406403) (.fork (leaf 83022322917507) (leaf 91818415939715)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452888604806))))) (.fork (.fork (.fork (leaf 118482109776551452888604804) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (leaf 94018647187587) (.fork (leaf 111610833232003) (leaf 1155085)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15944059559941) (leaf 24740152582149)) (.fork (leaf 42332338626565) (.fork (leaf 24740957921293) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (leaf 81000834017453136196747268)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))))) (.fork (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 95118293049477) (.fork (leaf 112710479093893) (leaf 112711552835717)))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188135269071143044) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 17043571204103) (leaf 25839664226311)) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (.fork (leaf 113809185431687) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 96217938911367) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 120294539230241169366663302)))) (.fork (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120900256527653245146988680)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))))) (.fork (.fork (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 99516071190661) (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 122713866717087114120544390) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073))))) (.fork (.fork (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 1812094987) (leaf 3959644179)))) (.fork (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10403078283) (leaf 12550627475))))) (.fork (.fork (.fork (leaf 12550627467) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 52229017165851) (leaf 17044242358287))))) (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))))) (.fork (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 35736342749209) (leaf 35736342749201)))) (.fork (.fork (leaf 35736342732825) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (.fork (leaf 54429248413699) (leaf 124805644050563))) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528357404677) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 1368103)))) (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628540203047)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059360903) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 33538124898341) (.fork (leaf 59926403964965) (leaf 59927477723179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 59926403915789)) (.fork (leaf 59927477723149) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876))))) (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)))) (.fork (.fork (leaf 1433647) (.fork (leaf 61027123585063) (leaf 61026049777679))) (.fork (leaf 61027123585039) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)))) (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))))) (.fork (.fork (.fork (leaf 1450033) (leaf 62126769446959)) (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929)))) (.fork (.fork (leaf 106114751783085) (.fork (leaf 130572843752768134553338000) (leaf 92487031319405306755432466))) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1482805) (leaf 33538661834789)) (.fork (leaf 33538661720085) (.fork (leaf 64325524299813) (leaf 64325524299797)))) (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996995733)) (.fork (leaf 134702859460757) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 34638307680295) (leaf 65425170161715)))))) (.fork (.fork (.fork (.fork (leaf 34638307581975) (leaf 65425170161687)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))))) (.fork (.fork (.fork (leaf 135801968320663) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (leaf 35737953558569) (.fork (leaf 35737953558553) (leaf 66524816023607))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35737953542185) (leaf 35737953542169)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977645)))))) (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))) (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759)))) (.fork (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207))) (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289))))) (.fork (.fork (.fork (leaf 8657575999) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559217) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))) (.fork (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907571875973) (.fork (leaf 125907840311429) (leaf 136617030286625992707948676)))) (.fork (.fork (leaf 1630279) (.fork (leaf 56630151028807) (leaf 43435608825863))) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))))) (.fork (.fork (.fork (.fork (leaf 56630687948871) (leaf 56630687883271)) (.fork (leaf 98531217785703672605851654) (.fork (leaf 118211393167559) (leaf 127007486189767)))) (.fork (.fork (leaf 113812943986823) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 44535120453701) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 110514274869385) (.fork (leaf 128106595131529) (leaf 137826103698209809360273604))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498)))) (.fork (.fork (leaf 138430640403998419151503498) (leaf 1679437)) (.fork (leaf 51132727140421) (.fork (leaf 59928820162629) (leaf 59929625501773))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 130305886871749) (leaf 112713566560397)) (.fork (leaf 121509793849485) (.fork (leaf 114912724033677) (leaf 130306155323533)))))) (.fork (.fork (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (leaf 61029271347279)) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405532717255))))) (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 114912858317001)))) (.fork (.fork (leaf 123709085573325) (leaf 123709085573321)) (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 140244250521373594038632592) (leaf 140848787191137255437123730)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545))))) (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426882073)) (.fork (leaf 66526426865737) (.fork (leaf 66526426865689) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509721) (.fork (leaf 136904298930377) (leaf 123709622395033))) (.fork (leaf 136904298930329) (.fork (leaf 138003542139035) (leaf 138003676356763)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 143871470688569400049107100))))) (.fork (.fork (.fork (leaf 1826911) (leaf 69825364418591)) (.fork (leaf 105785658228184424664121374) (.fork (leaf 123710025162959) (leaf 140202833862871)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686)))))) (.fork (.fork (.fork (.fork (leaf 123710025212113) (leaf 141302345490649)) (.fork (leaf 141302345474265) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))))) (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))))))) (.fork (.fork (.fork (.fork (.fork (leaf 7718396003) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635))))) (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15504007331)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))) (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197)))) (.fork (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66528037642343) (leaf 62129454243913)) (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529)))))) (.fork (.fork (.fork (.fork (leaf 62129454227497) (leaf 66528037642313)) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))) (.fork (.fork (.fork (leaf 61030211084387) (leaf 67627280851043)) (.fork (leaf 67627415068771) (.fork (leaf 67627146567723) (leaf 138004616012003)))) (.fork (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683))) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129722662957) (leaf 68727060930637)) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)))) (.fork (.fork (leaf 139104127590605) (leaf 139104127590573)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103)))) (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))))) (.fork (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 62129856946257) (leaf 62129856913489)) (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))))) (.fork (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 151125025727869210456785108)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975031351) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))) (.fork (.fork (leaf 17114833147) (.fork (leaf 17114816747) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))))) (.fork (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))))) (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4292879)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4227353) (leaf 4260121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4276517)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289))) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4292911) (leaf 4210995)))) (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4358453) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))) (.fork (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4260167) (.fork (leaf 4227401) (leaf 4260169)))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (leaf 4342101) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4227421) (leaf 4243805)))))) (.fork (.fork (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813))))) (.fork (.fork (.fork (leaf 4211047) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4292973) (leaf 4309357)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987))))) (.fork (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687)))) (.fork (.fork (leaf 4473223) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4424077) (leaf 4440461))))) (.fork (.fork (.fork (leaf 4407695) (leaf 4424081)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4555173)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255)))))) (.fork (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))))) (.fork (.fork (.fork (leaf 4506033) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))) (.fork (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887))) (.fork (leaf 4473271) (.fork (leaf 4440509) (leaf 4407743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4538821))))) (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141))) (.fork (leaf 4440525) (.fork (leaf 4538829) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4489681) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4407767) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473319) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))))) (.fork (.fork (.fork (leaf 4407799) (leaf 4456951)) (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 4489727) (.fork (leaf 1204235) (leaf 1138707))))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 1794059) (leaf 15033171979)))) (.fork (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))))) (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))))) (.fork (.fork (.fork (leaf 12080021523) (leaf 12080799796)) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 1794067)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))) (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 10200834072)) (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696)))))) (.fork (.fork (.fork (.fork (leaf 98966247473176) (leaf 100065759117336)) (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216)))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 14698086424) (leaf 10201423896))))) (.fork (.fork (.fork (leaf 15771828248) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948)))) (.fork (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 100067101294636)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 112161863598126) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (leaf 16308928564)) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 15772074038) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907)))) (.fork (.fork (leaf 13691740236) (.fork (leaf 1794107) (leaf 15033172027))) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 1794115) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))) (.fork (leaf 1990851) (.fork (leaf 112163608428616) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 13422714952) (leaf 16309092424)))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412))))) (.fork (.fork (.fork (leaf 16309125196) (leaf 15034179680)) (.fork (leaf 1794155) (.fork (leaf 1794163) (leaf 1990875)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5a52425d03adc0eea07a003d521eb01ebd6806091a8fff2d242231c124e0eaf03ba01e151e1e0f16b403048d47ff968850a540a57076301d901df40fae07dd03eed1f7c07e22c78a27d81974068903090291cb44a84b62d11a35e90d7c8d7e6062234780d240d2602da81a381ab4069c26dda167a94dc1e4916f749b213ee04b631fd05d96d04168690bd80c2f03f503ffacff5685d0f480f5fb3f95a13477f01e201e2f67fa1ffe5a0e03fe03fe80fd167fab4145a092d00a18f2cffc3b3ad0043f6ad00c3ffc08720eae075b03b5d1db40edf04fb59fa830958e683ff0184813ed669613ec0f5aaedd59f0476b03c1c0f500fce07e781fe81fec59a54613596f8200367ad081a0f5703d759a782ec366fd178c0c7a063d819a41dbc078a07e303f6c176e0cce2cee9506c7f3415e40d1259cf42da82dec0f328524065f21b890dca8d1e034a035180d4504bab1648a470309019790dc486e5468f01a500d1c0d46035115a740f3284b8271ba1679d20c1001b376881603b659a782ec366a90bc20f0e07df83f58176c0bbb2cd703cbd0970541b2c8087f1acd6032eac9dc2d18096d3ba20800d9a642060184acd2c184ac9d43ffcb2705993446383ab80eea078643c481e30b334541b0f035341078322d38b32a0cbaa6110b7b2cbd8ee687ff965f91dce07a107a381ea00f5487ac07af1506c0f4ad98445bd02decb2761e36b1648cba0344964bc0f1a84b8b1ff597a476d03c3ec9d41a26c9bc3ffcb2ec0ed703c2d93aacb723b581e0e0fcf07fb963ed0af20689b26d04004246b656d08c80465049301df00efc0f16065d01a24a836555a6caf96576935c16d416f7337a0b3c0b4eb17f59432c9d21001091a843a043b03b1c0ecc0edf2712216780b440b4603b4a3b3da8f6d21203ac212d81176869a468f01b982db55e82b2748edf2712363ed168c0b7a05bd81d610d1364be148e0689b2670eb7b1cd0a46b2670fdf6c98b62d6c97d4cfd08b9640a1fee59051fbf05242c9523b580f5007faa65505d86c8ca17880ed80bb605dd818482d0ab37f26ff01b791b7e8d1e034901a380d4005b96f0d040042ec3644912ec075a0309012da944c3ffcb21e0ed7aa79061229a023b1c0ecc0edf0767b38910b3c04b628e3d24e876b03c1c1f7563fa197546fe16f658b26c5c33b087ff81e10b1681fe6a83607e403f903f7c0f4c0ecf04fb95e7d0b6a58f06a0d87da84fb1506c0f0007f10767963a02dca0689a76504b6052345778200a12390872087a043d810f81d5e0764076d81dc013ec068905239480d2d268d46435234ca4ac1c1892468f01a480ec08ebe42600355c0d2206d4026cb3c0088600997075da1d8909f8053502a00273d21dc279eb164d8bb424101492be1c1dc909704a3d46ef2377c0ea15df216f55eda1e5c8b7baf6d05d94332a3ffcb11a863c063f8190419b60edf03b883c580f180f5e03f103f680ffc0bce02f503fed13ee068902d296259096404b803cd218480a49494aa85207f8465d0291c0c24588e69b614b243cd4319e97b412351ffe57c42c38a14a814ae0ec603b203bdc1df407a007d703eed0fbc07e12a3d83edd13ec54754259012e00f248a4602d101a240c2418fe6702cef682ec23ffcb0c08bc605e3819a41dbc077003c503c5c1f8c0ffa44fb151d5096404b82baa079982ec23ffcb09e85e102f101db01db60f0e03c403efc0ff8d47b03fb227d80d1254754259577e834495ff813ec5848421c83abc1d6f5f821ffe58042c2181e140f555f8ab07c88c703ba95d4caefe3c1a0800d47b2c0e9607cb06a840d0773832e80c254d86080085d86a3aa157015740abb02af03bec080a040802ee02ef8b0465612451d137b419740612a349068d03090291c9bd1468a096404b8b035077c03d081f62bdb410010bb0d81044bb025dc1e9c878d4309016880b72dd06080085d86c03a3bec08100bbe0793a18480a494696af2a878242d1575c87ff83ab81daed47b2aa0216883b4c10011ffe04f802ac015640aac57f242050205808720ed7465d553b87ff95fa9118e0efe03c3232e8148e0612a403040042ec35f2cafc8897604bbd51287ff95f840fd1522aafbc8ece0523d33f820021761af6c855c055d02aec0abc07d80202810200bb80bbe2be814c903f2c11700b44388766f901532a63c10011ffe0817020603abc0ef854750f0b05a5af85575caebf0fff03fe03fe81dae078503d503eec0fd009f707ff950a4168e1fd6af3e8fdf6bd801694a852531a0fe957ad45a7150a43fa55dcd0e748dda03760cec01e5c8a462baeb50a40b4004b603fa35d3c19754bdeaf308fb66bcda167a98bc1a240c240a47829506892bcab50a629055e4d148d54f2a8ea84b202ad02ab8097010696bb7a1e550e0c8ddf0379039f8aea2075203cb34c69a60cd64a2b4f0bc66ba7432ea98341688aef45ece201a05a5749306de4370a34780d28068e06a3034e9bc8412390cca8b7e05bfd2d282ad412a87ff81d700eec0f4603d483d591eb607b02a11a1848148e06892a0d81e9916f754a20f2c8782025b564c820021235a8528464023282038092255e20ee50a46ad390efe03c45429879783c9ea14d591eb03c123508b854291f41a16780b40564403cb33b291bbe0dde037b01bf01c3e0e56073381cd41cfc074a1259313ad66d8064e0321016a475de56a22b5301e45ae1097b8431b018d41b4c8da7436a21b551a3c06900349034981aae0d7a037481ae01bae06a406e781ad0ac1843da078fa2a79ae2056124834a1c190de407522b2501e4120374c9e0ab004fc211123c790e748a5f06ed1583c3c8410010802848d63cd156b4adb8855821112fa8482b2073a473b237680ddc0e9e070795928888c8790441701078867ac16029948103915fe8d5743562267811ec056c068f01a4030380516434a81a980a780a7a0214a125519ae88ba02374a20ab092154820d28e07438321bb80de40e2e03a9159280f20c33d60b014ca41aae86ac46ad234780d200692034a836980db006dc06eb01ba81a6e0dbf26fa017611e3ed6b3429e029e887b4cbd9466ba18d0133c4fb21aae05e58246a176520360a9e466ba14c00cf80495432e211e80b920c0e22c7068199afb0ec10ea4b6b820d316da46370ee208f3512161cfd584624fd54e20bb0d64e463d031ec0c7c0c7e05db83338199e05a52b28a1a34ad1c85a2aba70fef699233b291bbe0dde037e039581cfc336c2b3a02dbc83e84efa61e9234fd0d408d1e034801a481a8c0d2e0360036581b3e0d371d95564682d002dbca6a641f4277d234f91a3c0d6f036681b44acb68aae0834b13ad49648706437901d48ac94335f03e621f5508f2431660c6d643ab1c936e189d6a4b24637112658760054603eaa84fe18bc18480d125575a6a906890309533e8c5a8ed5eae9414a089d6d5af49650c6e865722e149d60acf8294b79282a3014f0ac42048d42832235808d8049548573588c6a3c1761178c0c7a063d831f80cd20bb70667158a80c240689271ba16780b4452c81fdf05290294029380f3287cc43eaa12dab0dc1a400d7137da0d6a86b6468f01a401ade0d369c0d0b6f023c917949df4c316670b834f90a78172120cd0cbaab5144eb59afa4b2874f55af8352248a0bee4133014ee0a2744d7337a454f41001091a85d842a402a5818dc16da4c4401b991b9c8dcf468f01a400d240696069f0355c0d300691036a0136509b4d5e621f28d3990834040e421281340117685e5449b8261a78241001091a84640232b4e6825b02918316a34e6445fa34f90d408d1e0349034bc1b4c06e606df85ee0a835370a16df56c6091ad4280c5a81181117ebc531e3105b68ab7c97b846d321b511a3c0692034b034f80d484ed54831824ddd8041001091abf952708936ed1aae86ac46ada34780d200d26069701a869a2d07d0878d3bea0bb2c3c00ccb0d7a435f234780d24068e86b955236a9a156611d8c07a007d703ebca83607da4b3f913311bbe0dde03090cec0a5001e4a080086892ac2210341dce0f4707ab81eb8a83607a544fb8169489988ddf06ef0291c0c2433b0290ca16e43c6c1761aae68bc6033483b780f140bb706671506c1fcc89f70523816940c244e3742d114c187f7c1761a94c55572a8015568aaba556847e3a27d808b80b46aa75541b030914dad0904052404fb0117073cac023437b2167a21441001102c541b1d9f040042061506c3c0427d8080285d96aa322adc157c0abf03b301df8a85207e645a714b2189988c1706ef8395857fd54dcaa7ed54042cf01688a60c1da60c253892148e5475430951bf830953408309526b82ec21771d93416e5b9bc2d3c7110933a899904ba075b01dd00f4407a407ad03d7ca83607a644fb0291c0c25549ea6801e3a8046d34102cf14c187a7d546d09740eb603ba01e880f480f5a07afd423820021761aa22897604bb81e801eae07ae03448184a949d53f8aa0009f7034495419aa12541b0767d47583f60624ca6aa3f1eaa0498930793ae2487e3d506ca83e1e56156e541b0fc905792a61953a8a9de8ab703b301df81f5e0fd607ed83ded9d0284f902d101a26a75d53b50c24d90aa8ead41f1e4f3eaca84b04004246a1a240a4854df440b010e810ec076603b603b7aa4dc117013ee54d6455b81df81f5e0fd607ed952b2740c10010bb0d4c62a3aa157015740abb02af03bec0fd207ec0202810200bb80bbe030951a287d701f780fc352fe09d854b9476303ebaa3ac1490096c4e386277a8621236835ea0800848d6a5a21030124d51d6a9508ab703b303f581fb64e814344952a513ee05a2025b4ec9aa39879482ec352910bc2076ca8eb04004246b51d0a8f05493440b010e810ec075844fb952590b3c05a229920769a71228fdd9e308622a9220f27a8eb09f7025b152210b3c05a2299201f94148e0689a67f040042ec351e90ab80aba055d81578080a040802ee02ef87192d10102c2d32482920184a011c1761178c0ede03094e388241541f82ec351890bc205e203b603c381eb40fd603ff02ed81776541f6a1201fc5168c09f606134e7882eca1995a8b08bda05ed831fc0c820edf078b03d7aa0f5512909740eb603ba01e9013ee544b42bc832e80c24534107a7b148a9845506c3d3410050bb2d426455b82af8157e056003b301df81e8e09f72a1581f91168c541803f3216907d4234f5211121ce91cec8dda037703a780e5c540b2a0b81ed1184c4e49a69b05792740a1688a682ce302f710cbaa83f16939d6f05a56f2506890523827d80c2549220c24d96e1fb40bce02f54eb882bcd400869f2d8fa908427de71941995a8248632066fa171277bc1239166e859a445b0d2cc0934844c0b25054e0b49a35190d488d1e034901b780da81735063b32ff863bc10010bb08fff065d01a240c2253da425d025d812ee04bc04bd01d681d6e0ee703ba81e800f420f4703d401ea91eae07ac03d703d7808080bba29f0a12e00f1a8b46a6bf53dc03c6a149016ee09f6a43309f60e2b4f2882ec34f3118f40c7b0334819a81dbc078a05db81778199c0ccf04fb82d1a9af54f2513ee0b46a6b153bb29df14f04a7888ed6a7590fff29d903b5e9d643ffc1f7453b21f770fff078394ec83c2c12080a480b7704fb82d18096c4f171a5e0861677654dada75684b803ac01dc80f2409f7a6ef53a64295016e813ee0b46988909f629cd01d600ee4079a03ac81e480f300ee62713a16d4148f3ec20802848e69c394e0d118e08cf023403ab81df4078903c602d18a71005b8217633ec19e2c0a3a85d505b5a70b076405a353848cead37182dc4c44a9ba93c64a6f48ef707df02d18a6f630ce9b7105b536a9537645a313c5262242d1a78342d1a720c3b7c1e2c07e205a34e268de606cf04aa89bee4dfb0c778557ceb883c001e550fe4078107f383ed80ed007da025c027dc16dc0a47a4330b776e8530cf065da1b891b8e8d1e03494e3a82ec217889cc21fc616eee2428cecc34a1af486be468f01a480d1c06a09df54a9d2769a36990da88d1e034901a680d48f1229daa891e049b93b5a5ecc168a5ea54cce99f4184a927c16e48952440d214b019850cc0b786464f819441aae8d1e422f127e42dc835191a3c06e20330a1981193e065141d70612a4830d4658b186a4866ba14c0a2821a06a642531443ec531a83d081ea0a60c868d2982b3b29155d37aa091cd314424c832e80d120612a51152f92983a2ab882548ddf06ef039581cfc074c19ba0e941182e0689a5e153050344d2f78247219958ac08b7e05d7a1ce91cee8dda06ef81bb01cf60e56847f0d0e03468184a97853b3185c00ddf072b01d080c2b39e6091c8665696422df816fe05c0076b03c1c0f0807a803d483ee81f9c0fcf03fd03fd8a5a4d2d004fb0291ca4820f2e425c138249cbc8526052781f490f92bb889e2705d442ad0ba7839d237680dd833b004fb0291c1e5c84b6a4a5040042ec34a6d156e055c055d02aec0abc05e403b283bec1dfc07a407d701f600fd207ec0202810200bb80bbe2956b4838a4240f2744fb814928dfd4a7875ea3ec146ef81bf00e000e5604fb0291ca542d1a460ebd21d8793a2dd808b94686097209f60523d1bf820021761a510897604bb81e801eae07ae04fb0291c135e8d5746ada34781a4c06e6037202db8fdc42dda14141235a4ee852a052b0295c1d8c0ef7077d527f85bb4db8a93e949b03c9414909c7084b204fb02a7916ed0312a4d6876603bf03bfc0fb20fd607ed949b00f28852404fb5241825c4e388523949591dbc078a078b83f1861a486e2437221b951a3c0d26034a01a381a8c0d5b0351138e10970079944fb4058a92723b1c0ef80fbfa4a35250080109f6a49f05b99ec50b6e88fd09f6292223ad80ee8077607ad138e1096404b82902878ea91d2231c0f11480616ec440d214b010018664423d2906840ea911938e10964055a025c148c11e1c16854797a2dda18941001091ad20342320119408cc08ce040382038123e049103b922dd9a4141001091a8409021d021d80ed9486e85d0100d8685521805b71470a88b412c811768d3743490371c16dd0a6a09703af567610d3e512786a0825cc12fa200212d012cc127e610503519261c0d1e24670b76214b4c9785b710a5a89ec1005091c88cf0234024b8125e0eae03ba81e30a3e251f345bd9471d096c3b9aa39c84b6a3df05b502dc83b99097051e2048b21c011bbe51da4b49b4790979010ba802d059e02d14f0582930293c1dec877966dc8ee20804685a29e27091646ff21c011bb40ddf074f039dc201a05a50fd103c190b45147e852c4f63077333f40097050c742acd12b82da90a580800848d6867d13d82ac015640aad45fe080085d847ff82adc0ab80aba055d815780eca0ece077d83bf80f4807d807e701fa10fd40fda0202810200bb80bbe28d2212c809700f2745bb519ba8d10cc0280ac2db8a22c855902ab146441e4e84b60b37063d4a1dc06604330a327c190e0cd74373309e06e742deca31851861cd705a4e8c54e3b8335eec9aa30c38c942c282d3a05a416780b4443f2653c01f951bbe07008135040068aaa10281d6c0766271221678168c05a20767a1da5a2ac075845bd8e9049d94c1591d7a8377c0e003a87214d2e9b4122e848c43b0a1b891b8c8ebf423a011a4194c0d1e0348032381ade06b620aa906341d7484fc0ebd04b6a1d1040042ec34509096c4f6344bb025dc101e166e0fe0a13f06ed0b76c479b216801ab69fb5469301a84bd0d450223f4172424ac10010bb084ba9f5b429a4371237191b8e86e4468f01a400d240d26069781aa80d9a0da60697036581a6e0d5b27804f918200a1239119e0468075701dd41dfc429627d801e05a22e0ee645bd824591bfc870046ed0377c1d3c0e779f7304b6992f50c7425b010010bb0d0d342f201d9408100bbe287f863d4a210966e287711b0866ba1b990dd08d1e034a034f80d4a80160b3c0b4e719350f04328029e80cc086e24372aa65d1a3c069406a301a88091a93bd42432127099dc59b8295286e24372234781a4c06aa06adb4e58200212350814043a043b01018881a166e0243222ed0d348d37468f01a480d540d5a06e3813650cc08512032884d2820021235a196840a021d021d88534c3ee1b8f040042ec33d8d12ed0a0aa17c84ba075b01dd80f48078e67d8136e116f61e9a0800848d681b21028102c043a043b021dc1d5c0766271221d610b3c0b4602d1016801d9e876945bd8fb3182b23a411d7a8377c7d80c1a6037f01c001cac0e7e03a101d28750e0ebf43b0a8434191c06614371237191b8e8d1e034801a481ade06cd0368836980d6006be28328335d0ce0053119c083ae9a0fe8aaf048ba11d0194c418d2826875e82eca19958444cdce1b2da1ce91cec85500553837680ddc0708038803a780eaa0e27066fa173022a20bde465b817e00c4c21c44274338884dd417650cca867c03330194042d2075e6826908897a6e365b439d239d90aa00aa706ed01bb89a3e0e9e075382f7919be862405f71348863382a980aaa0aaf0346040359bca048c448ba3a791d3e8751423a037680ddc06f026c0038981d0e0e2e039801c486a3e1856080085d8680094009156e0aba02af03bf81e4ed01545bd940780f8c8c8e0330a1b911a4c0d5b280a03e790a4c50185aa43405c806c293ca0308aa6068b0d5219e42cec271c8d96e0ea0933a6761189365ff048d4ceba32980dc48dc7468f01a481a8c06cd035f05a4c16bc85b14254812550a600a9e428804d9a7fd4fcb82002176112ec0977025e025e80eeb3ea60800c296214d27ef80dc48dc646e3a1b919f661693068f01a400d240d26069781aa81ace0d6f036681b441b4c06e60697036581a6e06be06ad93f5019aeb15e21ad227ec194c4f7927bea10390a780a77884f0c9f18af10d699ed53e461dcc8526052783bd982ce1de60802848e67daa233c08d00775077333ec00f028b7b048b237f90e008dda06ef83a781cee100d02d287e881e0c85a288554f7327d7cfa582d0225182ec21768c40c2d1a530410010bb0897604bb812f012f40f47020202ee89e4e1e36852c1fbe214d25a4c0dc48dc646e3a1b911a3c06900349034981a5e06aa0366836981a5c0d96069b8356c080085d85279b38246ad017d0026d3120887ca4f80420110a89084a4f044322817d045ba22ee0800840e4be7cbd98246a2a790a288a67307b0400447b10cfd0a28842802a3278da7ae90a58853486e24372234781a4c0da606adcf008246b075814f409fb054f214510a6460f60800c40d214b0cd6108f04421081d040042ec23ffc0974097604bb812f012f4075a077383d1c0f5007aa43d601010101e0bba279401e350a4820dc425b01554201a8e9e43a9237680de40e0e038301235091cb7685bb6216880b400d5a46ada59b82aac8f4e4349034983f6a8469069b81a84094c0486424d2253c0b8a431411770a470fd0a1498149e376c479f2840079dc19950dd88dde46ed0377c0e44075008069e4285a34e2488da069aa71d8ecf84fb938c9b4b416e83c050cf59c204de446aba35690ca00652068f01a4819aecdfe436e036fcc40c4701ffa4fb3078341001081c8445021288bb820021761203a84d944c3013099bb41001096c167e66b10c4e0b2305d8434d0355c0dbc08bf42302136518ecbfd445ffc0d38344818448a56422398d34e4045230309809d84e39436f236f91b7e86e1468f01a400d24069406a301aa80d500d5a069d4055821234e6820033b40246d0ef47d52be989d8f04954222a253c105ed39a091c87049d87412a7d834ec110c4451f86e7a1ba10d24069478950e772095106d86d321b510dac8d1e034901a500d3406a40693b79082414eb68309451fa744a16780b4407f844fb82d181fce8cba034481848148e4e91048bb3a951bb406ec07034e1a8633838d80e520741030a939e59c38855505b710a58853486e24372234781a4c0da606ad8c57809b4cd180f9b0c6706ff21c051bb406f003760395c1d0d387613ec4e8303fc33a09169c0cba9527061297a94e451fcf040142eca2af8157e0fcf07eb81f9997f21f92168f048e0800ce39436f236f91b7e86e1468f01a400d2406940347035180d5406a806ad034e82d2624fc445fb18e0084a04da428f04d2986681a240c22b8d2080285a402ea21ce91cec8e7746ed01bb81bbe06ec072f81cb80e000917424633930082c883e437b040142168217c59b4343c0d10054d02a74b76831e01ff80d12061102dd231a82ec217800c32061a0ba807c186134e2483474e139fbe05d885b74db8986921b898cec8d1e06a31693a5ea25cd51b4c86d4436b234780d240694034d01a901a4f10ae0b7136e20b700a4794c1076c076f36598200a1239089808970da3049a830ac12383762432a00cce9b40f9a8b6e82df0530046b024197602141a0d4816938ccb4e030bb10a77256f9058088604de44b49819413f04168097524a9e97dd4df697b306be66e08d7e834728b6130fa8d1e05ff90be82ec2355d1ab48d1e0349036981b7e16850bcb099e0477a3b4a3dd229ddd8150fc974920ddf072b039fa19cc92cd1bbe0dde9bcf0ddf762b050113f705596c7f0e5610ccc3558557b569a0b01035588600d5746ad2356d2d260d1e0349034981b4c06be06df81b900cbc864403230335d6bb40a7a031c2ea5454f41765172c0bae439d239dd1bb40ddf073301cd01cf60e5602d4ca4888580455868f01a481a4c068e06ad01a7009b2c63809b505a0804704004246b30d11a1c0aa602aa82abc0ab2100d4346834580d181554074f23a7d0ea0875246ed01bb81bbe06f2037a837f81c1c072903a081d180e120e2e071d81d241bbc071a073f01c18991a859e022e027dc168c05a002d11340c876a4d75423201194124e0774078701e2898d4077245238e9b4838a1de20bb08bdf02b40179597f2899f02b6014590b648546053d213fa6b4a33581eb4168546dfa1a48148e0dc72189019851e5e8c8e86274d160523935410bb0866a02ef0c3490dc486e44372a34781a4c06940347035181b4c0d5b03510136580b0079952860e9b40faa899e61954d4a66a601e49096d163e0918ba6d9871440d214b135089a88a50c1d36ccad83caa12da2ba5345c993007965f603324c9a3c850e0fdf05a4c080085d9614d27ef80dc48dc74372234780d240d26069781aa80d9a0da6069b8356c2fa004d9480ea3c7d87ca4d1f05ef22f7c85444462081d063181ff09ff03c8b0c3481aa101d43c82130050bc120a0e7410050bb28c6704bd812f812fe07a207af817a017ae07a6452381854852c05824573133b40cb4051a1e7f040142ecb27f099ce897b025f025fc0ee807a207ad03d7c0bd00bd7052390a5899d4078e667683cfd0a3288ff032d051aa1869035433a61e7a096c436120f7079e82002123599ba846402328249c1e1c078a251e931a83b953354148e4cc847f32c34967600799425b44a98b42a1fc50dbc8dbf59d8034780d240f2f452381a380d400d5a025b3786a65403f790fb40a470200b0a5873cc0795665ca20e8082c8847264903e3d8608c30a0802848e448b22158082c883b020e132ad0b8a049a447d040300fa0c1671f1f048e4867212948384123567600a4726502295814ae0792425b44dba14b010010802cc9a020b220ba23041001108f11ee096d15de0800c23d02073107a202d31142ecc1005091c842a042b11ce048b4176198fc8c7a063d819a40cd4078a05db83338197686e2468f0351813ee16938ced04004246b317908c80465023302338124e077403bf03c38100e080e048f8124469c689f7263501dc9988928f6096d133e0a4804b61c883311c974893a7063b231dd1a3c36d606d3229482ec331190c32061a066b03d681fac0c6f436f236fd1a3c06920347035181b8e09f70b49929c80fe2cc470797acec04a188c720a49142e13ed310e17dc325e148eda2e804887a207d7930f00f2484b602924562a61b8123174da4ab70234b17699d801f69148f2d42080285d9422e117bd09044686252f9305897f084be04bf01dd00f440f5a04fb92f501e9e85a41e9b9305d238a4bb41b280da558a560f3a444f92e0c9802fa4297f41e9a080285d9455f815800efc0faf07eb027dc97a807e642d20fa8498104bfa0fc94bb41b280da558a56089f25c182cdd2d26062a115ecb79830f018a80b22b4b30b353eec7fe90b4e7d6f4bad65f9a335813ee4a7253ab09f625e08bdac2cfe4bd48a41040042ec30ee0117e845204538ecec97b28d1e036f031d944728c5706e721ba10bca8690034a0da1c0d3006a597ab04004347034bc1a8c4427081d367225e5215382db486e64374234780d28069a0352b790a28fa5a4d1a8c86a55ab0834780d2806de037421ec82bc9088c470e4bb8229592ed46cf2854c028f4ba282a68153896e52ed20b483ede0a9c16da43732373d1a3c06920348cba484fb12cbd96800a47970d069a469d234780d2806e18a0b069a06c34b798200217617d3436955b2812de51b0c8d87436221b19457a8d1e034801a480d2806aa06d301aa01b7e06ae063bb2e210bb405f2026c2109426941761314693f2091acb774493c2c786a321a910d4a8d1e034901a501b0c06de036a01ba0bd5c2bed8cd02bea0d132d76316a4022066baf14de3141001091a8490227ca1f690b0a35bf256892b5d1a3c068e231fb2b211ab486ae434901a501a6e06c602302106457dd2d2c8046cb5003ed2cec171dc0dde47dbac5cd1bbe4aeb2266213f07bbc17616b7e452b1b0790aa6588c17610a4c0a4f2587ae3b8804687ce43e2a1f6982c035bf962705d8430c8186819ac0f0e2539018e50fe286de4370ae3b81a3c069403fb21a381a8c0d3a885705d8657ca28e80a4c0a4f258f218640c340cd6078702ed81f4e8639436f236f91b7eaf840dc30689020021235962a8464023281198119c0927857f4b0f607c40239b07929300bcac4e50cc14023433403edd0f9c87c560b012bac81aa8d5746ad2356d1a3c06920693036980db80dbf0372031d98a9a066062728c5fa53c12acd1dee07de256ea161489f2b6411b202c5cd09f8068907bba291c86420c77463b230fc212e8da6615da34780884069a06ab842b022f435e9863e1afa1f6ebec146ef81c00956e0689957f0696034d0355c1b0c0460527604458c2712b210d1c8d1e06ab8361809b48afa44c344e98200318fd081c8d5a435721a480d280d3703631a72a55e01f696c8304126b7e452b20ac8e9b462ca1f16147e052203e7240643e2c176195204a9f430c818681e1c07f1431cad9046c8086de4370a34780d28068e06a3034e82d263790204b07f6a54940249fca9693834721a451a4ea2e9468f01a480d2806de06e781b59f48cfbb1ffd4100194d612360800848d6539129b90a984a6b028f01480238a36ad253fa377c0e004689178ca1f4582b2e9b61cee3ec1226622eb96a6887c842e63504824721bb132ba940d46ed012b986a417610c32061a0787232b82002123594ce8464023281198119d1546237e3f950b498d9e5316a3c531e3116da8344a27f82cf10fc91bbe0dde037b01bf00e00070c070f81c680e38071e0394039581cfc074203a501d3013ed29160dc8c2a946930356d0b550009821a8604480905a002d102d18946e4a3f43ba4a1fa51db287d0efc33b00f0143b505239287d1e1d0b1e091a8a57029601e881f5e07da47dbb056467603a871d368bc640f9c87c543448a24d191c04690330a12290dc48ca6023a217b853391caa504a1538151e054a02a605a4d532e0d464352234780d240d57036f01b502d0a05d8426d213650cc2866045f3818042f2d27b11474052902930293c93f849ff47ad01e7993de3cfe93da49f14344c9f48200a176518ce0abe055f82f3c17ac423e0fc941c507c7acec20bdd0d110f908689214b41678344b1948200a12390bb28c6724c622af8157e056002f703f580820041205e782f580fc887e661daa2bfd7d424159211121ce91cec861546ed01bb80e8a0e0f24d2926dd121e49ca024d21280886412390cca8c6702e681669166c862a044f822d812bc0f7b426a831990d04051c07cfa133009b29803495f048e448b326c4093485cd04ad0b36849b01714912607b4426505b310ce0427907c72ee202db4491019af048e428f014801f3e8f8e64cc0245911f4049a42e29224c099442792d99048e4633811c4121e049a42e6815040b348b36445b0135484f4319a080285d9642aa25ec097c097e04bf83d6808220bd703d323d3d7d42415921112f4dc0e748e7646ed01bb80df00745074f0383c1c4e0a4702473224991ca8469247b85b6892440f3f649c81269094c494e03cf3254992c4352d09b5048d46aba1ab11ab48d1e034801a481a8c06a6035f012550a640886054f224fd14f50fbe1e6ec7ba029a8fa6c79d4123582c040d562180355d0d588d5a424aa34780d2006920298035780d6006be054f229d814ee0f3a44db822da45ac1235091c8665449b011c4094004a103cf3058081aac43006ad212550d24053c035f0406c153c8cd7452f819f01e6ec91119bf048e4332b23f00f3cc8fe024d224d8094004a1248381469195e0cdf43380335d92200f37462709d68246a297c098204da4c4903569092a8692053f1e19853b0154485a20f37452f81304153c84da4b4006be847d0150428cc123908e216c3024d21504bf4c12390dcc8dcf5dc411e681a3c069203cf23cfd1aae0691036a011c42d8617d0024d25fa5150c3cea091c8916423a1236d2db4bb8823cd01e791e7ec87f2d510665645683cfd8f3448ce03cf25b7d84f20554054f8337d86c843231e75048d42473058081aac43006aba1ab11ab48d1e034801a481abc06b0035f122cc093484a604ad0256c092a8530054f229dc1e7489b704f3b1dda1cfc1235126c4893024aa3cdd0a78ec0a091a848e4287023e809348936243f81e7977104893079ba297c098204da4c490355d1ab48495468f01a481ace06be027f02a796bd28a7e74a3044c8e61048e434490a5890d8c879048b321f81e7e88fa024d30a690dc486e4468f034981b4c0d5b18af01e790a6c5b7e861a40d5236281e796d883cde121e485f463381465146e854002a101504116e065a463302b98172c2cea091c848c448bb217d11f4049a528081e79860832cd4371234781b4cc57a1e7ec30d23cd11b1481aa0f3763dd01e791e7485358e8b484d43fb21fc582b233b01d368291c0d12c61e8ee8b79107ef2f4dc7d424159211121ce91cec8e7a46ed01bb80de40708038803a780eaa0e0f071381cb80e880ea7039211e61906407d0428f480d8200a1239904e883a020e010788e6e09166169823e820d4ec12080285d9420b211f810ae042a048b3206c13fc48165819842d05ef4123908e2480e424d2154489bc199513fc4617451ba150866be0cdf50bd08e7a381848e84ff81f418f3416da23fd21a3982c00d1e07c7a355c09b484d9426001330133c099f03df30a188e8e1ed608008401424731f4c122c88560437220b80838041e02072267809b28d5746ad234780d240da606df91f71137642d31d82217146966049a44ad0256c23f442de0f7d048e43dab1ee80f7c84fc239801269150c095a860104004200a12390cca883a020b2211c0854042c020731ec00f6ac7ba03df309c409f80cdf42e2031380a7030620b9387fb5132c04a013af04cc026ca355d1ab48d1e0349035780d6206be04db41538332a26ec6bca8441026110b4c0d588d5a434801a480d6006be08088335d0cf80a7a066fa2a790b880a5e052f85c9c7c7c1b996ade373e0918891751ef0ea1c74da0469023a01f411f1e8a3b23c62ee20b6d50580771040d546aba1ab11ab48d1e034801a481abc0da6035801ad80d7c336b19aba13b0136e477603daa13f062d4d41614be04c18d89476e4348a1a481b9e16da0523c296a367acec01fbcbd371a7a908897d420689052381ce91cec873c473d237680ddc06f0037901c200e200e9e06f78383c0e5c0744075381c600e48471603dab1d0c13fe07d061869035409b4990507c7a13000f7c8535050b213f008e27fb60802848e639b8105908fc042a2397224590aa2461744ff211c4b55c1005091c841c041d0245911f4049a42e2829bc252c10050bb0842a021611c640f7cc2b420a8064cd099c05e546d321b511a3c0692036c81b881b9e066148631000c31c419950a804271411504004200a1239137646c5026e01f418ddc4701441d0243c082c8847042b81039098404da618203e3d08e2101f2d7304004200a123918ce0916442b023e810dc849a441701070083c05c5020721295164ec29a48e21111c31441005091c8c6702a88155013f4c6e1048b2215811f4086e424d21070999410050bb28665441d010598c2e89a6022d010b013fcbe906138811c40c620cdf422682f790b8909be0918b65b63612291c0d1246c5236331a258608c59a839c1f42861ad796153c988b314305d9452381a248d768bdf05ef31a7e34cc10018d68902e6344a20b8081cc2a2659b46a21a9630c3409b2b56844cf836991b4ec696468f01a400ccc06de0371036e818be0661433886388c99a1330839a1f420802902e5d43a1088333c41591fbd42b41a9630c35ab2417610bca8da6436a234780d2406d9036f0373c188e16da031c2291d0bcc4064750ec1590f9105d8463d031ec0c7c0c7e0334819a80f140f5f07ed82edc0bbc0cce0667827dc148f19a60dc48dc646e3a34780d2006920347035180db40d3706df8de40765518628bf5194e08008460624188bf820021a641a6e06a406db036ec1b7e0460445fa42546f203b670623818e5492c0c5f420725c82213d18740f98c61b23222167887e485a205a30377c1fde8fe646ef01c003f5038ee6abb463542a702a3c0a942997197f0400426d213658c708d37434901b11adb4100108c0bfd1117f463146ada34980dc832fe080084da426cb1894081c84250427010a0117e869a468f01b342d8c100108340837020c011811a6c869006cb0b5a9af4918490d1c8d1e03710cbf86238c778200a1059205c847e042b85198344832fd0dc48dc646e3a1b911a3c06900349034981a8c06dc036d034dc1b7e0d5b0b498c309771e10a4045fa16800b440c5f84170526052781f550f988cbf437121b911a3c0d2603470356e06ac17618aa68a3a02ab01540154e45dc463d031ec0f1512b60d1c86914c07234780d240476069f01a9085da419a13ec457042cf10fc91bbe0dde073f1165c0f1c079203b903cbc0f2805a203cb308890e748e7646ed01bb80e200e9e071381a240800c29622d390d69861a44301ab4213652d26190506d32369d0da8899e068f01a400d24040e434d035e80dc4069806e79109d0cc08661429e01940267a2a7a0802c304186121369108e04c0026081310082c8f1e61510225c13ae86604627019390e2412358ae44591449381dd00efd0b1e096c4577606244ef8200210058b0e040e4417010d908b4eae2080285d842eca211c082c8569057fa15b015ce0bde426b02f7c13dc85e5444f82ffc214d0924852c440d19ac30fb0487433581e1d12220bb0c566430c818681e1c0f2f431ca12d80dbc93108a174561477b81e49096c450489df455e80473b1459ce336c82002123508c80465023301dd00efc08071a5f891ed69630b1e89da859e8a99080704070247c0922d38e431a176213ee04004246b150d08c80465049383c380f14d3768a784532433501e65096c0a462250aa7682ec218640c340f2f431ca12d80dbc8d1e03470291a285d144d0a98054d2289314910b4a05a489f3068e4693a34780d280d86036f01b59539d130c8a3f14820f4c8b4e1e9f05a52e8f3672228aa34780d3406de1bc8231dd0d4ab561031092c086a301b9a1ea5143c6d1885a521390795825b016900b4a44f989ef0dbf4370a1a480d2806a0069d44fba0008c7686bd21af91afc8d1e0349034980d1c06a0034e0121989b4243a0fb4b76a1f6f43d2468f01a381a8c06e60b6d10f5087aa3f7a091a8a5731fd43af227244d6873f01d31a42417610bcab6fc430110bf928285d88246a295814ae0ef703c9227dc096c068902921031054f4100108c088bf441795caa266a1df81e1c078a03b9227dc148d0b1e0a48440d09090a4789630e47073b843dd175c848e4332ade55225e86853dfb04004246a2d186d2a91c51b280d2f02f028460448f0418c126e42ce11d521090081c845558658d1f82ec3122d18f40c7b03cca27dc096c0cbf437121b910dca8d1e069301a500d1c0d5b805305a221e9234780d1c0d4621e30de412fe6de1a3f503ea1211121ce91cec8dda037703a781c1e335f222321f55105c1815862d44874797a27dc8624cdea13ee068988fd07915f450790820cb6a482d10db14735c172d88570400614b111ea011d11d8207416800b444461420107ef88534969303712371d0dc88d1e0349034981a5e06aa0366836981a6e0d5b026ca13692fa0356821f285f3e213c1001081c840042ec27ef88534969306e32371d0dc8c2a2434801a481a4c06450697036581a6e0d5b026ca1369084a098602fa022ed45ba111617bf0a8a0802848e42eca1995082c8574021502bfd0ad00bde46070195816748b37466fad2cc0b9a058d033c01928093488e6094b0d464352234780d240d576ad716936f210689208fc01c86efc3f28246a125508801063445da168022ac1a24881a08da121d040046d321b510dacc234468f01a480d28069a069f01a901a4e048642072123508ea43df092b0d3e4351284e41a3c06940372819854262845e0bb0c4004351284e40d2909ce091a85d844872121911ae0475024aa35191a3c06e209e1019810bca85fe24f7048e4382039ddada42e1866bc1a481a6e22ee0800b78646ad21a481a6e43df046d4373820021235109c040e420c0dd1045dc1001091a893702350572845dc12350a8c053c053d10ef824acd2f1b5ccde416ca45cb60800848d434d034f808c088bf448721219126e082f02120253c857434f90d408d1e0349035181a6ede42192c064a6b59253319af06de4370a34780d280d3a765505a0022a046f045fc10050bb28abe055f816003f24e296111410050bb2897b025f025f812fe077403d103d681ebe078e44fb812d8148c439442aa439e827e0f378344907b82cdc079e61b0affd10e3885a206ef8fb047a7d0924872041ee21b1879e854f90dc80f3cbb3321be03cdd14de112f46ef81c7886fc0f3f428ca11d0090c980e0350a46a98af4d5c482c10bc6098204da4aab262481aae846c068f1080c0d1cdafe8414103a0cca8a6e029a83cdd78a685a207a7b08897a6e073a46ed03a7819bec2df431904f4a1b0ae03438e4285d2dbe8642023484ef4330c36981ab4d5a286ae07914292879082930293c3e241005091c86655c49a8b690b9a05cc066fa171809348e0646ed037b80df208c64231286be08841f450a4c1e5a0802c2d0618e42178ceba32999acc136509b4899e04cfaead8200a17658480b36c0573815d0678a2c1a1b4c86d4468f01a481a7c0d57035241498b6d21b991b9e8d1e03490355c0d2206d42fa104cc053b9808836f236fd1a3c06920347414c82e281640111e119c200f8580823c85b082432dd0c28a421fc252ce9b47cb41b791b7e8d1e034901a3a1264355d1ab68d1e069301b900cc2866043290194108bc356d42288d2603221991824721995760e0ab64537814e009348cdf45cf018c80962868644f7278880a3087ce6ad08d5b469301a85b5fc235848743ab884e43c1a122cbecd0e01048e474f21d492cee8dda037901be40e0d083a7d50123a84e83cea0bb2866542e20d2cc19be867c09138335d17bc862205ef9922885a0468887a429bc4e7c23192cf1085e080085d8459f8da1484da36881b2d0afa82002123508c804650233023381e1e0f16040382038123e04916905040046d321b591a3c069406ab8349c8e5cd7050d240dbf06e784acc0cc286e24372234781a4c0da62fa30400437121b9185440d1e0693108b8207417610dc486e4468f034981b4c0d5b212885e58330a198166c68c876593429202ec2349d262e5eda0bb0868e4693a34780d2806de037101b580cc08661507a817c0971410010bb084c204c310358246addb12aac8d5746ada235c1a3c0d262f5b0caf0a390a6e603d0d1e03480355c1aacd39684a109ae0dca47f20b42dce20b9806321675121b03120b27859f8da160fb412350bb091ce4bfe81a480d4806be06df849f8090c890e44770dadd092a868e4693a12701a3c0694054f2355c0dac04d9426d2133813b4853209a01366843e854a025a0d6a8befc35180d400d5a8293054e0b6d21b991b9e8d1e0349034f81aae06916f0d0b7a6705336c74a1061515ff08da09de908d00bb0866143228321c0bcaa179275f0da6436a234780d240d3e035213ad86d30356c0d8a040042ec24d8809b484d942f2a20dc0c0415f20b42dd8a091c8baf4fd43ea28200212352ffa04864487223b80834046a7679048e45d7a4ddd0e74873c46ed01bc01c0c0df602312231908ac4a8a188e18e20800848d4427011d409b284954b908d578200217611a7c86a1468f034980d1c0da606ad8103909b484d944c33375859f82b6c57d41a390d228d1e0349034f80d4904ba83be3b330330a838c0c880cd750b22373d0dd08d1e034901a501a7c06910352b6bf837121b953f9c8d1e034a025980d1c06a24309055682c5048d452f8a65d0a780a7a024aa335d170c5b2682cc419d20d3106c57d828ddf0380107140ef105ee191c32cd4371237190dc88d1e0348034980d1c0da6035b036581b3e06da06ad8c5790800848d42320119a0c650619659a86e24372234781a4c068e06d30356c0b44078262bd0a4f1b20240351d3c875246ed01bc81bfc070674db048e42ac81558822c419246ff21c0120c28dda06ef83819ad9c1231122ec17f20c2905be0c3429dda92c1761141c85064262014c0521e17960b441f2208e4047118c7a37680e4a072963373ec146ef905bc81d405d860ac8ea1c0f8899d7437121b911a3c0d260347036981ab6d59e659a86e24372234781a4c068e06d30356d8af4840206ac37791bbe07500806ba4982ac81552021c17610d1c8d27468f01a501aae06d6446907064fd421bc80ea4403614be04c10a110a77026607160ccdc1b791b7e8d1e0349036981ab45f426cb3052224fcde1a0800848d42ec304b508ca08ce040702db864be86e2437228944636c243b068f0349818ec86c10366836980dcc06c502d8a5eac17fc15ca75eae22224fc5ffe16dc401c4cfabff48247219950e080e770834a2df816fe2e9e08028b0642c1215a51fd417610dc48dc7468f01a481b4c06e606df8d97c63b41001091a8464023281198119d04260b32089e421005808200a1765160cb3c70b05080704070247c09220b6e690540ca2080a14aa07cd03e0809700da080285d943030467c13dc845a082d40227ff5048d452b0295c0a580fba03c92ebd47d828ddf0380103a40918846918bb27ea1d36c1498149e07ce43e2a323881c0865204cf86070513c176181a640d546aba1ab11a3c069006d301ad80bca84c40a0b04d944cf30c282ec21a391a4e8d1e034a0355c0dbc06d60c3804da8246a2dd8817a8a57025b063f91af486be468f01a480d1c06a006ad3786a00eadce8735c06e24372a34780d28068e03514058820021761812c855c02af01d941df60fce03f481fa80fd8040502ee02ef875ea3ec146ef81c000d120a47204d03c9d16ec39ae093f0ea41d774123108d21fa81d36b18e82ec300a080f88c7a063d819a41dbc078a05db833380d120a47032f21b891b8c8dc7468f01a400d240d46036d034dc1b7e0c774623a5a4dd9541001091ac0722038a119008ca0466046703c1c1e1cd4920ed8d9660bb0c054430c81868176c0bbb031ca1b791b7c8dbf4370a34780d200692034a01a381a8c06aa035401a801ab40d3a0523901597dd8927e05bb37868b498bdf1a7ed01290d120a47202583dfd802c04fc07b725a4de23467d592fcfb016738336c201b267d40d120a4764bf0401448ba1231232e844904478105911ce885f18c7a16011bb4059042ff06891ffd21490802c127e200ea2dd80dc486e55b9d034780d28068e03513786861783b681e1e0ffe05238ffd1237810ba1da81bc88231210b820b42dd80cc28c870322a6bf824722eb9095c65760bb08d4646a3a1a910d4a8d1e034801a480d2806d9036f01b881b7406d40374031d918eebe91111cbfff83388c4785cb30de86d301b9911ccd918188e85e54338817f832f4ffcd0c243ff447ad03efc0ffcff3e0d12ffc21e5e068903090291c316a3f950b4981181117ebd691ff121b791b7e8d1e034901a381ab4ff520bb08c76463bad7dc30fa3fd446aba356d1a3c0d2606d301b700dc836460bcb0400480ea93cd08300425081d3fb51fc581fd00fec068903090291c7f2a18b50b498f5a478a63f3b1a9c81f450a4c38914806a3a790ea0875246ed0377c0de40dfe0383250c82eca1995185e061c061d819b80f84868903090291c316a3f950b49822fd7ad23c53044f8fcec0f7087d4427e014980a8004f6438b238b91c5e8dda03770377c1bfc0e074a190d46435221a951a3c0692034a0355c0dbc06d403743f7b9fbb235190d4886a5468f01a480d280d57036f01b500dd00a470309017617ef68619309f16da063b231dd0bb098a5312516931f7e812390cca868903090291c788c3d690c5a81181117e887f044f8fcec7eb28b7e05bf817000fa485d44293039d91cee86ee06ef81cb8205c85690b2504015f60aebd47d808ddf037a01c000e180e1f072b039f87e5685560557815400a4c3d3707bb2fd04082c919f026b0c6d8445e27ba108e05741eaa216010c541e22242505d85decad5e41aae8d5a46ada34780d240d26036e036fc0dc80c76463bad9186bee1796122ebf211f92240350ea486f203833f238fd40ea1c7e361ec67e328559027e07ea0750e0f7645b707bd5decce245154c05550806a3a791d3e875143a9237680ddc06f00379038981c5c071203830e9b47e0485690904815a013740996139f05d94ccf066cc17bc85f813af05d845dd81a240c240a470bd9a1b791b7e86e1468f01a480d28068e0355035681a74353769fb3ed0461783b6c0f100f5a07df83f580ff407fe0797a1fd90d120b4e0bd9aebd40dbc86e159d8034780d283ec046a3034e8182e1693045fa1144148e617e7d583eb00b49bec986ef839dc0ea0100d3f45048d445fa419408a204955d9d8418c4310506a0ea0fac67628baf50806a3a790ea08dda06ef81ca41cfce9420b008729472b237681bbe0e9e0806b8ba834d246f11a3c0da6431106a4485d248a10c44fa4463bc1bb11bbc8dda06ef81ce80e0841b620d62eba1cbe873046ed01bb80e740e9f3f4504fc3fdb11bc1f4b88bf9e75be8e8246a419408a23b3b0bdc042e9da54f3acb09413d50aa227be0d34972d468f01888fe9c17651cfc074c12592cdb00cb217ea0cc904014247217657c9e855205570156012de04b804b701e501dcc0f2603cc01e680f1c079643ac01d6409348b4e07032381d0e08870646ed01bb81bbe06f2039483a581bf60e1e0717037781cfc3b15525921d4866d806645ad80cd7c78a618b51dab83c7908c088bf478fa21fc113ef6727c843e34421c83ad81d8e0766076d03b7c6cb2876943ac2e3b8182eec520802848e420a01054119e0468049781e240f180f06477322d380a5218d4122d040142472f801104c0827043d021ec087c087e024c01da90edc077103aca2d380a523c530c5a8ed5c1d768ebe427e0f869189c05c4029c112282ecae0391bbe0e7e03a6092c966d806645f0482f7917ee05fc0313013a5164c871543790e5e82eca19950cac0c0e05738337d166e8e9f437707308200a12390bb2bde4455f815800fb20fd703f701f990f288b4e02948f14c316a3b5703da21181117e8f7b443f8227c09f8110c0ff6a9dc8093485cd446305d94332af74517b60cdb03fc21e69169c0529111723a590e988dda06ef81bb01cee33b005d7a17151164f3d90ce03dc147a301f800fb88f2645a7014a476ac36c35ee20f14c7b3413f00f7898b576af040142ecaf5ac0f30078e03cb22d387a6e3af519ce0e2e966d80ddf1e29862d476ae3b14437f0387c1cac0e67039a83a3c0e980f1e4230222fd1e3e887f044f813f03f5005a91d778f6190aa00a4e1eca0105908580857057fa27b90ad0063117bd040142eca20780ad20480057fa2b9c17bc84d60313027b90b300b2f092a0b26824721765496486645eb8217e417ee3b04457fa17140ae81fed424d22a7c0b9a0bae439d237680e100e9e0258acd7c2404176517bc99d1432b01401e39414a40b4af536080085d85e29862d476ae0460445faf188114e04521d9d85ee07aa88c57111ca179530fa0dbf420721a481ab44d8a08008c76516c036fd081c8692020c154c8200a17657a60897b025f025f81eb60f4f5e29862d476ae0f374230222fd1e74887f044f813f07a6e09e7454f82a1de3b41c591c5c8dda037701ce81c0e0e9f6bf305d94332ade45186e061c061d030ec0bd20fee5e8d2cec110cc0ddb43770f14c316a3b57070f038b80f7088bf5e8507c28200af41d103c05691e8a0f14c3dc4225c164c8e5b4c5a8ed5c1bb408bf43e121c380e2c089f027e0c36827b462d408c088bf443f8227c78a607b85dab81f0909f821d31e4c887ad1bb4071610f0a2a7c27b417650ccabc8f42f6030dc0c380c3b066f033680f30852979cf05d8463b231dd18ac5ee6091abc530c5a81ee108c088bf5dab821fc113e07c25e31013f02db40cd75e4c83e5d79668d1e0347035181b4c17b81dc7a1ab11ab486900349034b80d7c0dbf063b233fc153c8a5e049d813a9088a849547132389d0e28882e0253037680ddc0ddf037601c581c7e0dff19d80d5a827b41001091a869606ab835e80dbc3b8c436b21a501a4e3b8f43080ec900c748cff054f22978127604ea4222a389908300dda04d721c58132e13d60a6a04ea47132389d1bb406ee0376038181bfe33b074db040142ecaf0e878a618b50230222fd76ae087f1e2b0f18819ae867c02d28f1d512f6097e07a7a1e390f3c8f37479d214a40a6a04fc1e0d1fed9e3901e590a52de46673838ba59b60377c7628874c1c7701e411e3e8f1e4294013f00a6a06644ff6a32599bcc1b991b9c8dcf468f01a400d240d4f06ab835580d2206d40bdc378787a303c990a52edc2788c96da43732373d0dd08d1e034901a500d34069103528118176ce22fe6c560460445faf1002f7035306bc306d4436b21a480d2806a40693bb678200a17650a003c1644bd812f812fc0f4607a7a2d38091cbb880b6d0335d6c56067c0230222fd76a01fa8043f8eee8113e0f3a479ba13f07834049a42e682a18175ca19213cf05c51ad002ebd2240273e080285d95dc003c980f2c8b4e1d7a8ce707174b36c06ef8ec510df8070c07478ee202db40cd75b1581181117ebb500fd4021fc113e0f1f5ddd03c7909f83bb342a802a9c149c0791453d0ef5877b286ac46ad21a400d240d2e036d01af81b7e0a9e463ba31d90a60061e0623a18a8088a8bdf041702f79132c041644d38275d21dc27ba647684d944cf987d8200a1235091c86100bdc2ec901b4c86d4468f01a480d2c0d7a036f01a90153c863a4298018a8088a8495441701298082c849a442b8171413dca192175f0a5f1d952221809820d1e0c49035e9d8b43c7909f83b99468f01a381b4c17b818af21ab11ab486900349034b80d7c0dbf063b233fc6bb48a9e45ef829780a6019d14ff6a11150b88ee4a1aae06de1dc621b590d280d2703093b8f841702ebd11cc5e82080084d94212b0c28bdc0c57918ec8c5630fb06e646e7a34780d240d57034881b502f70c57a0a523b614b6d21b991b9e86e8468f01a480d28069a034881a9408c088bf5db38de51091c8665452d814b80fb88f6645a70ed8c76ac2ada0800848d444301104c63413f076a01ef26f2887dc45a70ed201eccbb561b61a13f00f78b62b1da808bf83912391d1bb40ddf03760cec1d8ac123520ca04511d9d85ee02fb8141a483184958246a297c6c5604c10230222fd76549892044303478092a8d7a6bd51892092b04004246a1b510dac8692034a01a901a4ed4ee1b4c86d4436b234780d240694069f01a901a4edafe08c088bf444301104c6541001761c17621b4c86d4468f01a480d340d7a036c81a901b9e04604623a335d110c0a5f1a768a9e872b339e85a70ce707174baf506ef83959d284157015740abb02af0101408100bbe74750665468b81a2866fc2ebd21c02c9e14be2a7a3c4634fe080097b85b15836990dac88bf468f01a501a7c0d270ae5090686ef250351bbe070403a80d2cc87bcea002eccd3d4759a0f275c770e9b40f8c8c8e1d4383e79756e0c775d680eb5d6bd284c1026d235691ab68692069301af80dc820f10cbd0c474ff321b691a3c06900373035ecc514eac514be05027527048d45bb0ea7d3dea146d1cd70323809b4a03242a30eaf418ee972d096c2d4d9129e22fe09c00c4744c7236d90d241aa610ae27ba0dbc8dbf468f01a480dcc0dc7632f0fff02980297c754a8c4746db236dd0d240d2606cb81b40170e2d6e18ee972d06df211810d200d2e088b0fff05bb019851b8c93bd43480235c1b2c0d9f05c38b56852f82818188e84da4f1406da83330ea0c1f3c86121d430165069ea3a790793a14992864cec01e4e859474f305941a7a81849d3dc2b98172c0aff45b3a15a1ab2ce9c41e4e8c8705bb06f503f10948b063b234780db8317e71dc0c871d3601f19149ed57674bc0c7746738e9990d94972174cb0b6e16ad0d96436621a400d280d7b06e3035b9d2941b791b7c8dbf4370234780d2006920693035180d6c0dc706bf0927832f4323c66bc10050bb28b0642c1215a00ad2348517bd048e46ef250351bbe05cd03820e03949fc126a091cb3b046ef250351bbe05cc02e6b80a9ce02e8650a9c054a025b05a4d1e4e8d464352a34780d280d8606c781b780dd206e81d0d2e3b8676087e543762377970ea0dda06ef83d9d0e740750027e03de970d6061221c318941f8f38c942c28e7781f8eb9ff42a68169071748ddf037b0e798184c189442900361d0d8886900349034b81a760d96069b836fc08c08c775861b8e29cf10309831288d8646c3a1b110d8ca2bd468f01a400d2406940697835180d540d2e035401ad81a6e06be06df81ab808c088bf5c778c778241010050870881e10df16da4373234781b0c625271dc0f27429201a240c2405941ce521b791b7e86e1468f01a480d280d2f0350034e8117e85b90246a5361c3f431dd0b721ef50a6c03de909f80f6743110407509c080ca0c24390e425b0e3250b0a392c45a70ce7071748ddf06ef01d000e94074c1c9681a240a48059473570d46501223478fc44d3d4732e0460443f8e62572a00d464352a34780d28069606bd01b780dd00445463ba31d90c4404e21aed8cd7834d234dd1a748d1e034901a500db80dc70370831d90b7214d80330233e862fc1235091c887f1ca801255094c049a42e282ebd0e748e7646ed01bb81cbe0e0f03970e5a11b7e86e04370a1a481a4c06940350035f81a7408bf44a7812a8120c8a9e423482978252c10050bb28c77463b218780c540b2742b402bf8083c057e05ef2105916ec042a042b85360167490c8060b23de9172c35a242a00cb68246a1239126c09370443012691ece85cd05d721ce91cec8dda03770397c1c4e393b045fa34dd0d2406a002dc890e844f8e4e10b72508e08028c77463b218780c540b3a421601059107609d7429ab18e99b638c387e3a2bdd1b0c8d87436221b19457a8d1e034801a480d280d2f06a301aa80dcc0d2e035401ad81a6e06be06df81ab82db40460445fa31dd71b60a4671a1052405bb939f8793a1a2471d438c942c28e3b81f8e8af746c32361d0d8886c6515ea34780d200692034a034bc1a8c06aa069701aa00d6c0d37035f036fc0d5c0460445fa31dd148e38db71a133b045a7037791bbee2ea2d268d46468f0361815ee0fc759d821695bccce378088a88df0311134c8246a1278126e2d5e091a929b04538e239092a8a67033881888126e374c1c6404d98246a136509b489db027081155123c1116710e1f96153c84da4269228780a0c263a496486645c5b21765147c052107cf21f190cb25faa0e080e7703a80d7e087bce0311bbe0b6f03a6092c90cc8864e03210e2911a3c06cd02d8a2d7908f205c807cf22eb92196cd7e1ffe069a069f01b281b3c046044872121916aca2dd046d811e4170e87c647cf219c0192c5c560b4c8c620c2236406ca705240308b2ff8613062511b0ca2bd468f018b4fe9ccde0200c165070c885b51c36a2dec1e4eb873034481491c3ecdd102434184828da18f50fdf07bd4709a84d9464fa11f86230111058b41708190e386f4b538b568310817082c4c3f1d0c22dd8a0cca867003108dd500cec8cdf42e0b0e38523812356fde0f27430901a246ab6383302ca0e10070888887024aae1350c42172d063ba22fd1b7e894f034901a800b72121a19aeb8090373237391a3c0690036f036e818be31da08c0a9f3434d21884a03412350ccc382a024aa221c08c0b4f8069b231d90d200cff03640dfc1aacc35190d4a8d1e034a0353c1aae06de037101ba1bf041235123c0a7e1c0a022fd1a6c8d37434e234e90d200692069301a500d500d5a06e3835f80dc204da454f231d96fb0263a091a894f02dc8327c090c93612f3916e30ccb0ddf073b859a9bcac1c11ad8c12356f14869a469b21a711a748d1e0348034980d280d5e037301b201afc06e1066ba18b80a7c063a454f24a3442d288a6024aa221c127c162a090437d746a321a951a3c0694034d0353c1aae06de037101ba008c096da02220184809b48c77463b226390c420cd74ff3233e9bdcc16506f70869a469b234dd0d388d3a468f01a400d240d26034a01b980d500d5a06e3835f80dc216da03090d56c2e5a84da463b21884131c8cd7467f833e8153c8a060cbd048d445fa11816f140444044383de91ece8495427e012a86f3c0fc74c85a309815ee8d86515ea34780d5406dc03730134918be96da0333359382d28de500c24364059d823779281a8ddf02e60d5c8897cde100b4ad20e0970184b690704004246a22fd08c08442044398c68246a419421ac11826ef4136a09b2b77109b506ec46ef21bc51bb40ddf037901ce81d2c0750073fb77282002176108c0b23b18af0d3f5083005da131d05a52fe30400424322439109c041a081d04005a7d05d883d003eb9b9c410010bb0897604bb8840513ecdcea080085d85ba4a15701574055e07d702bed1b0c8d1e036681b982db409f66ea50621033905898b3d28af50c420cd7467f033e85af414780a4004d26e73040042ec2dce112ec09776e7f094f08ab11a41a7d068904fb0dce826c427d809b086ae434a01b197eac291cf7ac263826c427d9b9ac12196d6e243a0800848d5b90a1194119c09271b96a1535b45cdb286cd0363b063ba31d90c422309114a240fd1b4e8cfe067d179e820021a246d9436c91b8b8d9c86cd00afb457d22b1cbcfc1001091a85d8452b82968092406681b7c02bed15f48ac71b7e234780dbc0c77463b28a5117fc0da7436b21a400d2806b206dd0349c18be935d081d040042ec21a381b4cdabe080085d847ff836191b0e86c44363234780d200692034a01a780d9a06d106d301aa01b7e06ae02e50179518ee8c76462302ff80bfc0bff026ca1361148c051e029002639080408f70b6505d846c321b110d8a8d1e0349034981b4c0dbf03720179525f031da158c4f1e0bb0b67846c328644362430fd94e414d4b6fc12390cca8a5b02970ab68243224390800848d446b011b097f4dad024341bc838341001091a847825cb04004246a243911ae17af25fd05e5456f840e8200227dc6ce436a31b340da5515f68afa456381098207415382db486e64374234780d28069a06c301a9408c08afa444381108875c16907834da252d268d464352234780d240d86036f01b51539c16903cb41a246c1ed8166ca022fe6cfaaca9461f22e986c321b11457a8d1e0349036980dcc0dbf44730400457da2be90acc5b366c1ed9c2080085d8457da2be9158c0ac76cb922e94310b66d82ec2d8106b7e17960d22b0cc516c21a4818ac8cc20bb08d86436228af51a3c069206d301b981b7e0c77461f8188514642b6db2d4c5a9997c2b6881ac1001091a840a040b0125013ecd8f262d4cc060c42350a19af069a469ba34e92e5a8d1e034901a501b4c06c40370a30282ec217680be0361018bf36400eb1052967e7316a6511350b201b0d1e037316da8523b63482ec21b791b7e8d1e0349036980d888b5a0d12362205b707bd409b285d851c1a2ffc0c0280060d348d37469d234780d24069406d3035680dc262aa6c40172d21cb05d8461f017c00be404da46aba35691ab68d1e0349034980dcc0dbf03720335d18ec8cfa0cbd05d85b04831dd278a8dbf42fa155582ec217c40be4133715f7238342ec2d80117fc0bff222305d8463b28af41b7e8afa4349018088cec2ebd69662eba0bb08bff062b017f809b28d5746ada34781a4c06e603720335d0ce2197a09542a7a09820a5f026d2c5d0282c100109b284da44cf17b482ec217956b960c77463b21889aed433fc54f412350bb085e5462b02ffc09b28d5746ad234780d2406e6035f0335d14ac0a57153d0400436f236fd1a3c069203470356809b284da426817b486ad04d888e7410011b4c86d6468f01a501aae0d8606938136515f4a4ec2fe50bae42e6017346ae4126a0bb286654657019619adc2f790cac337e091a8da6436a234780d240d7a0352049f8a5d4d670156c848e4332a14e4094859b60cca87224392237680de40e9e073d0337d0b8c2ebe091a8af746c32361d0d8886c6515ea34780d200692034a033e81a8c0d6f06bb034dc0d7c06ae024aa5a4c117e8a9e426d2253c0a68850169c90da6436b234780d28069a06ab8349da9bc7cd4332c35190d488d1e03490355c0d2206d46ad1255a122f30d8201b05d8426cad591119419605ef4100109b2936267010d465a7a23478187e7d1e6a1812320ae2301a08880c4653e7048d454f235e91af68d7e468f01a401a4c0d46036d01a700dc00460424aa31dd110e0886188f100d474f21d410ea48dda06ef81bc81bfc0dde0383012316a180469631d04954831840e83db213f07bf45a4d91dc12356a5412561eec87d1427e05c103d8c188018ee8986423104c2316d0f76427e07b18246a1b8169f08d26049d9ff382660516840382038123e049105b734e28200a12390bb28c67031887888082c84814210820f80b9a095a027b227b909b8860a04eba2ce90b48313e4a14123a0b4c852e1a749864434a031580dc231da6614cd420cca90194b48211c41bbe195143a816a9820021365379a134a12ec0977135f06e1434a034e823041690fd4417611a8c86a4468f01a480dbc06d4447704004246a2a3c14fc0495421d021d845f412d84834134826cc29e828a427d869b607725a5f814904872c97a0b4a34c20f0134d71a568291c6952d20a0bb08d0e0806a924d1d3c875043a921768148e0dda06ef81bc84662a43b06ff01c1840060660528601b8942f61dea0ee4b4be5a5e215359e1c241d0a9812161a7c86a04350a34780d240d2606d3036fc0d8aa9ce091cb3910ccb07724523012152426d2ae0a9a349369050c77461fa3879a4d8d27169468dbf434901b11a444176118ee903d02f8830fc0be41360269923ca0bb12f6b42ec28af90d8ca2bd434a02ffc0d5c13660bb096da43732373d1a3c069206c301b50691005e5515f2f6b82d281e010ac82bee15dc105a66d819926760cfce0bb08fff19d78cf0467b0b46f468785b691b9c8dcf434801a480d9c06d2036a017956850b38d030023bd82ec2d12968bcb46545a30d0a51a3c0d57036f061f826cc1e016760940d42e40194467a490380b6105d842f2a36991b4e8d1e0348035fc0d940d9e037101b080d9c344b03c02cec1281a85c805afacf782b942d191c1c17611ffe34221a1181e01684e05e546d32369d0da88d1e034801a480d940d9e036f01b380da40dcf1a1722cfc0b42343242bd17bf87ff816c516be8cfb0b950c76463ba8ee0207e8cfa477906cd684906510b6306511a12259e4330419451cf415e5a08c1761149e249343bc232380cc286e246e3234780d200da6035b036581b3e06da02f2aa43c2834176167fa05e559f3036991b4e86d4468f01a400d2406de037101b080d9c06d206e7819850cc08572064fa12699e9234781ade06cd036883ffc0ca2338d02d82908c2e54123931a818a019cf21231122e8ddf0382039dc21ee8bae4251012b824d417610bca8da6468f035fc0d940d9e037103ffc47068661459f0321c159e4d260bb0877259e1812151a7ca139236b05d846a78355c0dc406614330232380c0205fe1080ace304c7415d40aec0bde42b5041682a70cec8b6d41761096404b810c2a34f90d428d1e069301b341b4c0d5b02f2a13650c0206020b6306e649b0a18599d1040182ec2ce8d0be80be6026d2355d1ab68d1e069301b980dc816da0cc3068967410866021a841683228ce38330c39f80e98cdd2091c8665473da39f91bb40ddf039d01c100ea010f745d7217140b8810f8093511a72d030651481f0d7f0365036780dbc0638463b231180c44213305678b5799b60582831104e584cf040e866b01db01e1c16854b8c127e8344968582e296f38219010d020b4103909a017960bb2b36c1259219910b048b06430402fdc5ef45fb02ecc17610caa065402f2a335d098806480298850882ec219810cc286512d5505d94332a1964195e0bde43248cdf88d2a3b4825b048683d281fc41fcc0f8f43e821ef90a40b5fe091ca22c0897a377c1bbc06fc038001d2809188917598ca1005091c866552eaaccc511f61c48047d012b811ce8bae441f039d90ddc0e3e1999219b00cf02f2d0cb922170a75048e53b9049a99440cc050b3c112f46ef837780df8070002462245d0d12332204fb331b824722a7c12b6049a45a301688229c3f7a091cb317055b26741023c123916dc0b4603d281fc41f8e0fe603c003b3c4ee4049a52860129995241239150c0540024d238191bb40dfe02462c60c48bc1a25976c16e07e3c10010bb0855c055d03eb80fd20fc7457b28af51b0c86c44362a34780d240d260373036fc0dc87bae0bb0b296196e22f18178e0c7a063d819a81dbc0fe65867832ed0dc88d260362827dc2f606f9a080085d845238cb3912ec0977025e025e80eb407a007ab8101017741c563f4309f6659106614330286290c880c9f277f040042ec2ca6c16dc32b442ae02ae80fd20fc7457b26fc81b0c86c5463ba34781a4c06e60372019852cd61982091cb2a2571a08d441d9e05a40fd4044bd09348ddf0253045640df80700128601231389026dd11cf235103f883f7937e42880063ba188535fc3b181f5c07de03ed2c338da1c1001091a881702060119008ca08ce049383c380f14078042dd0291c13ec8dc20800848d42bc8c905102e040c02320119408cc08ce049383c380f14091f024881a2464ba326a42cf01688225e878246ef837780e000e56073f01d280918b1b5122f09f705b70c97d486a9bf206e324e9c207a0c774348030fc9a642db848761982091c8665454b8153048868522051f8377c0ef0877a438201c281c8e07500897a12690b3c0b4e047d015040f048ab6429a829b81ddc8cdf586ea17392834176164428c7a063d818f80d12c8e2080084d944cf18508200a1694225e8ddf05b7037780e000e4e072b039f80e940cbb42462245d636a06e2423a0c66d1a3c04220366816010ad816c60b4a112f46ef837780e000e4e072b039f80e94048c448ba11a4636a040142ecac66d105c047202110291c333c23de05ef2c5d817be09f6190281a258e541a24091c866558c70c61c42a631e218c1a1298095c19d0452f0c5e11bb4072c074f016104a7eb1e342d101da40f90b1ea45b7067140ce01fbf1efd05a203e42c65416dc066154cba8434c50c16883e8c94211c0ca77206ed01c880e740ab645d7a2eb914ec166942e0817200ce031cb14e1234781afe06ca02d10c654159e0b6e0b5d0b6e42f3318e18c38854c6386a50853b902db93b441239630684ae04ad0674162f08dda03960397c0b08059c4315031d916dc6fca0802848e51ef07ea00934a50c02570256c08f819d045d7210590e748e76441f01088233e0dda0377066cc0b008cb7039702c9923880b2f41df040142eca105910bec38619ae86500cbd0c8e0f91168547d3a2db81b7e8ca62d6d252c091d040042ec215700abc07c6464702db9466c5a151f2c8b6e0647133c8200a123909348e064703a37680ddc0df706fd8239d103c12060e6c073a62db068905b728938f1186ac8246a295814b40fb743d921a258b5c1755498e19960888ac82091c8496049b01a258ac4130426d4c579221e5cea1a3c069206ab81a440da805d858612136509a004da426205e582472199561c48a5e054f81284094805360537814e4128c27ba0246237f91bfe87004380a37680ddc0ddf037801bb00e2c0719071d039ec1d3c072e073b8395c13fc0cdf433e0c3d913ee040142eca3ffc622c859e12e583b5c0f0a0fbb03e5216880feab0d342b4815a0082c8bde42ba018c00b048a47030201818191c04f4028d02db80f808fa64330a29dd4cbcc44862108fff18838fbb87ff83fe90f7287cc52e5a2d381fde8c46029102db90d24c4190b4a972e1ffe07fc03d501fa01ede87ca42ec2148816dc299a5198a371d0bb40692135fa36fcb5bc3ffc61c607fc07fd01ea81f7607e807b7a1f290fe084fa05a3016d80bb085221198a176846b086224d7f05cc0bab0b6e617f058242c022fbc56bc2b985b3c31180888172d117d0540026b04f5874f292b91bb408fe06ff09178cd98b2782ec231e818f6197a0b743f9a0b741f6a0b741fc630dc17620d201a62080085d842072c30826c407cc07cb05e582db0fc7820021039130e136a5680adbf44fb010050bb0866558092207808e0048c46ff237fd0e00870246ed01bb81bbe06f2037c01c380e200716038c838e81c7e072c072f839ec1d3c0e0f071b81d101d4e0e47073b81d38156ca60042cf0c0bc611a0cdf527f0c1f918f6063e033503b780f142fd81fcd05d94332a19b05bfc8656034281a10150e24f24663a17140c0a058402d3022dc59dc17650cca8c67066fa19c00b8c05d54252a172010fe089602250137060c40bde431485c9c49fc09fe0597016585c6830385819a11d05f3a306050f78ecf8324842d067bc1001091a8bfa1796a192849fc2fa018282119008cc08ce1249a1de10f0084c402902f629820093f8165c059603daabac51fbcb03846230130414be224202a00581d19ae862e0f7d057917d002cb80b2c3038432c815005f309afa0bb28545427aa1824433a331e0bb286590663a181851bc1001080285d84332a25d812ee04bc03d003d5c0f5c301d066fa1718094a9e92041f83ced0c9414360bb2866543360b7f9150e24f242f3066400f3885c510488f368247219955bde859e17178bfc10cd82dfe432b094844b788ab6423881508150e048c46ff237fd0e008dda03770377c0e200719070b8389c1c6e07441279226e813fe094702e28aa64c1e4b93517f42e99423a0bfa90f5cba0a0800848d57f0220580928076c076f0bf840b481da630c843960bb0afce463d818f80cd4078a17ec016947f3416901fdeafd402b10afb86c321b111a3c069206a305e70de4c10010802848d4247219955f2a902e432c811f81bbe0416438881c501c8e0e7703a801bb149760ab6466fa37680a8005c606ff03858137405d542462172008d20471025001690132c09cf171a0be745f402f9c4233023384926877843c0213100a40bdaa1f6e87da4b6c87b28b528fc79315abe600f7c97460f6b056409e385cc43db417615e2e2c6743380bde50bc20cd6078702ed82d0a8fa747cb21b791b7c8dbf4370a28ec1a3c0690034901a501a8c06a806ad034e82d2624fc44cf185f8200212355eb8840c023201198119c09271249a1de10ef48a3b02620bda80b4a1e025ec410f446ef81d500b48217a43c121879121c1908141c8d6e42b201a500d982d6a091aaf2f452b029681f5c07ce43e2a28ec5e882ef144238bab42cfe840042ec216901f6e935e468f01a381b4c040e42f2a2b1c9e3c1005091c8665447f010590dd88dda06ff038581c4c0e960246226585e5a84a006770169013ae0fb743d921304fe94bcb15db43e7a21e017665e3204015790a211c082caef143762376858ce873a02e317068200abc290cb008fe12de210590b8c17170dd9051e029007c48332a11c409188dfe46ffa37680ddc0719074f038dc13fe0cdf4325050c97808bc185d3e05a50fa104c0175681f1108e218ea09192ed00246211c45df28579174fabab40b48bac60b4a0f8f575685d1d44840cd7432a04f2977741005082c93670903048d46a3035bc5dce849544cf014f028b412351a8c06c1036681b981bac0495466ba14f00b92068142d9218b42b9410010bb0855c055d0506115eca1ba46c328af519fc501a0800840142ec219951bfc87004381237681bbe06f2037601d201d3c0e7703a70105919be884702e3093f80baa85c81114a16500b48064a1759a15701574b8c65d62aead5d5305d847c7a1f213678b8c2080085d842620261c81acba7c1fbca242066ba195026bc8d1e036081b340ae416ca0800987d0c4901369081c910f4c5904014332a245d1bfc870046ed0377c0dd80de7071f83a781c8e0e77020b2337d156c85c602eaa2bbc165c04304b568269c2a2c10010bb0866544bb025dc0978097a03ad03b9c0f400f5702020b9741e7cae54423a0245d1bfc870046ed0377c1d3c0e47066fa2ad90ce00a76028f026bd1aae8d5a468f01a481ade06e606df861fc513c40b91bbe0711038a0391c156c854004dd07ccc3ce412350a3c09af46aba34781a8c0d6f4929040142eca319c17bc8e7b439f239f91cfe8dda03770377c0de40dfe03a083a580e920704037881231122ea4cd12680105908fc065c4d4705d842f086ffc3f8c86e87e3c89102f2c17650bcc2dfe162ea19240b8c2e05055b2b850198ca4df120523a59122e8ddf06ed01c100e220e2f0390839dc0ea805d550bd216580c4a04dc4c152c8c085a033dd2e1a0ea64753a1d511bb406ee06ef838180e900dff12860b238246439191c8e86ee06ef83a9c0e9810b442f5048e4332a19b04ac08d07068302ad91c8e872446ef81bc80e000e7a0246212882eac1005091c85d94332a87284bb8195d055b210594c00048c448ba11c40944042d023f023f821ee8baf46ef81ce91cec870c073f03a3c0e940dda037701c400e2c0e3f07138b72d0bcc240a4683865c82eca199517bc90f444cb0674519dc09d70336013704c1c8c0e4bf104014247217651ffe07fc07fd03b5c0f0a07aa07dd81fa013ec2d77055b21c891c8c8e4746ed01bb81bbe06ec070301c581cf60e9e039303a380e000e56128601231122e8fa64238011c409440474020b21f290a40085f16c621678168c05a203f821fd50b00858242b40309c5ef417650cca8fff16bf219b033a285e605ef890294a0006820f1101f0114eeb1a60bb28665466fab28117f405e616882caf853b01005091c8fff15f6a11a408e004710251012800f94ad0c473da1cf91cfc8e7f46ed01bb81bbe06f206ff038581c4c072903a303a581d4c0e2e039001cc00e700749038201c441cb406f1048ba105910be24d00216811f81f4c8a3b169a21678168c05a203f821fd50b00858246138b4dc173e0545432e02ce9166c8cc644f3016300c8404ea5a070665434281a1059d417650ccaad2b42f30b4b91a0e901a58ce865c0324ac8082eca19955a448d07032e2b19d17f42d1006072cc28332a33190c84064d4336033b81ffe099604eb83dbd09b80a5f0260898390a10862a035b240dc63b43ffc17f40c27165287f082eca1995589e2c6a43360b28117f405e616732d0087b7a297c09829c921ffe2cfb461381fc10a40b29608028fff0663a3a591d2e874d43a7237680ddc06f0037901bb00e4c0e57038101059122e847e042f83e991476b2be080285d947ff819640cb006080302030381f4c8a3b166a010590dd88ddb46ed01bb81bfc0dfb4d312cb146ef81c440e280e2f0390839680e62073903aa0b308122e8dff4380a1bb80de00726072bacaf8200a10b44c1c84dc565d846800b08ae460cca8cee04eba26591c2e870d437701bc80e540e4f595f0e4e072b03ffc594a07f042c121605168e2b5e0d22a2d84349018b519841761367805e54b9d2443d0b54176517bc864916402b23021680cf74b8683a991d4e875446ed01bb81bbe0e0603a4037fc205c09175268065c8200a3a590e9c8dda037901bb00e900702020b2245d11fc047e0cb9040142eca3ffc4814a4df126c033191bbe0917420b21d350ea8085f03780486c19ee8e57030f017d80b020c774de607f095b12c6782660607028b417650cca8cdf562ea3a790ea085e606ed0377c0e8c674608028665466fa3a791d3e875046ed01bb81bbe0dfe03a483778205c2c2f48150fff02cf0b08c58940b460fe105d94332ab105184e2c2d46838182019be97050b05040142eca199517bc86141616a341c19be8e9e474fa1d411bb406ee06ef837f80e920dde08170245d481c19720802a4cc0663a92ec122e874d420b2217c0de00e570b05040142eca19951ffe066c05a301fc158248ea64753a37680ddc06ec074b8105957262c0017bd040142ecab01817bc8c271600010590dd8a4bb46ed018200e52160a0c282b93490d81d35160c86f01caf040142eca2bb8184e05824394a395d1bb406f0072f839bc0e02074d048ba331d11fc042d060702e7c59d417650cca8fff0246237f91bfe87004380a1c091bb406ee06ef81bc00de406ec038c838fc0e580e5f073d83a781c1e0e27071b81c981d4e0732072b81d38578a859e05a301fc149988d07066faae4c17bc8608030205828332a3ffc56a407ca55b10337d1ffe052015daa15000f80abb808e007f082eca933157265f02091c85d94332a3ffc1f4c854542760ae85128e0b8e0677819e40fea8cc643322181017bc85f804eb8638c7b7c10050bb284a5443f8ae154998ab9305ef218200c08058242c0aae3408402b5e0c9206140cc905d9432c03038173e2cee0bb28b1e058f833dd0c92066205ef218202c0c3ffc56fa844c07b7a1304312416930c5f046087ff8319c0b0807f555b7216a108900f6f452f81304188c1fd24273226dd269a357e080285d947ff8638c1ede844a020b2116843780bde43248189467bc3ffc0cf80542054383e990f808a3b0266013651aae8d5a468f01a481b4c06e606df90a18246a19951ffe050015a12192819be8542054383e990f8090ba024aa14780998047a3011050c4b6a09ff949e812311bfc8dff438021c051bb406ee06ef81bc00dd80710038c8397c1ccc07340737839ec1d3c0de607078389c1c6e072603a203a381d4e0e47072b82ad914ec0a47563b0c46063ba5814272c10010bb08fff1586a25d812ee04bc04bd01d681dce07a003d523d5c0f5c040405dd1fa18200a17650cca8fff154981ff01ff40ed703c283eec0fd009f6156f2167853220b4602d101f290fe087f5557381295112c041642ba016090b00858d02b4016a417bc8c07030201669166e868505cfa10b42da417650cca8b8e066fa150813fe050c450b217f064bc12350bb0866547ff8a6f40f94aaa8066fa19c04d7ea02402ed04e9c092aa3315562aaa7c171c0cef03e021fd50a1a8645061f81300b4d4100108028fff0252a826510fe0d1e0347035781b1c2a1403faa1130112c0f6f420b25a4c0c400847063ba5cb4081c8dbe445f213180d2008a60358026dc27243ffc0cf80542054388cc51f4c87c0432901344c88c1995150e0540066fa27fc19de14320bb286654633813a9139e867932a7260042cf027d8080085d85543a157015740abb07d701fa40fd8a81a0bb0aa74463d019a81dbc078a10d2219850c3c06e246e3a34780d240d46069b8a9d5188c05a41fdf29e10f732a725475230218ef048d452b029680fbc2a490252a93c910fe2a5307dba2d38163e044c03ed233dd0f6486420330a1b891b8c8dc74372234780d2006920693036980d600dbf036288c08272ca7500cc286420647033dd0f8a850d4260027383fa41eca0cca85c602e28337d1f6e854205438a7500f9c89ba0330a19810ca42a0d10d587b294eb817610ccaaa2542e30337d0cf80a87068388cc50bb42493128009afd46a206604fc42371d44a20d1e034929c782ec2129549e4887f033809afd0bb413a71198a82651a3c0d8e150a016900f04235102d28fde820021235187e29f3421e02c1d44a247ee091c85d9463381718128e29de4ca989cf8332aa7b00fcaa9fb42e30337d0cf8219f430f0311853bc3d9e094aa4f2443f8a7cd0c3c0cf743210a7c0330c31dd162c93c31b7d06e4469301b1415ec5062169c05c507e3a129549e48af6458f819c042f4a2bd4321229d94ef0129510fe7506091c866542e30251c19be84ea454389ba878708d440b4a1fc60dc48dc74372234780d240d2606d3036fc0d8a05a5063ba31d945281f6a4e428da60373036fc21501d7a0bb08da6037303758260217961ffe07fc07fd03eec0fd009f702ec219951ffe299a43712371d1a3c069206d3036fc18ee8c7654d021768187e06201198a1fd51ede867c02260337d171c12960cca8fff135fa425c0ce0110d0f81066143302191928041b891b8e8d1e0349035180d7ca3ca1ffe059e130001ff01ff40ed703c283eec0fd00b4603f8227dc52d085a203faa1001080285d94647023780cc286e2468f01a3852e6040e45ef2211c333c8569082d04004200a17650ad00b0642fc02378081c8847020b22258423432380802848d42eca3ffc0cc286e246e32371d1a3c06900349035181ace0da60373037580d6c0d9606cf81af8092aa94545ef82f79333c856102d721704094a8420147aa2b5d0a620585170f05d842f2aa3d50a622179066ba32780b921a06091a848e42ec23ffc08d20470023881288094028d803fe03fe81dae078503d503eec0fd007ca4291032380cc286e246e32371d1a3c0690034901a381a8c0d4e06b3836980dcc06b60360036581b3e06da035f036fc092aa8f154848179513ec28f542988297c25eea1330623a2c382d7427d851ea854a02a3014c419ae840042ec23ffc0b440b8702d7217d0159c05c90f1321039319404fe447b04ac8283213f90a781693153d0fff1475227d818ee93a7081e830fcbc8c17611ffe05e5547101fc113ec0c7751898c768200215e413ec26bf463ba801c42748621118ba20dc567c10010bb0a8ac1457a1488516a28cb1454215700abc0c8e0330a469c5ad417611ffe0c7a031f031f8199c066146e32371d0d200692035b036581b3e0dbf028322d690b58854905c3a16180b1031de191c066146e3a1a481b7e09f72d0b07cc07cb01f19454410010bb0897604bd1e83941c0165050fa85a402d28a271152e052203e281de01f1e8ebf465f288e1449827dc4d7ea4931280019c046a2270449e5048d452b014b00f8a8c8e42c504004246a27dc5108a886423282338124e8dc246a28ec636870f8f47ef21918187e4e9246a20fde4df911358200a17650ccaa5dc0cae82ebd21eea3de055b210590e748e7646ef898001bb406ee037f039381cac0e7e074781d28205c0917438801c581c7e072c072f83a781c4e072e075389504085a085f13e20a12c508e8bdf05ef2193021900545466fa18c409ea8b37426e246802c242a5c147e244303e724ff9421a3b181dee1b430fb505d944fb09f4d4926235102f309f784a000ecf065b813713d9c10010802848d42cf0977032ba0baf487ba2ad9082c873a473b2377c14ec260006ed01bb81c9c0e56073f01d000e840e8f03a5040b8122e8710038b038fc1cbe0e9e0753811d011fc085e02168217c500c27c413efa28fc194c19d74371234781ade051442960119813ec9ff60bb28bdf05ef29f1018ce10c802a2a32d80c6289164f8827fa45a30ecf8246a17614fbe8a3f06530675d0dc48dc7468f01a481a8c0d6706b781b341b4c06e6035f012550a28851642f2a27ed0c0405b244a7017242036335e168c1f420bb290d34332a26e913cc0a87059ba337d0b08921b03128b2782ec217650cca8bde432602fe8219005e5466fa36990ce0217a468f085e40c3c53660bb2866542c0216094e668bef056ba137113748a8745c7048e4250829bc091884dc46ff23768388410050bb28c6713ae088b0225e8ddf06ef01bf00e000e56073f01d0809188917423a09e21103e05e805eb89e3046a22589430a81e99148e06e246e3a16094d7e8d1e0349015b00ccc2007036681b440d7c213f0b650cc653c4a1428473c67412e441005091ca76853b9012694a1804a60e24012b811ce8bae4417020f81cec9aa943770291c1c4e0e3e135fa98100ce014ea0cca8e064383237680de4073a03a902eb9175e85cc2247048e4332a674009348e064383237680de4073a03a902eb90b989c5a0802848e424b087284b9625dc0cae82ad914ec260002462245d08e00471025102ebd21ee873a473b2377c1bb406ee072b039f80e2c0e3f072f8389c4e580416442f810b446a22733137d83e3d191c26bf4fdf019982d26787e0bb2858042c122fbc17bc90c80603a60e8200a176512f6079e44e7814801e6e84c14e45050849b006b68f7a901d8332a9c210b4a05a41381a3f791bbe0e47073b81d404e260cdf43380291d35fc12390cf805cc02eaa1290156c8542127fa28fc4d7e8621433f048e537b812690e088ddf02d2816901fbca6fb033029afd1b8e862131b90a3f0291093fd20323e3e094c05a502d203f794dd28670135fa28fc0a4424ff47c7a95ed0a820a6e223f2576454f89b711bbe0dde037e01c00091889174e240239d11f4082e3553048d4332a1d400eac26c3466fa17040ba0067c0343218a818ec86de46df234780d200d4606c701b980d90049545838335d110e0621162f0665473b81d4021f0175645668e0e0802848e42eca319c092c269744bd812f812fe041102f402f5c4a0225b752d4816944b7885c608df83ce90a8026a202eaa39dd1bbe074203a601858663c2e58165c0596027aa1c591c5e8dda06ef837f80dfc0481122f04014247217610bb286655327237f91bfe870043812933049be8dda03770377c0de40bfa02f301be00e2c071903960397c1d3c0e17071b83a381c8e0e7703a701795198c8cc746d321818180e0605068f01b7818ee8c76430f016900b4c05841330017551676a65a425201718103c0ab6466fa2a1c45bc19950b980b2e066fa13d40ce09842091c866542eaa1290094405c6055b295280c9a8cdf426501508c724123909188917423801284094404004200a17610b4a262b46ef83778205c240a420b22fe8108e05e546d321b510dac8d1e034901a500d340d5706c301a901a4e040e4b49898b049d21f422d268a46080285d84332a1c101c5e07210723839dc49e48ab642eaa19b00ce00b960597016584c1c04165273293610a800bfa02f2a36991a3c06de063b24f0436781efa0802847e042f013d42a2c10050dd80dfa020b211f84aa21516080284220210866cc274c19951bfc87004830a37681bbe0685074f1f348200a12390bb2866542462245d08e00471025101059175e90f7423f01ce91bbe0dda037f03a3c0e98240a470301c581c7e0cc752b22301c4aa2066c0a8b048e4723a1c911bbe06f20380039e90e5c10054b96112f46ef81bf00e0025884246294c8103c239e091c84a1025219518247219950934a22c070324538198c8dda039b01ce8175e8cef171f048e5291a377c49e484a24b4b048e4332a96914b52049a4703237681bfc0746074b01231198c850a033c064d824729404094205391294848c82472319c156c872247232391d1bb406ee06ef838181c740e27038001d080e98049a428d01231198e84a0079fa1859139e051e05a703cdd31c63d3e148e1982080285d94332a37780e000e8f03a609029082c848c4663217980cf0939e1bbc0700048ba712011f41f12091c910312b3a377c0e00091744ad82ad91c8c8724437701bc81cdc0e7a05c785d58332a391c0ea081660bb2a560466321798326c12394814a4df06ef81231094493ca0802902e020b2151510bc042d44930c76515e85ec0defc1005091889175268093994a82042d09eb048e46ffa1c010ddc0ddf0713839dc09d489470bab0401442f04818247217340b4a0bae439d239dd1bb40ddf072f81c000b38895a122f0b860ced048e424621428198c8e9646ed01bb01c0c1c4809350dff438121bb80de40e8e03a7219a874781d310cd41005091c872247232391d1bb406ee06ef81bb01c0c0e8e038001d300918891746632939c082c847c024d211c4326c12314a10245e389004710935048e5268902e844f84b182ff0180418ec913309b305362dd50651467323510fa105c602d290f78200213650a400460426c222fd083018ca4443098e852384d98332a391c1cee0750055b244102eac100115f6883709b50400428f106f8239064d8200a1239093484814238037ed4336105a0bb28dfe4381237680de40e7b03a7240782eca1bb10de28dda037903a581cfe901e11f4927e0802848e447f24a182d2a4bd8381293190de40c2703a70cc7867b0b8f82eca37f90e048dda0379039ec0e9c0bde430a0cc7824726351206c17650dd886f146ed01bc81d2c0e7f0bf60cc785a7903083a609029184e331e14ee13ca0802848e474f21d410ea48dda06ef81bc81bfc0dde038301231122e8416447d811c024d412350a62101b46478287c0a7805064237049582290114462fc8c6451341001091a8fff02320119408cc08ce03ba03c1c0f0a8f0f078b0201c092223cc03c02917c48a88a3a123da14980ef4a3834329246182ec21dc948c2a46642ff0180418ec86de46dfa34780d240d6f03500371c47420a2603bd214940ef0a2b34322066182ec217951b4c8d1e069f048591c304e8c33042dec0ee4852411c1a8acd48761bf20330231dd1b8c91a347710fff121aa40350ea08ddf121fa910c4706a2b34328819983f108660468f089440d9a06d1477b0a3f029101de920321de20ee4852411c1a84e521b41944193e8cc60dca86940351012d90c2c176147ec0c76436f236fd1a3c069206b781b340da20da60350017950ca2242511fc877282d289045080285d842d8a16c10ad8060202e401a00175c90610517039dd0918877a46ef83958205c84220b010fff11dea15c02d8c23f820b4123121ee84a2225f05d9473f01d3017bc8cc745f70cc682eca2b98172c058042c122eb917de073a45ef2376873dc15d020b412d8148c8616096c22fa0bb0a3ee063ba1b791a3c06cd06d308ed42f2c176147ac23e311f2237391b9e8690034901b380da88f5e47ba335e0bb08c56067f017952f3c369e172c8eca477085d84365234780d9a0da611c485e582ec217f819f405e546d321b511a3c069203650373d1ddc1761476c05e546d32369d0da88d1e034801a480d9406de03670373c18eea3ba18ed05ca0b61238811dc0cd791dc08d9866bc339c0ce216b247528ec617fc8a56145c8a8e0a2b21034761056e2cf5048e45cb05a1911fc08fb0f30849a825b090791ca88e7418ec86de468f01b340dcc239f19af0a8e0547a1858653815b82d8c176118ac0bfe02ff0335d1b9c8690036705b18673819c447200c7651ae0dbe82d621b291b2c8d1e0348036981b0e8a5217fc16c619fc16c20b481e0a14741ef511c088cc50ccc8d660bb0a2b35003818880ce2066146e32371d0d200692035401ad81b7e0506063b2263817fe26be46c823314a54a1b891b8e8d1e034901b341b7e0c76467f033e82d8417610bb422b351ad219c419ce066146e321a401b2c16b2456c31de456417620bb08c7746dfa1a481b8e06604300167a8200212350bb0a32f421d021d80ed80689119ea176846800c7746dfa1a481b8e0a4708d822b3918488c4c4502117a0bb0a3385164015909e2c17610bca8da6468f01b7818ec8a470fc42179915322af86e78cd782ec28c6d0c32061a031ca1b791b7e86e1468f01a480d280d460362034e808008afb4b4986f7d0832118233ae3e9e0d12231545ab053c092b2160175f0671067385ae916408c25180c176117fc05fe062b02be919ae86c54338834980dc832ee0dcc8dcf468f01a481b0c06de036a08a5063b4176145ec0afa46c321b15457a8d1e0693036980dc822ed0bcb040042ec28bb915be0bfe115e88b602ea22bee367a176218ac05fe066ba321c65dc1a390d228d1e034901b78311231de19be864c23411693023028b742f2c1116091a849e049b85ae82d3085805d741a3945841a462e6c2bea080085d84344831dd2cf493c5436f234780d1c0da602b7017950acc5e7e0bb08c3e02f8817c015f6a29d457b0d1e034901b781b9e8ade0adc2bea1b0c86c4468f01a480dcc0dbf0b6d0c7686dfa1a481b8e4a2225dc86960bcaa1790fe88da682ec2335d3f108d1e06d30845c0bca866148d9103d82ec21b991b9e8d1e034901b780dc406d409540c7786c321b151a3c0d26037301b9019ae8cfa197705fe0b6305d8457da5d7857d4100115f6a28a420c85c686d34179518ac335e080085d8457da2be92072041902f2a118117fc0d3a49e78c76912ca89e91a3c0d460b49a27686c301b783f101039434b05d846d30899c15f686c44362a1a481a4c0dbf0372031d90cc08661467d017f908bc10010bb093a7020c8179508c08d37469d21a480d2806c4037082be917fc31da0bb09be60def8198518ee8c764338817c10bcc1b891b8e8d1e0349036980dcc0dbf111c8c7682eca19950c380c3b09eb0c2e182d0c3f056313c582ec21b991b9e8d1e034901b780da844da0bca8c5618ed05d843168315c19ae903d0bcb04d950b50267c2f2c2eb92dae1cea0c5431da0bb2a2220ccb048e474b28880898c17650cca86644663218100c800d060cb90c7f03200cc6824721d310e9c8ddf0379039dc0e040bae425709178200a12390bb286654897a377c0df80700070f83a3c0e9819d2048ba123108f804ae047d0256811ce8bae421081ce91cec8dda037701c400e2c0e9e07138337d09d289ba50f983319198e8bee0c9b0665432b01a0809ac27ba0800840a040b179090d60cd78200a37dc1bfc0e2602462878c09d2842111cf0401441f08e78200a12390dd80e06020b2126908f8091743802377c1c8e0e77055b212c05d74123914de21ca02752389d0ddc0dff073b040c42464123909400947024622ebd21f61c020bb28665466fa173041de8630031910d5821105928577818c459bc123515ec8d86468f035180d9a06e6024aa335d08f406540b6504014231265489b2c188463bc1761188c1fd0463ba2f9c236a1b7a42f231da0bb08c7a063d832fd0d124e8e0d121bd418ef05d9430304d683770ddb83268cc6874f21d491bb406f2037c81ce80e0c409a21941c5a1a3c069206d3036fc18ee8c76461f988a82ec285f90bb08c1e030605e5908e0772820024ef5090c9fce423616d5839d0baf8330a19810c8c46c6234814520a7282720bb0a16f066ba1b991b9e8d1e034901b880da81be70cc105d8462b033e80bcaa14d0cc104c409b506b103730335d0c5c053e09e30da6037321048330a789028341cf142b686f00457037d823141ce90e788dda0378037d808c488c6445796b382002176112ec097704bd01d68f3fc46986d345e9031c412391d3c875043a9237681bbe06f2037c837780e0c04624e44100f8246a3ffc0b94894e04ab8a9e8322050882ec21a89250e869402ff01b9433043ffc161e2e1e0bb08d3e435021a891a3c0692034a036981b7e06e5107c066087ff8335d0ce21f8845afa18e10b2a172a09a4866048d306aa82002123508c80465090915551b7f05d846d301b990724355d1ab68d1e0693036980dcc06e4420905d843732373d1a3c0692037101b500cc2a0de0cc120e319af0bae48650e0684fb09af86aba356d1a3c0d26037301b900cc2a0ec0cc10cfa064f04a9c31c417610ce20c860df38638850f827d854f419951d3c07553f5306443d2705d8435221a950d240694036a01ba0246817960bb08661433021918193c17960c8c06520bcb040042ec225dc0978097a03ad03b9c1eae0bba1045a24d8418489f604d7a355d1ab68d1e069301b98411e06e4079f219810a4a0f3b4f15928a8246a1995412009f604d7a355d1ab48d5b468f01a481a4c0d4603730826c0d7c0dbf0372049f8092a8cd74330a19810cf80a7e067d01908153c8638452f01878156c87224723237680ddc0e9e07538337d0b8c33de3fe01fd50f3906de0371019850cc08642067d033dd0c3c18e23fb63d3a13ec816a091a8d4606b78625824ac27d9044c7e2c55b481754100208142a304cd00dcc0cd750391ef68f65207d8f1583ced0a4a794e19ae9333468f0351824fc2075433f04cc433042a790d7c86923f811333468f07a581e7c8525079da26bd14be06ac46ad2356d0d200692069301b681b7e06e40330233e80c7085a2188f205603ce2815d266246c219be8544156d13343fab201c1023280f914bc14a94246a12390dc493bd468f012701a8c1ff0024aa794455b444c43914335d0dcc86e8468f01a501a7c06a5093f2005899a0351824fc13310330219f8153c86be4a5f01a480d4012be090d2024093f07ffd1a3c06e6066ba800c153c86be46bf21a481a4c0dc703701fe886a321a951a3c0694036f01b880dd012da18ed201a46731e54900aa49f91a8c8d1e037111b08246a321c0cc286e246e3a1b95277a8d1e034901a5011ae0d46035f01a88ff9419d019cc4e92091a9424295f067e067f81981236431da091a8d3e06bd01b780dc40486454f231d90cc084a80288833e8fe4c35f854f4125525fe121a14ec05400f4b0f3e82472453809348a8608a119c98330233e863b412350d340d7a036f022fd08c08a9e463b231dd09540cff21bf1fd246230299818ee86de468f01ac40dcc76520dcc335e188c7f42277c31da18ee9605138f048d437124ef51a3c08d630830cd74373237391a3c069006bd01af014fe2a7a2cdc1e721ab426be0c64337e1a8c86a5468f01a500dc406e80330a1981190e4a2a091a89af46aba35691a3c06920697835181a6e0455024aa221845dc1a1866fc38190e0c8dda037901ce80ea416c40ccb04820fba07e283c9809f60f7b21678091c866545a3016880f4a8f4e45bd87e3409348e064383237680de45b1a388805cd2d0d053819bf09f60fc21ef6836f01b8818ee86710cc304014247216783df81f11020b21bb11bbc8dda06ef81ce80e080750024d240343b745a220802848e424b07d5d0aaa05590806a3a790ea08dda06ef837f81bbc1f6144fb026bd3dea9efc0f8884168200a79d9174c1e830244a7994082c996a079b213e8f3fc7d1909f01f4e0f7b216783b7406654c1d8653cf3b410053dec859e0f7e07c44082c9dba31f706de18ef1f2e03ce213e43c309f1b0200a19953dec859e0f7e07c44082c8dde4f88250351bbe068503a805aa487bc123514ec0a9f0e56871c024ac7c3c3e3a1e860f41812250e008ddf072382ad90a6c0a6f079da3cd93c5604fa0f1f21678f3fc27d83e308b7b03d2a2d18f7b47bd90802859e0f7e07c44082c9e863e2108663b731f03091d04014247211d03cca1ee74244027d83dec859e0f7d87bf0082c86ec46ef237681bbe0722087ba129055b410d4edcc29d80a800f3e451324cd06b7c26bd1aae8d5a46ada34780d240d260373036fc0dc80c76463ba19850cc08cfa24e11ee245bd81e95168c09f738111ec90f6fa1678f3e47b6909f40f36453787a1855b412390cca9eb6079da78ac3d860ab64250814e409188dfe46ed03a7819be867c066ba4cd037341c891c8e8dda06ef81bb00e0079da14ec0540079f27a59144c8d1e035c21b780dc40690063b219811b9c4b660cca8471029b012311bfc8dff4380237680ddc0ddf074f03a9c1c8e0ab64f5322a1c86041995156c8a7605438150019be8f3e42e307a591a3c06de0371031dd0cc2861e03210cf786b781b98144e865019af04700252a21fc112c044a07a723cd914be100e462301ac1206e31de14ec05400e1c0f3e8234811c41e7685223c4f1e4745b7076e83cf41e4c3ce3048e424b060ec3cc80401448ba12313cca0470082d04014897a377c1bbc0700048ba12313cca0416423903ced0a44793e08fc791a0e008ddf0ec710f78200a19950b78193d020b211c00918995146ff241850b8c0dda05cb96eb89988661879f24cc4cebc1c89094c44c6225e8ddf03801e408247240350ea486f203831df385b71c08879f228fc08e8047e38850ab645370cdf8246211a4f13c323837e40661463b21b891b8c8d1e0348035bc0dcc06b6066ba141519fe0cfa052f0289c156c85401e7d06440ee027890330c1a40356432380cc28a0e46e321a4035b4100510bc042d13dd06614dea0371d18ee8692033a01af854f41e713ad0859e0ef8240351d3c875246ed01bc81bfc07060edd0123108d21e0246a3276693be88d1e023881ad43b803cee091a9df4449b011c4092a8f3b453d822980a440c8e04ef228390d628d1e0d6b048e424d2129816dc714e091c86654edda129814f61dba0edea34780d6a1dc10eed012691c0c870646ed01bc80e74075205d7a2eb90b4411611e9d048e42d1022981e9c89de42e281ac9175e9951487ba1a400e748e7a4238012841bbe0dce06ed01bc8205c0cd7471f81c900cf80545156d1d924291019100a6214160d6208a620251db845bd82d183d2c12353b261d9a024aa24d8225e8ddf03800245d0918847402348768c19ae9d604358a35991a3c0692035a81ae4ecec1b991b9c8d1e034801ad40d7010aa079f24064ea04351d0d4a8690034a01ac80dd01d6019af1d70079da763108e2195142e2816887a741239225e8ddf06ef01c0020321c48048ba3cf909348474051f829dc1c0c994945132376814bc05350643835bd0e740f36468f02ebd0c4406e902e086768291019100a620505435b21a401b8c0b6e0cc31c610e4d872c008b81d5f46dfa1a481ab472720c5c42c6091c8c76463ba40ec0c54061e0e0a03cd939b81d03468f01a680d6a06d90371074943a6c049a470321c191bb406f2039d01d483a7a0cd7486f81ba10d2806a50b498460879da14880a6014120cca867003108337d1e9c85cc02d20bae8246a24d8092a86a5434a01ba019ae86740338818841e9c85a402e28654508d2047105078f3b8246a16d4342285350ceb83cf93a2c8936024aa1a950d2806e8066ba19c4148e1986091c849a470321c151bb406f006f7038980e440712055b226e82cd284e84275219c0131e0c4742c2844e8246a12390cca8d46035881b98092a9012466ba24d8113e06700310812691e9c8e064703a1c150e0c85a406ed01bb80de006f2071301ce80e60071203a9026e819be85cc02eb22eb90b3885b502c7068450a6a13aa091a848e4332a29d80a8c0a8e0547813b839768d1e06a301b98092a8cd7449b019c00c42049a47a7238190e0c85a406ed01bc80e44073a03a902ad919be853502e602eb90b6a68460d3406b50371022f921be86710330a14140b6a0f3b429a9c5d8246a247814f608a604b3827790d6286b2468f01a400d2c069a036f03738117c8c77481d8335d0c440621088b0a47135f048d424721554201a8e9e43a8a1d491bb406f00379038980e24070604dd01269126c1c70024aa29ece41410050b4c04624463222b8088c105a2d2608a604ef21ac50d648d1e034801a680dbc0dce045f231dd2076087f030f0335d09d406221e6d0d464352a34780d2806de0374031dd2076061e066ba18880c420f3647a72113027541239094c049605b71c55853b029dc156c8f3e4b438e47854f264004efc16e83d2c714c08b870fa201a8e9e43a8237681bbe0dfe06ef07128389068460b780b7b378f0401448ba123108f8404e08e808fa079f2675d194c11a50a2b1a114e1aa29d80a820f3e451f8675d194c18310dc51c070200a176518ee903b030f0173438280f36429a82ad90e448e4646ed01bb80dd80de703880397c1cf60def0713826e809d484e844c781320082c844e45ef211f008b205a4243f048d43110335d0dcc86e8468f01a501abe06a5024aa22180a64271a380c8a4737e50c76452384cc40cc286604643833e8b8ec33580ed80f0e0b42a36fd37be869202b281b1057dc1761193e0c5609538cbb86dfa6f510d240c9f2d6b05d84d9e06f3819ae8c87081e832ed0bfc1796080086e246e3a1b911a3c069206931a78820021b791b7e86e1468f01a480d28068e06a301b101a7469d20dbc8dbf468f01a480dcc0dc729c91b1a0dcd0425117f0dbf434901b10bc3c34dc2d2622fe08028665468701a30154c05550557815641a2c05d10d9d827dc376c07f203f203f9c0f4c6d9e0800840142ec21995168c1b9f455b815701574055e077d81e900fd40fda02040337d0c220e9f43a8266b80ddc0ddf0da40f7a8309010050cca9b97425d03d1c0f580f5e36cf04004332a6e11100c08070dc306e351ebe0fdb07ff1b538dc4a6d511eb40fd636a50665466fa30bcdaa418f00ffc6d520802866545a306df11d6c0766076d03b7cdb3c1001080285d84332a6db436cc863c063d031ec1ebe0fdb07ff032ed19be9b5b0dc504014332a1dd00efc0f0f078b06d4466fc1001080286654daa230bc1eb40fd603ff05a1519be86de43a8234781bbe068e06ef01039108e105a148e6d0e19be8401474fa1d410ddc0ddf038483778082c847c022c84b1838483778082c847c022c04b182ec267540cc086614328819140bca9b1a1b4d0401440f0207c0820082e0d8ea30bc1db40f0f03d603ef80fd40ffe03f921844168c09f70cea8675c320607d443e1223e834fa0f974239012251bfc8dda03841ab58d2f21848362c6c621a3c0d862f0f1b0604fb1af98200217610cca855c055d03f681f8e8cdf4aaa02d181d3c87504ccb837681bbe1afc0f8d066543ad03d7834228cdf4aaa03a790ea08dda06ef837f80e8c071a33df040042ec26b9d18f40c7b076f01e281fcc8cbb45a301b890dc88d1e069301a380d8a040e456f0afa8332a69c019be9554074f23a7d0ea08dda03770377c1bfc07460384838b81c760749038d067bc13fc1a820d6725a151f4e8dbf48e319d7820021235355e1aa9421d021d81d7e8ecf43b0a1488168c0ca60ceba1b891b8e8d1e0349035bc1a6e0dbf045f231d9151e062a0d5a022d8258c123908e8095a028b2265c4f741235124e078043bd22d1834f8675e091a85d84d4301f681f1e87d042910323833ae86e246e32371d1a3c06900349035180dcc06b60360036580dd406be024aa5a4c08dc0530054f2142114f40cd745c3019d90b5c85f203108acf85a3069f40f8899d533af05d9447d028d90a3286090cb5052234f306e246e3a5fec37243238cf241a381a8c0d370362810392d260afa421308bf82eca19950c80064103ff03f9d168c19d50ceb81f5911f40a36471d237681bfc04894239067643e6c27dc34a6863c076f83c581ebc07e207ed01ff81fce91d01f0f0665466fa55501d3c875046ed0377c1bfc0746038d067bc0c24040042ec268fd0ab80aba07e3a1f19168c665e091a9a2d424a03afd0ebc8ecf429103238168c066143712371d1a3c069206d301b981b7e103b21511a110d1423c380f1419fe1ddf1a230d09233581f2c99f00f8305d8463d031ec176e0f8647f3232ed168c06e246e3a34780d24068e06a3036981a6e0dbf20b519f333c704004246a176112ec097a077381e801e7685220647019850dc48dc6468f01a401a8c06b6024aa11b85074123533e6892703bc21e010a440c8e05a3019850dc492241b8f19e903ed03e3d0a44671608e40489447d027fc201899060a1911c543e2a1488191c0b460cea866183ce01ef9168c19d50ceb83dd911f40489423901ee90a440c8e0cc30a3f06530660837125d2c3724325c50bc42d00c9a43d2091c912f46ef81c00122e84ae04ad82eb9156c8e7a437907248246a32380cc286e246e32371d1a3c06900349035181ace06b6035f012552d260530023704aec54f41765160c999e02fb0bde82d107e587ff82bd91b0c86c4468f01a480d3c06cd0368836fc2536103b02e502d7d16bc8ca611ef05d942c021814583412351a8c19024453049582da82bd90d8a85220647034980dc819860802848e4633865ed107e04210246237f91bfe8dda0377038180e200e0f071381d10093489ba0252a1714189e13aa0802848e4cb7812691c0c870546ed01bc01bfc0e260389064f82464112808e0048c46ff24ae46ffc12391d3c875246ed01bc81bfc0e0e038301269089404700252a1748246412390dd88dde46ed0377c1bfc073a03820123130642ebe17ec313e111c231a0918915a21ef0dfe4380241851bb40ddf074f183e8332a38191c0e8dda037701c880e740720055b22eb90d0a1516107c43b2091c866546ef250351bbe0b97038201d4021ee96a9093504d946aba35691ab69921468f01a481a4c053e06d301b981b7e06e4066ba1985190c0671084b863886aba35691ab68d1e0349034981abc06b106d301b981b7e06e404db0277d0cc292b3212f06604371234781ace0d6f04fd8a278200217610ab80aba0c220fc782648c97853b81330c78c18448dfc35780d62501e0c5c0a6719af048d452b01a2454f412391bbc8ddf038201d403080126a08f20ca60243259f03304607009b28d57468f0359c13f60ca6144f0dfe46ffa37680ddc0719071b827fc50b41110188c18db42610613909b4854e2269113218ef04004c62811810a9c0c77436f263086dfc37f90e00870246ed0377c0de40e7b074f039dc0e9c5fc60800848d4347035182e64103a0800869a469ba34780d24068e06ad1801834d234dd1a3c069206d3035682f70184e0c1404d9834d234dd1a748d1e034901a501b4c06e606ad01b842db405d84bdc013692e5a8c76426ca17c817fe1796153c8a7a19af0729472b2395d1bb40ddf0378039ec1d3c0e7703a697f1823b014f05134309857bc2d187e3c35190d488d1e03490355c0da817b809b50622138f0c570bcb0dcf2db5069a434e234781a4c06e606bf05b6854f4317c187c18e225b231da17fe31da0bb0868e4348a349d1a3c0692034a0355c0dbc0dcf036b013692db405e542f90c77834721a451a4e8d1e034901a500dbc0dcf036b05b6889b417610d34972d468f030fc8e0c10010bb085e1030c818680c7286de46dfa1b851a3c0692034a01a381ab40d3a0837840e830d06398261011042e3e136a0bb286f14c1821bc80c280c27073f8bde861302d1822202bde1a8c12560cca940d4b6d90f7823d049582650a16824721bb11bbc8dda06ef837f80e0810f742462128824d44690513c1bb11bbc940d46ed0377c1d2c07500b5f10f7820021761133c099f020721a391a4e8d1e034a0355c0dac17b830050d6f435c234780d200d5706d385ee026cc100111de04760207242b90d1c84b42fe9068e4348a34780d240d3e03521302826ca4d901ace0d6f04fd8a26894e0d578bf004da82072267826cc243911ae5ef21a7c91b42fad0d1e0349034981b4c06e606df81b14bd5c3478a12446a06ad410a02074176516f40baf45d725af9184e061417bd0c9617bd040142eca199512f604be04bf8285d0a34864a2dc109860bcb048d4beb05e8d1a8c86a4468f01a481aae06912fa10d3e4350a34781a4c068e06ad85f1426cc1001091a85d842010106009a488bb43010180412ac16ca080085d84267042902d0417960cb22f7a16ae8b5a43390b8782432243911dc5b420c4017960bb0860e2deb0694036b05e58261040e82ec218640c3418ea0aca2bee11b405652da50d46035094af82ec25cd42db40afb457d231dd0be25cda0be41796092a927e04770486886784a5856f040e834801b382d8412351a8c06cd024aa253c12ac16c208008fff022101064105e0b870b5d076c0872a1a691a6e8d1e0349036980d8817352e750400457da2be92e748565056f10348200212d82ee28d1e034d03618235a8460457da2be9084c041902072349d0d2806d62e75048d42ec21a381a8c0da60373012552db4175c469ba34e92e5a8692034a01b100dc20afb457d231d90be20bfe0bcb04004246a46b508c0845004a7810390832082f057da4854483c159420743098217410bd031ca4f3884ac34781a4c0da60362973a82d20fde8246a42e8092a9065434d234e92e5a8d1e034a018880dcc06e121c305d8457da2be90ac8056e0bcb05d8460f818342f2c114024ac5c981efc878203b491bf834d234e91a3c0694037301b84b7a4192867bc15882db28afb4b6d24bbc6c3434786a34229c45fc35692350118209b28cd749778d57868f01a6823044ef86a3437680e745c1a0bb2866546578196419be8bde43a82377c73f419950dd88dde46ed0377c1d4c07502a070b960bab16610e5305d846230111008c0869a469d234780d280da6037301b842db4063a463ba2fec0c2017962db431de0cca90f745d7a377c0e7490f446ed019281d3c337e0f1c8471024625b7d214437fe0b7c0b7a0f2b0750066fa39dcb35432bc66fc10050bb2897b04bf8a1682e311308687909882d083118b67437681cbe2cda08ea103a198c8a2f0a190afb490a890e823c02368857415889e2c2b6c2074319c0e5c07442d690cd743110321cab841ce80ea41162175d066545370142819be8caf198d066543322331d19de0d0619bf0ab64284851983110c7783490371c330418a02c8c1005091c86ec070301059088c126a09a80aef08611137093506450bcb05c619bf08fa09350d97434906c98200217611574055e03f2a3d9d16be8c4602d081b35277c31de0bea8dae46d7a34780d2006e606df12568246a12d412ce1256091c901946ef81c101cee0750024d240340b9a2eba1bbe406620c2245e0bb08619030d063889b1040e83228b5a83490d5a82d287da8487211e095e41b950d281a8a227431de20701b8a0b8a467208028e9e43a8237681bbe06f906ef02319111e105a096c5982175e90cb19bf0671251505cc175d048e4332a15040a84049a466fa1c190de41d4a1bb43a7a080085d84b2ca1010101e0bba05df959382ec258c02c7616460b14a1868186c0bb605dd818e12b9286de46dfa34780d2406a002432243908d456c60800848d443b021dc0ed8080602030505c2b26862c08d993238200212350bb086190b14a21d810ee080602030505c2652564e080085d842ae01014081005dc05df14f4820024a30090c890e4b07211a82b92862c098b81039109c084f021204ded193c16114a12234780d6204f046af01b98136c862219af063846dfa1a488e74578d2c0616040a7d84d6819ae8c872b5504e6431c240dc358456f4246c4f342bf0867404df84a351abc8d1e035d01b880a688a070cc3048d42ec253ec2bb88d1e06a3035780d620da606eb01255136c85e5484b829ec129e04a90311013c919ae86010d0315bf4aeb853ec2bb88d1e0ad8a30f8ae4435e80dc40a9e4330a14f8938410010bb086740ae4234780dc4066142f804f0411b415c9498b84c8d0848103a2b3e5386091a85d846a301b982b628495466ba1768129e4ad6091a95bc49a392898a7d84d6819ae95aa4643056c51a3c0d7a097e02a7914f64f26091a8d46035883698092a9097053d92e68330a1b891b8c8dc7468f01a400d240d46037501af8265c2a7a080085d84407810202b288619030d018e11b7e869203501363894613638200217612ad0855c0ac40538512ee04bc07ab855112a945602080085d8420501db00bca928c06d324e88487410010bb094e144bb812f01eae15444aa5a14f811ae13bd0487219851a7c8d1e037314e38330a1b891b8c8d1e034801b980dd4067619af040042ec253d112ec0977025e01d681eae15444aa50552d0a7c13ca03730335d190e0661446b93bd89b5090e8349154c871b238dd1bb406ee070303a781c8c106926710d5a09b514be153d048d42a30127014ce090e4a910d3e8246a54d80cc286e24372a34780d280d46035881a88092a8486453d8253c4ef412352a4e090e469f21a811a3c069206a301ac40dcc06be024aa29ec13be933e153d0c870a8121518140e151e468f01ac40dcc125513bf048d434d034f80d7406de0243214d12a1a0cd746e721ba10d200694035901a9413bc894f092b048d4317018e113be84e2035921a401a8e049544a788bb867b8cdf8a7d8335d0a7c062e054f2277d253835ea091a86e64374234780d280d7a035294ba8200212350bb094e2440b021d810ee076c02f2a4ad41b4c86d4468f01a480dc40dcf0330a321c66bc5360080085d8420721a3924ca8d1e030c818680dbc18e20800848d42ec215780fd2148b4a5da321c28488d1e03730335d0a7c14be054f212700a6005320487234fd0d428690069301aa01ab6098e09b506be434901a809334321ca5c4125514f62a7a091a94ae066ba1b990dd08d1e034a034f80d4a1289090d053e0317052a11a3c06e2064f86608246a35181abc06b1024aa526026b48638496c236fd129e06920278a3568136c84de09b5048d4a4682a790d7c8692035003568090c894f0278a429426d44a34114c13c6091a86614371237191b8e86e549dea34780d200692034a035181abc06b10373036580d7c0dbf03510121911ae0495453d8253c153c946e066ba18b8251c18e20cea2d5a28b6066143712371d0dc88d1e0349034980dcc06be06df8356c18ee8c76481d8335d0ce81339153d048d4643850cc289c8d1e069f01b78090c903b066ba1ba10d2806a52513048d46a301ac40dcc0495466ba29ec0c5c103b46df236fd0dc086900349034981aec06a006ad035f8090c890e454f2253c140e04f1426d2137829a4123528488d1e03730335d0a7c103b46dfa1b810d240d260350035f8121c849c153d0d3e24cd048d46dfa1b850d2406940350034e8121c893708c10400485e840e82d28fc782ec21768176c0bb702ee02ee8276e126f0243211e0a02c1bb11bbc8dda06ef81ce80ea0416e136c404a25de335e27bc04004246a12d827e88a56052b82a791af486be468f01a480d1c06a006ad010392156243a0800848d493784994090c890e4207220bc08d413c944a7822ed0d348d37469d234780d24069403730371c0dc212b30cc304004246a10e810ec0877024a012d81176869a469ba34780d2406e606e384a98330c1a50370c473c370c17610be0062026a10d1e26bd048d494c849582d0830fc15f6913918ef06900d9106e223f7062e084ba434466bc347836f41b890dca8d1e034a035180d444eb60800848d440b8119008ca0927078701e28987c49ec250e127e121d0400441b01064121c91ab08c105d845f3017c40cc291b218ef0d1e0371016a8330c1001091a921948e4a2bed129e087606c32361d0d8886c5468f01a400d240d2606bb834b81a6e06be06df81a840dc80460463b231dd121c8660449b833e8105e0445427102a7914ae051102770a7f8330230190dc48d1e0db10401487ba377c1bbc04164447823190df28df646ed01bc01d3c073c21eb06a146930356c26d4376d0ddc37ee115c105a1a3c355e08f0121a098a136a1a3c34fa0d2006ac09b50d5709b504004213010a04ef414f80c5c0638436f21b811a3c0d2606a3035f824fc2a7a0cc289b64371234786af43ffc1b2c0d9f05c38b5782e20cf786a321a951a3c0694036f01b880dd006384330a18b819cc335e2364198608ec12561bbe377a13b41366201a2ada0d8c8694035704da868f0355c4d7c1714252c1b911a4c0d5b135f048d453d81518092a893a0ced062c0991a1b891a3c06b1026704f082ec219810cc28601064f013c10d6286b2468f01a4025f88dce24e1068e4348a34780d2406e2097e2373c939c347834744a30242c1761260885fe033021b890dca8d1e034a035180d444c0a24f61287093f0486866ba3278340c12a054f4103908ea12560bb086de0371018e10bfc19820bb092ee031c217f818ac0660466ba1b891a3c1b9a0dbc8dbf468f01a480dcc0dc7066ba32783304253c278c103911dc046a092b068e4348a34780d2406de03710373c0c708660467d0cd78964a34781a8c06e6093f0335d090c86a0435121a480d280dbf0372818e119f419821a7c06de0371012190c708660493f233e80d4a8cd7434a06e88246a3518944c2368207429dc09fc141a1bb406ee03880389c876414f80c5c4aca24b017620bb084f14358a1ac91a3c0690036f01b881b4e06384330a17c02f2c17610be00c8609508cd78224849a829f018b80c7084f1436f23478358c3178167e31da0bb08d46435221a951a3c0692034a01b780dc406d40374125a8278a26fc4db449bd0c584a1e193e335e11dc12560ca219821a7c86a04351234780d2406940373036fc0dca49d2091a84b404b3049586a321a951a3c0694036f01b880dd00638433021985193c067119af05d8469f246d50bb086a24921a1a500be006e50cc308d7121d05d8434721a451a4e8d1e034901a500dbc06e206e781b580cc285e542f8032180c70862e19af048e4332a396d0e5c8dda0377038180e100e9e073b041a4201a05d642e281710093490af19bf05d8469f21a810d448d1e034901a501b4c06e606df81b940bca86384330a18b8190c335e091a85d8469f01b88090c8661425a01914092a85e5435221a4836a4176521908630235f0d1e0349036980dcc0dbf216105d94577810c1181e2cea0bb285fa23db04b605a30121915f686a1469306c588d70dbf8200a17650ad20568020b22f7915dc0430430305828200a17650ad20568020b22f7910bc085f02c12301c13dc89ef427e04dc82f2a1914330c17650cca91e842aa013f009b811ec05ef2475819be85c4031202c9d17ee33de0bb28631059d218284f7c1765156c91e2431882ce90c1427ba080285d94332a2f7923ac0cdf48e2214e015ac04dc020b221784f3c10050c640b3a43432217c16cc15e20c2247160d2834ea0800869106ad0429020742e1849fc2d18235a91a915f706921b8f0b46237f066542e2019e8593c36982f2c30982100108d084aa1a691a748d1e034a036980dcc06e1216105e5468f0da6831c244c86e3c19442f2c321c330c182034341a48350412d8168c22fe23501a821a4c356e0d8886921a6f11a31b8d0d1e0dc506e2468f0d6f83480d968332a319c864c313867bc15a415ce16021ab413661bec911d4378017100e782ebe0802918342e2843dd175e8ddf073b21cf11bbc0700037701bc01c1e0df60252a11c0082c84310230a10b448bc1005091c917942188219c082c8dde48ac8377c0e08126a091c916c083082eb9122e873a439e237680de00e0606fb0126912b41186091c866548b0012691c0c870646ed01bc80e74075205d7a17108984123912be04ae0230a245d0df48ddf0e0106654376237791bb40ddf039d01d4021f443de0bb28604060386868332a38190e0c8dda037901c880e740752055b22ebd175c85c42209048e42580440d156c85c4039222ebd0de439ea15f48dbf434906c482e684b182f2a30fc63bc31dd1ab486921b7f1036093505cc19bf048e4332a1c101c8e0e7703a8043dd09348bae425801738156c8cf619bf04ea45d7a428c713c377c1c8e2ada091c8665437ca37d91bb406f0070303a780e78049a466fa17385d742be909b286c6434a06ae85438cdf8200a1765157c056003f321714175e90e00b25068519bf048e4332a173809600cdf455b23a791bb41c8a1bbe39de175c85c402e70cdf873b81d40201a2ebe0bb28e7e03a602f79198c86040cc90e2646ed071684dd09cf820021235081c849542130259c45fc1001091a843a043b045e881d8cd78851872e8246a335d0dcc86e8468f01a500db206a50623a221c24ac2f79137404ea45fb09cf836a21a486e7c428c707c1568201a85d4474f2376839d433b8314417300c602cea0cca862a031702ce919ae85cc03380cdf868f0355c26cc17610d1c90b7211b05d846a3242011a3c0619030d101e82eca17d80bf219920a7c277e207642860a8812c608009005091b09db09b3041a09b50a77051f8a268200210281dbc4286137c26da099a13660ddc39da0ddc38de0bb0909c430d0425d207a335e0bb08639463b218640d10335e0bb0861a20e304004246a420c081c8451045fa4194096a12560bb0868e4348a349d1a3c0692034a01b781b9e06d620ed048d48318419424ac17611a8c86a44352a34780d240694036f01b500dd0103b066ba1a20207a0c76431605e582e6849a82302106026d42eb9175e85cd02e2849a8247225b812de126a2096123612ce08a6117f04b50220046086ff21c011bb40ddf074f039dc201a2eba0800848d42ec24128081c8451045fa259c096a054e063ba31d90c30062c02f2a19a824ac1001091a85d8421d021d80ed80ede045f217950a9c062c18ed048d44938cd78344030f863bc343c0c5c31da0acc2bee1a3c1b360d2036fa1bb4381a0bca840e436b21a50693c12885d7c1d40201a40a608028dde03800105908fc245e0df40704073b8231908c4848e45d722ebd12be094709350541093506de0c730a47030904da8298828ec54f410051bbc0700048ba123108fc0472082d04f913bd0622053304e68457849a827d09c6880086658200a37780e34071c020b227fc08e4285a081c84954348a1a48352434580d18337e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 19036 23131 == pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 19036 23131 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 34 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 3 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 23 1 3 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 33 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106)) (b4 : f 4 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b61 : f 61 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [8, 17, 41, 65, 85, 87, 90, 113, 121, 123, 168, 193, 207, 212] := by
    by_contra hno
    have : (pos 4 ||| neg 8 ||| neg 20 ||| neg 32 ||| neg 42 ||| neg 43 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 61 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 8/2=4 by decide, show 8%2=0 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, true, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b32 b42 b43 b45 b56 b60 b61 b84 b96 b103 b106
