import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (leaf 1275125763)))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348965891) (leaf 4496449539))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9866109059)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))))) (.fork (.fork (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (leaf 20341569134595))) (.fork (.fork (leaf 37933755179011) (leaf 11545744547843)) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (leaf 77524764762243))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8246941245443) (leaf 12644987756547)) (.fork (leaf 21441080778755) (leaf 39033266823171))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 21442020302851) (leaf 39034206347267)))) (.fork (.fork (.fork (leaf 39035280089091) (leaf 79187223900077411688054791)) (.fork (leaf 91818415939715) (leaf 83022725570691))) (.fork (.fork (leaf 109411004637315) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (leaf 40134925950983))) (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)) (.fork (leaf 79791760533807327459983364) (leaf 84122371432583))) (.fork (.fork (leaf 92918464454791) (leaf 110510650499207)) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92918464454789) (leaf 110510650499205)) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (.fork (leaf 92919001391241) (leaf 110511187435657)) (.fork (leaf 110512261177481) (leaf 1138699)))) (.fork (.fork (.fork (leaf 14844279480323) (leaf 41233498071043)) (.fork (leaf 85221614641283) (leaf 85221748859011))) (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740152582149)))))) (.fork (.fork (.fork (.fork (leaf 42332338626565) (leaf 24740957921293)) (.fork (leaf 42333143965709) (leaf 42334217674757))) (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 81000833945388945089052676) (leaf 81000834017453136196747268)))) (.fork (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (leaf 95118293082253))) (.fork (.fork (leaf 112710479126669) (leaf 112711552868493)) (.fork (leaf 112711552835717) (.fork (leaf 112711552966797) (leaf 119691183188135269071143044))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25840603766799) (leaf 81605370651179753903570950))) (.fork (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (.fork (leaf 113809185431687) (leaf 96217938927759)) (.fork (leaf 113810124972175) (leaf 113811198713999))) (.fork (.fork (leaf 113810124955783) (leaf 113811198828687)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 120899075936032527735685256)) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 85222151577731) (leaf 85222285795459))) (.fork (.fork (leaf 116008879808643) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)) (.fork (leaf 83418980732527781374738436) (leaf 83418980840614172431630340))) (.fork (.fork (leaf 83418980840616371454885892) (leaf 86321931657349)) (.fork (leaf 99516339658901) (leaf 117108525703317)))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (leaf 117108525670533))) (.fork (.fork (leaf 117110136348821) (leaf 1237015)) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 84023517438318590189256710)))))) (.fork (.fork (.fork (.fork (leaf 84023517546404981246148614) (leaf 84023517546408279781031942)) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559)))) (.fork (.fork (.fork (leaf 118208171532423) (leaf 118209782210711)) (.fork (leaf 1253401) (leaf 48929945329673))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (leaf 123318403422882320981606536))) (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (leaf 2080612379)))) (.fork (.fork (.fork (leaf 1946378259) (leaf 3959660571)) (.fork (leaf 2080595987) (leaf 2080595979))) (.fork (.fork (leaf 3959676955) (leaf 698225385127853240133640929290)) (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550643867)))))) (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 14698373275))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230797)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (leaf 122606218076303)))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 106113677893785)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 106113677861009)) (.fork (leaf 1335331) (leaf 21442960056323))) (.fork (.fork (leaf 54428308889603) (leaf 54428443107331)) (.fork (leaf 54428711542787) (leaf 54429248413699)))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (leaf 124806583574659))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (.fork (leaf 125905424130181) (leaf 99517413499013)) (.fork (leaf 125906229502117) (leaf 125905692565637))) (.fork (.fork (leaf 125906229436549) (leaf 126945623585576177102004386)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 25841275035655) (leaf 56628003282983)) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (.fork (leaf 56627600613383) (leaf 56628003266567)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 96218610196615) (leaf 127005338443943))))) (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127005875364007))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 59926403964965) (leaf 33538124849165)))))) (.fork (.fork (.fork (.fork (leaf 59927477723173) (leaf 59927477723149)) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))) (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 95119232770189)))) (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 61026049810471) (leaf 61027123585067))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585063)) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894))) (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (leaf 129966536164050399005032590)))) (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (leaf 106114751733905))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 33538661720085) (leaf 93089501971846011145191444)))) (.fork (.fork (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (.fork (leaf 134702322573477) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917195880447467618452) (leaf 34638307680295)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 30239992635415) (leaf 34638307581975)) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (leaf 135801968418967)))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169)))))) (.fork (.fork (.fork (.fork (leaf 35737953443865) (leaf 94300641405253634983526424)) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (.fork (leaf 106115288703145) (leaf 106115288703129)) (.fork (leaf 106115288604825) (leaf 1531963)))) (.fork (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (leaf 68723839311901))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (leaf 139101174472885)))) (.fork (.fork (.fork (leaf 106115557073053) (leaf 139101174472877)) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (leaf 140200686117047))) (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (.fork (leaf 12953575585) (leaf 12953559225)) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54430859288579) (leaf 124807791796355)) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (.fork (leaf 124808731320451) (leaf 1613893)) (.fork (leaf 46734412161093) (leaf 42336097181701)))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 55530236715013)) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (.fork (leaf 97926681115941660810297348) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 112713432342661) (leaf 125908377215173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117111478853765) (leaf 125907571875973)) (.fork (leaf 117111747289221) (leaf 125907840311429))) (.fork (.fork (leaf 136617030250594996665729156) (leaf 1630279)) (.fork (leaf 56629748359175) (leaf 98531217821735768159698950)))) (.fork (.fork (.fork (leaf 118211393167559) (leaf 127007486189767)) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (.fork (leaf 118210990497927) (leaf 127008023109831)) (.fork (leaf 118211393151111) (.fork (leaf 1646665) (leaf 48933166964805)))))) (.fork (.fork (.fork (.fork (leaf 57730333745221) (leaf 48933166948361)) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896))) (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59929625468997) (leaf 51132458639373)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59928551661581) (leaf 59929625468941)) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 121510062301325) (leaf 139034586759936223286427788)))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989293708)) (.fork (leaf 131405666967751) (leaf 131405532717199))) (.fork (.fork (leaf 131405532684431) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))))) (.fork (.fork (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (leaf 62128917192777))) (.fork (.fork (leaf 62128917192721) (leaf 114912858317001)) (.fork (leaf 114912858316945) (leaf 114912858284177)))) (.fork (.fork (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)) (.fork (leaf 1744981) (leaf 64327672045637))) (.fork (.fork (leaf 51132995510293) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762974726246480931749908) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 122609976631447)) (.fork (leaf 135804116164807) (leaf 118211661586583)))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142056975131983386175389846)) (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598))) (.fork (.fork (leaf 1777753) (leaf 53332287332425)) (.fork (leaf 53332287332377) (.fork (leaf 53332287234073) (leaf 103972048106303450790821912)))))) (.fork (.fork (.fork (.fork (leaf 119311441764553) (leaf 119311441764505)) (.fork (leaf 119311441666201) (leaf 119311307448473))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 1810525) (leaf 53332555767885))))) (.fork (.fork (.fork (leaf 68725987057749) (leaf 53332555767837)) (.fork (leaf 68725987057741) (leaf 53332555702301))) (.fork (.fork (leaf 68725987057693) (leaf 105181121517887267174711324)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825498701855) (leaf 105785658223678075989245982))) (.fork (.fork (leaf 140202699579599) (leaf 122609976598687)) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (.fork (leaf 1843297) (leaf 53332690051161)) (.fork (leaf 106390194929471084095537232) (leaf 106390194929471084095537184))) (.fork (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192)) (.fork (leaf 106390194929469984315408416) (.fork (leaf 98) (leaf 226)))))) (.fork (.fork (.fork (.fork (leaf 6913040483) (leaf 6778806339)) (.fork (leaf 6778806307) (leaf 6913024067))) (.fork (.fork (leaf 6913024035) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (leaf 16309330147)))) (.fork (.fork (.fork (leaf 15369789635) (leaf 15369789603)) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328745918563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (leaf 64328209031205))) (.fork (.fork (leaf 55531981545509) (leaf 134705812644067)) (.fork (leaf 128108474425541) (leaf 128108474425509)))) (.fork (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 1892455) (leaf 61029942616163))) (.fork (.fork (leaf 65427989127267) (leaf 57731273482279)) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (leaf 131407277777123))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (leaf 135805726941411)))) (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (leaf 62129454243913))) (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 128108474212521)) (.fork (leaf 147498100659037338362216648) (leaf 147498100659037338362216616))) (.fork (.fork (leaf 147498100659037338361987240) (leaf 147498100659037338227769512)) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (leaf 68727060930605))) (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)))))) (.fork (.fork (.fork (.fork (leaf 1957999) (leaf 69826572574823)) (.fork (leaf 62129856897071) (leaf 69826572574767))) (.fork (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (.fork (leaf 149311710749391465442230446) (leaf 1974385)) (.fork (leaf 62129856946281) (leaf 62129856913457))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (leaf 68727329300565))) (.fork (.fork (leaf 112434676557187077582389332) (leaf 112434528969722038816768052)) (.fork (leaf 139104664461493) (leaf 139104664330421)))) (.fork (.fork (.fork (leaf 134705544077493) (leaf 151125025727869210456785076)) (.fork (leaf 69826975162423) (leaf 113038991888536552793096246))) (.fork (.fork (leaf 140204310323415) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988790)))))) (.fork (.fork (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (leaf 8389615707))) (.fork (.fork (leaf 8389615675) (leaf 8523833459)) (.fork (leaf 8523833435) (.fork (leaf 8523833403) (leaf 8255332443))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 935920755438411884356153589818)) (.fork (leaf 16980598971) (leaf 17114816699))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732019293))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732019261) (leaf 68727731888189)) (.fork (leaf 114852675792886373586534460) (leaf 139105067180253))) (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (leaf 69827243663455)))) (.fork (.fork (.fork (leaf 69827243663423) (leaf 69827243532351)) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))))) (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4210951)) (.fork (leaf 4227337) (leaf 4276489)))) (.fork (.fork (.fork (leaf 4227341) (leaf 4243725)) (.fork (leaf 4210959) (leaf 4260111))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4342033))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4276501) (leaf 4210967))) (.fork (.fork (leaf 4260119) (leaf 4276503)) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (leaf 4243739))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))))) (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (leaf 4243749))) (.fork (.fork (leaf 4276517) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (leaf 4358441))) (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292909) (leaf 4210991)) (.fork (leaf 4260143) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (.fork (leaf 4276533) (leaf 4210999)) (.fork (leaf 4260151) (leaf 4227385))) (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4211007) (.fork (leaf 4260159) (leaf 4292927)))))) (.fork (.fork (.fork (.fork (leaf 4227393) (leaf 4260161)) (.fork (leaf 4292929) (leaf 4325697))) (.fork (.fork (leaf 4358465) (leaf 4227397)) (.fork (leaf 4243781) (leaf 4276549)))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4276551) (leaf 4227401))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4309323)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4243797) (leaf 4276565)))) (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (leaf 4243805))) (.fork (.fork (leaf 4292957) (leaf 4325725)) (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959)))))) (.fork (.fork (.fork (.fork (leaf 4325727) (leaf 4227425)) (.fork (leaf 4260193) (leaf 4292961))) (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4276585) (leaf 4227437))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4309357) (.fork (leaf 4211055) (leaf 4260207)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4309359) (leaf 4227441)) (.fork (leaf 4260209) (leaf 4292977))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (.fork (leaf 4276597) (leaf 4211063)) (.fork (leaf 4260215) (leaf 4211067))) (.fork (.fork (leaf 4243835) (leaf 4292987)) (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453)))))) (.fork (.fork (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (leaf 4260223))) (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183)))) (.fork (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4530727) (leaf 4538755))) (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4407687) (.fork (leaf 4456839) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440461) (leaf 4424081)) (.fork (leaf 4456849) (leaf 4489617))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4489631) (leaf 4522399)) (.fork (leaf 4424101) (leaf 4440485))) (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (leaf 4555177)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (leaf 4456887))) (.fork (.fork (leaf 4440517) (leaf 4424137)) (.fork (leaf 4456905) (leaf 4473289)))) (.fork (.fork (.fork (leaf 4506057) (leaf 4538825)) (.fork (leaf 4407755) (leaf 4440523))) (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))))) (.fork (.fork (.fork (.fork (leaf 4456911) (leaf 4506063)) (.fork (leaf 4440533) (leaf 4407767))) (.fork (.fork (leaf 4473303) (leaf 4440541)) (.fork (leaf 4407779) (leaf 4440547)))) (.fork (.fork (.fork (leaf 4473315) (leaf 4555235)) (.fork (leaf 4424169) (leaf 4456937))) (.fork (.fork (leaf 4473321) (leaf 4506089)) (.fork (leaf 4555241) (.fork (leaf 4440557) (leaf 4407791))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4473335) (leaf 4407803))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4407807) (leaf 1138707)))) (.fork (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 1335307) (leaf 1138723))) (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543863340) (leaf 11678081070)))))) (.fork (.fork (.fork (.fork (leaf 12214951990) (leaf 1531915)) (.fork (leaf 1138747) (leaf 1532043))) (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13691347020))))) (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (leaf 1794187))) (.fork (.fork (leaf 1138803) (leaf 1990795)) (.fork (leaf 16643981323) (.fork (leaf 16644137080) (leaf 10200743955))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201751576) (leaf 1335315)) (.fork (leaf 1335443) (leaf 11274616851))) (.fork (.fork (leaf 11275493416) (leaf 1531923)) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (.fork (leaf 548883) (leaf 1204291)) (.fork (leaf 1597587) (leaf 13422362643))) (.fork (.fork (leaf 13422977096) (leaf 13691412556)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))))) (.fork (.fork (.fork (.fork (leaf 1990675) (leaf 1990803)) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 92369177608216) (leaf 94568200896536)))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 100065759117336)) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 109961363914776) (.fork (leaf 10201292824) (leaf 14698086424))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (.fork (leaf 11275624488) (leaf 11543085091)) (.fork (leaf 11544059948) (leaf 11678277678)))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659)))))) (.fork (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 745507) (leaf 1794083))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 942115) (.fork (leaf 1335411) (leaf 1990819))))) (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 112161460944936) (leaf 11275034664))) (.fork (.fork (leaf 14698217512) (leaf 11275231272)) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 112161729380396) (.fork (leaf 16308863020) (leaf 136350985551916)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 13087653934)) (.fork (leaf 109962840309806) (leaf 112161863598126))) (.fork (.fork (leaf 11677687854) (leaf 136351119769646)) (.fork (leaf 100067638165556) (leaf 12080078900)))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (.fork (leaf 109963377180726) (leaf 112162400469046)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1531971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13691740236))) (.fork (.fork (leaf 1794107) (leaf 1531995)) (.fork (leaf 1990715) (leaf 1532019)))) (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (.fork (leaf 13423370312) (leaf 13691805772)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1990851)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 112163608428616) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 13422714952) (leaf 16309092424))))) (.fork (.fork (.fork (leaf 136352864600136) (leaf 14698512460)) (.fork (leaf 16309125196) (leaf 136353133035596))) (.fork (.fork (leaf 1794163) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xfd407b9077f01fcc1ffc41d520dc908150ffc0793837940a5209e81ee008dc41f743bc01e380fdc07f54870a3cf97e9e06f3601287c383bf0fb6510bc04a543f901e4c0f4487f843f481ff80f243fa85de52fd3c0bdc063a0a04a1f1d4226229d037b237bd2556068e034881a800d4c06d0037101ab00dc0070d0256b02ca0dd41e4c15dcbed9442f1072d0a54052b0296014b415ff01fa0f7007f203fe81fa40ffc079203bf106f080443fa842f601114088820a7143f07c782e901750836e1fee15dc8aff81d505d60577216f8833e854b057f01ff40fd207f203bf03ff80f700aee60d3a15401fff00927db2879207ff81e8910bc402442228a38c3fc504f07db2885e20aba2d78088c04450220851e5087a0714438b21c610e2a0717038c81c840e5a0732039e81d141cbe0735073f81ca80e76124503f481ff40fe4077e20bb217b04c580ffe03d121ee00f2407c76093a18e8f90c3ff80f2407a243e3a1ee082dc863a0f621f219ebfa1a440da4070320b381f550a6105660a3c050e20adad5048282050447cfa13700a64045d20a42159428c5041482843e7e3e3e050d81f707fd03f91053913fe044407ff0f3740f7007e979210ffe03c901df80f7007e91f0207c78220851e5087a0714438a81c85abf5031a0704fc386a8205046079850382e9c0a6857721328099604cc03fe81fa41ffc04a55f6ca21780f448445022201df80f2404ad435521a381ade29e21e47c02282532fb650ff6843d0220851e50e288716438c21c540e2e0719039081cb40e64073d072f81cd41cfe072a039d84914820a0f9f4286903ec0faabf0b1f7801f6d0fbcc0fe025a24722070c12990a64045d0c0faa3b908d440e1096906050235012651a34a3910a60046b08e4218140ae83c7c424cb57c8577230797e8009be1fa6018550b008c5f0288065d8577214a80a56052c029681ee41dfc3ed9442f407e85ff27bb8252a2bb97afe8691035601b000da40703038681c447dc83f3e42b702b787e5a84ad42fe0192c0d04a8aa5f7daefd10dec89be034701c18332c2bb9157c35125f6902b787e5a864b1f7da1c050e04870343470347c0d22068d035e01b0c1afe06c7035cbedc8252a2bb9695605805585818310c0404c11081212710ac03bdd09090b5e81390aee426602bfc0ed0079d03ca01e681e7c07958045408f1e6e902488120079647bf81e8c0f06076d03df3f9883f901ee1fb1c27fe045c1ec80fdc1f8320130f3e9e6e81fa40efc07b803f902bb97f10bf54431d818f40afc3fa14f6f8effa02322d780ba6406e2031a13480ed4078103d603d780f680f6e03d22fe8508880bde0f2b055703b881e140f560fbf03f281f9c1efcbfa1422202f783cdc1f1d08884056202f21ff2026501310be80779078f01ecc0fc80fde20268f3f822381d9c0ed6077203ba01de80ef8076945ef3fa185ef3f8e9e6e81ff41ffc077e03c901fa5fa9ca2780f8e8401422304d6c08780440022204d58282e077603fa81f881ddc07e103fb01e2c0f9a8f5f040fa1c510e308715038c81c840e54124520148f375fb2c1748271a181f0fe90bde7f110691570307c75dff3c81820022bb9099204ca026581330099a0afe2008a1dd00f100fbf0202810240f38bed9442f10dd8253219c57f9abff542ae015740f0a122f435521ab10d5cbf4e034701a440d2807ca4380837bc1c3c053209040d7a42716ac9103f1a19400fa0846b4fb50401425321e48245e86aa435621ab97e9c068e034881a501ade07010348037bc1c3c120809c5a32fd5922065003230aeb510bc18ad1f6ca11280896044c077723b7d1dbc8a5e08d7a1c850e448715038b839f80e7c4d267f8488ee03b381e141e3c079003c1a3bfd0aac04441dff3c778917a1ab10d220def03f50fee10ef60f3f43e221111f6ccfecc7f6a9f017f450769105a3ed985af0fd51290805ec1af481e893e2a0efe07ff81e4c7902b10e0fd43fa4077f01ff9fafc3bf80ffcfd4e1dfcfb6615dc852a0295814b00a5a07b91fc00fe5c1dfcfd9255d4fe2210bc3f861fc721db90ed28446153a23bb90cb6fe227eecbf87553a2196c7f1004467ecb0b5e76e50f3f7ea70f7e43cda111854e887e2432dbb72824d0fdb516bc3b72431d07c547eea3f645698811100f88fd7e0802840e03be81db91dbe8ede42220505169a410053e023f64420701df41ddc876e4268b70d83fb3f6183f53ed985af031f9db94fd4c0fe43f5b45af0edc918fc1f1e15dcbf58429687c79f6c21f1d0ff084457b1d0b5e78893ed843f901110088cf2fe088cfb660d58ab8b24550aee42f70a3387afe869103560367c1bbe070d1eff8fbd97db4fb5a15dc85506ae70aee460f21601235a86d04368a1b490da684f103470347c0d220692037b035fc0d7207047d870670433ca1c2d0e1a868e0348835bc1afc070106f78d6dc7df68aee4338215e00adc0ade033ca5f950e16870c427881a381a3e0d6f034d81b080a028503450f0d239ec1417b80df2b4e377db04a5457722af809ba3ed21a7b0d4490adc0ade1f7d0fbed0c9620e5423e8126c453812b66b6419760e06b2a14348810d8aabc12950ce0bdff0305a1a24098815c2094a8aee5a70a15ac13be056202b08d6a86b3284ad434702479a944129515dc867042b1015840cf284ad430134de857722af9a8f415b4cbac1ff87a3e07fd7d890aee42660f5fd23ec182e0dec8def437c21be50d1c0691034901a501ade0d7e036301af40d8a06936a3d07e97d8535b70c2b0aee43dc01fc81ffc079203bf01fcc1ffe079303e3a14b47cb884c9026501330099a057a02be82bf8245e87a2435521aad0d5886ad43470347c0d22069206b7835f80d8c069b036101a400d880def035f050246bd207fb5f4b217607d24f9f20ff085d31be7a17b1621c16240b04058502a98b35544e4102943ef2d4780e42872247cfa142c0e2a0717022e839f80e7c3e7d03eaa277da9bc11adac841001183c8c1f5f1d81f797ccc35741a99a1f5509e604f20298046bd0c2a840c513901c850c3c0410038a818750b52f51e6a3c0f9f429909ab47a90b305146801c8d0e32072629bf0aee5f18a152c4226054d054f060d90f4487db5f25218e818fc183e4f63013440bae35e8424334d09f1ba16f808dc04d11f1fa17b00bac3e3b03fc2d3e07a84b3667c7485d102e981fe10b50f61e5aacb4f80f633bda83fda17487c242e6816480a3c1ed1412957bf83e0503fda17487bc684a71f090f8945920357f113bb62f831d05025307c86f646f7a7bbd0d1c069102f601bc40e1a060c5a5582fbc561607a2578c213446970ef5e7c0e9409437b237bd0df2868e034881a500d3806ac03499d299441ab9a096bc16f9f0141fe1307cd6520bac3d991aca3d888252a2bb96ba819c27b943d8c0252af78c7be2863a0a04a31f81bde8691035629ea9de52ba845106b59403fc2f7a83d8cd23625ae868d468f21a381a3e070106ef224e82df0f7687794ae6817508a20d5920357f096bb6248252a18e82812863c031f060f90dec8def434701a440de206ac1af5a12b50bd804b569a104a545772129c0c0404c302620f6307b4207fb5ed4a50250c78063e037b237bd0df297e5434701a440d28064a02fd01a600d3806d0037101b800d26145002c0216f00ac41436285d3bca57340ba845106ac901abf84b5c3d8cd8b60b7c3d9802eb0f6645d4235940f630d2583fc4f600c1f4f64d281293f8037b249f9ec7ca20d25ae868d498e81a3973541e8969d0b8ee0ba205d202e981fed7b001fe209a205f2024b8f5f5167cf5be0ca404f10a49059e7afd0690512705f07a6104014e09aaf150e8a874842c481c540e3414ef19f421c500e4e3d5e531784a48200a307d7aaa081f42d5011a07ab28715038f01d587abc85891a6a2ef9079160b6f4313061d8251a1c9d0e3407481ea885ba839081c902052858909470714546821c540b1246d608028c1f45b7a1898167c061d440fa18d808d047160a64d5e608028c1f438a01c780eac9912094c858302c301624791014f7439221c950e4c8715038b81c640e50072e03918d2540968845c39cd040142532704d0e8a874643a3aef910e2a0717038c816300b060586038a01ca00e5c072369a709ff03c982bb97966852a0295814b015fe3cf342e8817480ba63d091e8701f351f3c3ca00f9d07f85e85af2c43fd4f3bc6b8eef3a08028c1f4338a16440b2607cc43e8a1fb50fd8846b022e8f2c108e68721439121c540e2e0728074f049140b90868372410ffe03f98f39516bcf3ba0b14dbde1ffe0f9f43eaaf3990b1429c04883ad5bc3ab4dbddb89c1df80f2407fd1e6e215580fe407e91e5faf2303fc4f3190bd807f847ff83e7d0faa8bde03d121344520ebc880a7ba1c910e4a8726438a81c5c0e320728039701c8c78ace39e0fe43cc243f30f2ede6043ffc7976f2fe0fd207b803fc21e8955d4edca0f7007f203fc23e7d0faabb724268818e9483cf2791ffcf29e77c8efc608028c1f42c88164c0fda87cc422e8ceb125a6171e0f7007f203f481ff40efc07f307ffbbfe9df2089a54f2c3ff80efc07fd03f48f2450fe407b803fc21fcc1ffe3c7d45ef015583d141ee0791c85d30ff107f21e2207f885ef07a2860fa18d80c6a10ba0e288718438a81c640e48072a0a2d14f79e3ea4d690ba63c783f09046e78f7057439953c7743fc2174c17bcf1120a663c4e03c901e891f3e87f842688174c788885ec0896853bc29ee87244392a1c990e2a0717038c81c500e50073a073f01d8c0e5c073e03918b9f10c743c5603fdab2406bd2d9ca080284a651b78117427caad06425a212250f6cf0550b7c05d2032601e480f4487f842688f0d10bd83b72431d018ec0c7a1484437b237b91bde868e068f81a440da006ea0378837780d58ef127830863a031d818f4290886f646f7237bd0d1c0d1f034881b400dc406ea037881c041bbc06ac037001979778885bc02d8017090bf414f7491c0ef543eac4a90263a35e96d793c1103fc2174c77feedca0c7407f842e9818ec0c7a1484437b237b91bde868e068f81a440da006ea0378837780d583bc442f63b8085af0ef790ba205d21defa441d51240758438c81ca9df7c2bb90b008a3f0a27059e02f81c13829984915ae3c1bd91bde86f9434701a440d2806a6035601a4cf1bc1d1d43848719026801c8da34c1119de74ef354e0417e80c9405bc286d361559d6a12d5afd41d1538e4b1360e488727438a81c680e280756039c146682f82b7e831d0a248778c0aee43d121e480998ba860934288a6de504a545772eefd099404cb76e9060e4306aeed90bf205f80bf2a18080efc3b73094b3b7903bf01295094c8aee43382ee69095004ba02fe0aba82fcabb7a0344816010a963b8f425981dcc0f0e07ad03f003df90fc6879b4fc2014cc09a2d2c20ce085fd4339012950c0684aa15750aa650a963b7a03f501fcc0f260401460faee0d09b0076c03da81e910f2a87b14fc234ec83ff03bf80f2607a243e3a1fed09a204440299b4b682f887a28252a17ec0bf417e5430101df80f2412b615dcba2a42a5815f815fc057802bd81df80f240400460f2e9fc767e877a078f81ed00fca0fdf0870aa2890de286f24379a1bd10d1c0d1f034881a480d1a06f6036b01b740e0828f0065f21f0d18bc065202daab5bc0b6487d4442f03cf908280a5f02688ed040bb4dcca0b7c104a71ed3ae2442f01fa408008aee460f219c15d423ae95a7c04c742548228603072183517dc3b04065fa32f93bdc37d9091e0191819fe06870ef1a317818be37c0033ca16c90e16870c4386a16540828068e068f81a44081886cb036a81b280d88083f021088a356dde897e164fa15300f263b0903f9bb089c18079583f50df2c6f9c84d10f4504a5460f21c050e0487034f0d01a381a3e0691034d01af00d8206f6152a035fc0dac06dd030aa8a346fe485b243190dbd518bc050c42932130da474df053bdcac900380a4e850c1a868e745d3acc1d6e0df055920060e5d2d060d8252a30790ce084a90256019d019dc3ac4065fa32f97574bab25088a1a380db606f1295304a543382eaad095204ac033a033b8757c8701438221a380d2406ee037a1188860f232f920943ab20306a1bc50de6868e034881bd80dba1e450c2b14a4434701b6c0dd406f1030728c1c2fec19c1263a1e120952018390c1abaa0065fa8c0519fe22d151130400460f219c10e0287024381a78680d1c0d1f034881a680d7806c1037b0a9501afe06d6036e818556fe485b542db231780c6405a6020d0105c0a2c8512467f81431558c04630a4d04a5460f219c10c203a571163843840c1c860d5d32a192474508cbf42ad81c050e0487034f0201a381a3e0691152a01a641afe06dd1d1e05b68252a30790ce0ba5a4256033b841900cbf4310016d9294a1b6e59283a2e434723379d1c21924197e8701438121c0d0e08868e068f81a440d24068d036c01a641afe06dd037a08a1821c2060e4306a1fa4094a8c1e552a08a3c0b64862402cc814590972115a745a8701438221a380d2406f40870818390c1a87e9152a37c189d601ff40fd2df060ffa07e974430c1e4324832fd22348703431201a4506942bb9183cb7cf4295014ac0a58052d029702bfc0af2057c1ce9218400c3c07ea03e3ae7913e2a3a034200a307d09b004d9026d01db00f0407b503d321e9d0888dc6e088804d103c981fcc73fa85be71ef0444026881e4c0fe604a6460fa3ffc0ff687d547cfa3bf80ffc372e422e8a41d13de063508aaa17c409c82d0653268121c0968b387285907a243bf01e487312868e037881c040c1cb9d809d58a9d1552489e20ce086721b93ae7151bfe94a644f106705c8ba19c80cfa396003bf0e6e110bc39c703c18e6edc9b411103f0884004252ae6ed08f004aa1b9025f890c0686a6434706ee9b94ae62551e253660f8e8efe03c981fa808028c1f5cd28e65909b004da03da81e990f6287a75cb12117408d60587123705188200a307d0b24059303f801fb50f9887d15c902175808ba046b0268011cd22f4878e094cb98a44cf013400ffc04b4439421c540e4207fb43eaadce87cfc1ff9cc341a340d5422786e530c1f4338a3ffc0ff687d547cfa89900bac10fc4235811744d5a0721523701c541cbc0e7e074f81d8c0ecc067c42ba8195c0c082d3b4294a2e7d09c809ef030ea19384c38851d5494216200bd0b50e0802b928183f04004252a30790bf413994325018390de286f24379a1a381a3e0691034681b0c0d9206f6034c81acc0d8e06e3038381c400dba06154a1901a0918bc062e062f816d50b64b6f60902a165c0cca84554254050ad081885354210854583e001db80f0807a403e121e596bc687bb4f8ba117409a2046b02eb09b8038a4136009b204da03da81e990f6287a74235b4f58338a1fc00fe207ed43e8adf25695886570dfa87219c4f216f80f26390f03bf01e480f44b8ab0ce1049a0f8a81ee40fd404d103f981df8094cb8f742220e3990f06076e03e20d78d095c04b502b40db4c71b492dc4a5ba1a3817dc60721dfc0fff03eaa3e7d0f8e87fe02f8853dd520e8724439321c540e320714039401c8c303ad98208028444021d821fc0edc07c403dda9b79103eafb60235815d180841001094a8c1e4338218353dde06f1437921bcd0de8861543470347c0d220692034d01aa80d6006c3038581c480d420d5f035981b1c0e0e0697036e81c100cf2a8a60332019440d14865c4335018c06dba85c0029a816d50b2e0538021cab514090604216dad38a4513c21a41552486910ef1a1c3490d4307954e8b7294ef1a31783bf81aaa183c86705bf70e1b90e0287024381a1c110d1c0d1f034881a480d1a06a3035501b0c0d9206f6038581acc0d8e06d6038381aa00dba06f4030aa19e5514c060e4306a18080efc07ea03c981005183eb80a426c0136409b4076c03c081ed40f4c87b143d3aa35db9ac1001183c86705c1785f950cf29ce50385a1c310e1a8e1e432e21a381a3e0691034a0194018bc0696035301ac80d8c06d5036d81bc40d940690036201ab80efc05b242daaa2980c1c860d442f08a35082805f902ee0176c0a76079303f50e01d080084a5424d0b35409a204395be48101c084204ad429a0151012fc3830077f01ff80be29ee26dd21e927054868e037881bec6e461836183c868d035181aa80d8606c9037b01c480c2a86510345219716e468602032301bf10dfa8d1f034881a9c0db806f2035a01b200dae070803072a2980efc07ea03c98b5501dfc07f303ff38059b900a35c3d141e48080084a54256aa35c0bf2096f0332014ec0a6837f242010247c0a8807c743d1217c426a20444596304004206216740b4c16ca0ce0b7db1bf2019710c9a9ce5437e21a181a3e06f20c1b06704380a1c110d1c0692038581bd00cf286860c1b0c1e5b9b8670860f232fd197c9dee03170df052548064903258ca98306c1769bdac1fed1dfc07fe45270533029807bb8200a307d0b24059303f6a1f310fa28a5e6d7f2ea16e7f0c1e433821b6d0dba868e034881bd80e160703030aa9d8c33cc19c16f10867203c902bb90ce0b7ac426501df8cb8cdea9592048c26f4a2ea10f1c8dcfd2548183a080084a54201812ac6f20060d4378a1bc90de686f443470347c0d220692037b01b580dba0704065fa32f90c8edcca6f1c94a50de30aee43382183919fe06811afc8cbf9bbe21c050e08868e034901aa80de8077e03c9048bc27429e460c1b0aee465fa32f90efc376342658ddd10f24d7a6183c867043c9048bd0d5486ab49150aaa40d1c0d1f1af8a1ba80de20dff0308017f432ac19523bdc375a437b237bd0d1c0691036801bc40e1a6f06183c86705ba5019e5244206880343819445ab49c034306a18800d222316436d01b7553bc12950e16870c43470347c0dd406f106ef018350c1cb5f20bfb2d5616fba1e740f2a07805beb046b02eb01174239c1a140c5c5f960f2a846b0268b4f5860f218550b3a0c5e0b650c1f432c850010c3a919a0c85290e1493aa748338219c819fe06540cb90670433901a1c884c1001094a88ef023c0127877fc141d0e6c8e6e438a81c5c6a6a873e02b425ad88d7a7b4d203a86410320014188bec1005094c844a0225811301dbc8edf4223011c50e428722438a81c5c1cfc0756039f0441c2828858202c28149d0a0a146251ea49160b2c16ca080084130208851298702441d22fe516a0e020cbe4f0ea1c311a3e0dde416f0401460fa136009b204db03d4a1e9d092e0a5f02b88152127ec141e183c860d4f7781bcd0c2a8691031814748262812b50bf612ee08008bef02cb018390de286f24379a1a381a3e0691034681b900dcc06dd02ec817790b6485b642090108c206411ac0bac34e26af304004200a1295094c8c1e43e3a14cc0aac112d0a77853dd0e488725439321c540e2e0719038a01ca00e740e7e03b181cf80e4636724825248a80c982f655b1c81c050e04897e0253810310d1c0d1f025a220fc0d2a06b00360836fc0dec070b037181c40103e85bc1a558116008e28460023581f556cf285fa0f65ad7b10c1885c25b1b8188809820b5f030aa13d4214c10010ce092dc033ca13150ca60426249d06704338ad8381f3eae7c5b2b832fd0e02868e0385819e50d08067c42b48d981303a045902721ddd8200a307d103e85ae02340125855429410031b3036860f2307d0ce086714323019206c800cbe4380a1a380dec070b030aa19e50c540684030ea19f10c4e0569028ea116408b6c0da08028650091c01f5508d6113a4c0e934b82cb8114d7dac100151f005b102062170908420420152a04c59b1321269b11c12990f2433e944af812c0133e05da67ed361543c92ea194458d8640bb4361f43c932b5825321e4867d2895f02580267d9fb412990ece095e195ab3e983cf21da41dfe078003ca81e74656ad27e094a86704339019280bf40cbf430621c050e04868e068f836fc0ddc06990371816f00c069d6a4a1b0129c22ac267da3cc1c050e08868e034901bb80da619750b0104a7416f064d5234273950df8865167472b7f15dd060e544d860d9ae8122f9af2a1c540e484b760e2807566bc10aee4296014b43dd41005183e85f2025224c510e4e871a03a4016e90b5205aa09aa861d82fc017e40cf28adf095b06aa435621ab90d1c0691034a01c041bde0e1e6af1040142532441d0eac875843aca1c540e32071c039081ca80e360475423b211a008d44642137c06490280a1975147c144e183c86520290828fc0c2a89be0289a46d0280c30790ce086aa435621ab90d1c0691034a01c046b328def070f013c40cf2861543298192432ec2bb91ade06d003808d5d8280c174c6a4028f04c30ae78860f2307d6b0e0501426e013800a3a86154327264e860f2307d13bc04f30294a18550cac061e0c3b34a451e10732039ea8ee951a214a10cac13fa0bac46c20ba434e92717058042b1353a84efb53382f70a2c86a8235536add117a235f04005ab404b94283e8503426f14cf8577230790ce0868d434821a4d0d1c0691034a01b401c3e070d037c8160115bc067942fc0192c0cba8682432914408577230790ce085621a9d01405283e84f1034821a4d0d220694038681be40cf28615432981925455435bd0d74868e034901a340d5406a9515709be0288048e032ec140d691c148a094c8728230506aa4355a1ab10d1c0d1f0348835bc0d9406900362014d1a9341b0c0d92a3be080085034a4f01509315a0421659905d31a7c2c778200213740a029487028221031082404111a5ba14490a6a89df0a1904004577219c109ba0abe02c021b410da286d243470347c0d22068d06bf81b1c0e0e06b902822521c081884120208814ed0a2c867e0324866482e984c754784d3b85774129908ba1f1f4390a459d0e2a04ae2229056b04ef92158268817580a66bb02592c32fe15dc920842a80a6f90df291c025cb33a7173d0aee44ef815ac8d6c129515dcb4d2456f015b8095a86ac514e21a440d204b9665e6ce9a692ad2fe6988a896699b07f3077f01ee50decd3280dd806f351ad0aee433821b480de605804340860b8577219c10da006ea03789fc0825a2117017fc0472425f211a00916207e0b12bc8a09ba14de094c85d6087e2ce1d095c045c68e105d603f5040a52edc53de0bac46ba094a8aee43382131015be060c42fd0679834821a4d3b8c0691034a2e61825322d786932349642580cf9879fc129912be33e60f37348d0f4504014253212b808d406051068a86dc2394ab1c2004129909a233cd4257012d468f2348207cfa175c0a64045b68e1058902ab0176868f82cc3562828a782df0b2406534c122094a92a4091504c74095aae4a03dc8cfc00bb4d1a208ec8723438c81c98094884a3424b2c61822e13bf9a022d02d0b7c064c082521c050e04868e068f836fc0dc605bc1a1ba121c094887244392a1c990e4e8715038b81c640e34071403a503a7c0eac0752039181d200eba341a18242d10468881107687704a6460fad07c338c307d0cb205331a1da185c0c34190e5c908aee454f015352bbc1299183e867158242121c094887244392a1c990e4e8715038b81c640e34071403ab01c740ea4072303a40d068682c85330883a19800cc405e242eb812f423b41005183e859102c925cd9724210010802a884547c010316542883f026e0207d08b047e60ff6845c024382ff82ee484a442c313c883f60121c094887244392a1c990e2a0717038c81ca00e5c072319faa16f8659ec1220fe8845c05ff012f90b0c4efa0a96055502a982bb90fb687de455f145183dcb3e682d40cbb45b7c1005094cb3cd4207011280896044d03be83bb909a205d7023921c850e468715038c83a7c0eac0747108e2307d0b500b6f45cf2189888ac1005094cb3ad440f011e808f6047c0258812c80f22078c4268812810e4887254393a1c540e2e071a03ab01d480e90075d19d901e35592031dd5e4105d802cf0846d0bc69107394f07fe6745053208d8a11740e4493fa0b8f117a1d3f04014ee584bd42dd4445c65f41fa8080284a6460fa13446712859102c9016500fd885d705b7a1d150e8eb2ed438a81c640b12072803a981c8c08ea84b44263812502f4ccaf567001fe2094c87214391a1c540e3207280393132a99678cd04668685d819ab8bed866c630e019baa16240b3caf16080284a6460facbb409468724438a81c500e3c0728040fa12d10b58046605b7a10b90c4c0636233d0c1f4338a19840cc40617030d01f19667485560299816b0633e4176183e845a059f0cd350c2e061a03e32ccf80a6604892ee50c1f58700cd1065da0b6f42d5846790c4e1bb729ef0589578b07fa187007c284ff8a2110b50ccca0b1232be423b251383ae410055f6c081f438a21c540e48075a195f04a38200a1299183eb31b42a58cbb4659285d805b7a1898167c2fb60251a1c910e2a0714038f01ca0103e84b44233010b90c6cc69e080284a6460facb9865fc2fb619848128d0e488715038a01c780e50081f425a21198085c86366569058902eb81fed25e44ca20e8a8747438a81c640e2807280391ae9882080cbbd0b120555197981f65628607ce42d0011640baecbc20bb00b3e022d0b12423b4cbb40b409736094c874543a421c540e3407280393932a82002307d0c2e061a03fd21760634e8410059f0cb3116dea74b021101d210e928f9e438d01c705eba072703af01f69657c7c520b7c2c9002ed3277820021031226410ea080285a802eb8c2390e2a072403a28128d09488b6f420f2fb6832cb20c995ca16240ff0b2b8571522a10ff105da02df0b2418004c00964c41005094c87140394039780ea60761040fa12d10c0a14de42f5a15d80ae4337e183c8670430aa5f9545721bda080087014381a1a380d22068d035c9d8f8200a1299183eb27742c60134409a0099e03cf21e740f00079503d0812d10bae05a80394a1ca90e56a1c2038b81c640e340b6f43a801c600eb0074d031301680220e05bd08cf2207d0c66a1aa08028c1f591181e790f3a078003ca81e840bae05a819310c90d0c4c0b6f43a2a1d1d43848715038c81c500e46974608008aee4299814c80a60079643cba1e615108a5950825219305eca8701438121c0d0adc068e068f81a440d600dbf037181a5c0b7828f8021d21084084004c5552a1209991e2168016de874750e121c6408b044d608028c1f532e0c8c10e2a071403a503a7c0eac081f42de88dc030ec12990e420745023aa11d916de846a0227016540968afb5422d819303cbc1005183e865918fc8c77509b004d9026d0136c0f040f6f030c8186c0f6085d702d40c814611c8715039201cd80eb4320b42ab06438252212280f50b1fd03d2214cc283c121c63f807a858fe81e910aac0533081c04a497f4a88482aa815983bb6129208028c1f42c8816480b26059403c501fc40c3007ec42eb82dbd0e8a874643a421c540e2e071a10f1a1d480ec00727024381785094885e345ff81554334c1005094c8c1f432c8c70d08f4047b023e01e440f1884a042eb816a00e488727438a81c680ea6075603a401d740bd4910705b7a18d00c4c190e61be89ff14422c61c0ff085d702d40c67829ee854b02c4816080b0a2f5b132e02dbd0b2a31a8438a81c8408ea84764235011384db62fb543260f9f838a2fbe860fa19c50cb2064348cf21d690cc20662038aa6368200a307d0cb20724439321c540e320714038f01d281d3e0ebf03918207d0b7a04960234010b924a085ce423aa18d80c08866a094c8c1f420801224620a0fef18b3a16b462da14ef0a7ba18750e488725439321c540e2e0719039401d8c0e3a072e03918c4956248312c231f054b02aa846790fb0b15118a187cd832c8c5010a96058b02c1016140aaa07d858a181f3508b231510322a46796292875a43ada1c540e2e076303970bf1425f4307d0cb2061603130bd990c88871d438b875b8253219640c8a919e43ad26ebd81341001263a22905ebb04a64a77853dd0e488725439321c9d0e2a0717038c81c680e500763038e81cb80e46075d18920c4b0625012d212fc046a17b28c1a0c1cc196408b00645582e8c1f82002129915dc8c1e460fa16340b0605860299014c00f9a87d2498e841295eca840c4380a25f80adc0420021101a38096886c1037b01160097c852657e28194821ce18760bae05a802d0060c5183e865902c48161461ca871503a503a7c0b7a21e3422c0121408ec87224391a1c5c0e32072e03a381d70097c8b6f45f7018980c1886434300818cc2e6c10050e420745023b210745b7c155914bc1005094c8c1f58408c2f81fde07c142ab014cc29ee94ef039221c950e4c8715038b81c640e28075203918207d092c05ae02340471508e28636030eac0d90c4a06260243812f42f24129915dc85d702d40c24d095c30a942a5816240aac055502a989b6c0f7887bd43dd241295eca8abe0382215b08c241005183e94f74a77860c50e488726459f81c540e32071403a503a7c0e46081f42de811a024a084754319814cc0f8c18765f6c308c0a7ba1c910e2a074a02dea1e38253216240b04055602a989970601087c6025a211a0602ec11e09123067183c2175c0b5005a005b7a60c50b12870a094c87c142ab014cc29ee8724439321c540e3207280391812d112fc046a17b2811c508b21f36094c84ae022c0c13d0e2e071d039981d480eae305b0ff106270313083e860fa175c0b5005a00c1c020f9306291070313816240aaa269609db07220392853dd0b120556023b2175c3e0cc0003fc419c50c0a14de472fa1cc10e628717038c81c680e96075403b101d440b7a05eb42e821a2c66fc1005094c8659038a01ca01cbc074a074f83afc103e84b442de816b808d00605113394de82532307d09408724438a81ca00e940e9f03a9812d10b7a046a0302817410c6e17ae183e86050a6f21cc10e320e3f03aa2fb8825321c590e308717038c8397c0e54125209690401440fa9b790e2c846a0302940d842f0a210f80cbb6c5ff8885e144220b58200a307d5fb884d8026d01db00f0407ad07b7818640f2a87a442688a2115fd207a842aa812284540129208008aee454f0bf754aac131d032601374290e040c420a010457dac76d03d341005094cafd342250112c0ed284d102eb8a4202394307d5e2e2fb2430e01e440f8c87a15442213444238ac4d42a5816080b0abd6e0ce28bee05ff818310cf8860103362aaa8200a1299103e849602502121ce66410b90c7017ae092cae26197e9d4b49b0070182002129515dc8c1e57c301e740f2caeac5442214c80a60079743cc24c742094864c17b2a15b80e028702425381a381a3e06b00360836fc0dec06e30388016f051f0040c421081080084404c542932a95025b8865202e1215880c2a86220d05040142532307d09a22f2017b3a16440b24059402dca175c0e8a874643a421c540e2e071a039401d480e4e2f6b42c4814c8094887cc4243850397b2c129920eca1c2425e11fa978daf22822ca6e38252a48a82094864c0256a1c050bf6045443e72556026e85018200a1295094c874543a321d210e2a0717038d01c500e50071d039701c9c5e6e081f441f816b0092c04a04243812d112fc04661550a834513bc06010306217ec095a86aa434701a581ade149e087504004253210400b400489025021250096884b5022c020f9097c84dc05f70b2140c18840c4a43a35bd0d72a6e244ad040142ebab888200a129908f4047b115004a082c48ba88589a05d7566b04014253219c50c10078703f001fa012be067a033d81e6d09a205d7159aa1d150e8c874743a421c540e2e0719038d01c500e940e9f075f81c800ea4075503b001c8c0e4e05bd03000bbb50b120532025221224103e88bf023404728200a307d0cb21dcb08d78207d0b401079084221791094085e142aa8179c0cd285e5030b019602e6c100526a62ecb43b981e1c0f5a07e003f401e6d0aac053302688175c3b961084097aab358200a307d5d6c84d803b601e080f2a85560299813440bae11f2439b239bd0e708715038c81c680e500723039390518200a12995d5a844b03b4a14cc09a205d7148404758299aeaa8200a1e0159d41fcc0802aea403c0016a00baea6a20aac289c5150141e971da17b017bc05ee1735a27fc1ffe07fe03dcae958253211d943e44e1208028793077f01fa80fe607f854d92a248220e853302d40175c0eac875843aca1c540e32071c039081d140e54071b05b7a49140b40995608028c1f4284a870428541a351a3c869043470347c0d2206d00380837780d58070d065fa6f1065f4b9743e3c1a600d38b2820d1a86904349a1a380d220694038081c340df20cbf564b0cbe85772ac550aa02b815573a1a380d220693436801bc40e0206ac06ef81c340d280cbf465f21be4592c6f120da092a20da7040142de0175c0b500b6f42ca816780b4007c2440fa193008d028d53a9706705712ab2403d96060e4306a17ec593c0cbe4825077b80d0e06794386a1a440d202ae844ff81ff81dfc07f85574a9c096fd24a902454060e4306a4c745bfc2dff43c9814cc0ffc0efe03f501ee40fe607f84577219c1088c0fff03fda89a451a0226411428aa7451a807db454f82af83c722a75433ca1a380e1886d0068f884482c04b7cc3e3c89e03e40230156e12db287cfa1ee40f26b7da5aac1e5e0fe60efe02992df19573a4bcd6f1c30795ac207b816dda18400f4485da16eb0b79113fe07fe153b07b114cc41f1d15dcab1542a80ae050d1c0691036801bc40e02070d0307232f956246f060ce0adc2513c21a351a3c86904349aaa490d1c0d1f034881a500de2070106ff81c340df2060d465fa9f60c12c8b1c466a060e4306a8c05511e92a70e072db416db21a380d1a2ae80f4506f10380adb383f52da796c9860e820021c050e069381434701a4408040437037b01b742208a9d25b1e060e4306ab57c5b2687014381a1a380d22068d03550a9d50d50054b03ff0b6550f44aace26b52d77556707a28338232fd197c8cff5ab70c1e4378a1bcd0de8868e034881a480d1a06f6038581b740e080615465fa32f90c540c5e0329019180ffc07a256b18b5b85ade0fff03fda1fe108ba226402eb0b555220ea32a44f016d6183e858507ff81fed0faa845d02358899048dc061d4272851d842f077ec9ad412680f70b55a3c3405f8065fa32f939ca8670433901a1c337018360be2b4da55cc7b5208028c1f426c013680ed807ad03da81ec50f4c87a443d3a11740a62046b1237123f820021080232412990ce2858102b4015a40968867c4303868c8200a1c501cfc081f44f7052983c983bf9699c134480941fa80ffcb4c208883dfa08028c1f568aa16440b2607ed43e62b4690a6204440268811740bac0476439121c5c1d3c05c842e3a191817dc13a1197f07c051eb2b4584f801fb258eeb39e0f7205da166a0b33459e485560299813445a1407ce4c5887c983fda11745a0c848a0fb704014253212910e488725439321c540e2e0719038a01ca00e3a072e039188dbc08e284b442330207d09c8974a59e01f15597b23d6566a8b39c598687fb4268814c858a01ba5374f0670547821a350d20aa92434701a440de20701038681839417a0cbf467faacd8c1b29ee10bac046a2e5f05550fb72ccd16662152c3e2a8f9f43fda3ffceee41111623c2bb9597c89ff054f0b2fc59888fef522c87fa966001f350f9c84d158a11cef0ff7186131332cb10200a12990f7487c242eb013440a6410295356841600e44aca50e4705330200a12991f3e87fb42688a34021f885d6039121c8d4d5a0717038c81cb80e4c236f45172c9a0801053428830701438221a380d24784e11bca8a311bf085e144220b4860f27720338417b458f21e2658ed2c4f197f0c1e433821bc50de8868e034901bd80e160704065fa772065f419c10d1a8690434701a440de20701038681831197e8cbe432512b585f784e84ef7427fd62cc30790c1a860e42fc017e4511292dc434701b6c0df60701065fa32f90c9a9e1d4308018800e1885b2468f81b65147c1005094c8476482c01c85103e87150242945f9441a17b451e0868d43482aa490d1c069103789ecc82ec2c4e93ec0cbe82cf2c4b83a424c455d24af150b12705a0e46905e16df085e022281f1d414ea20e15dc84c902bd015f415fc122f435521aad0d5886ae43470347c0d22069406b781b180de20701036501a401bde0e1e15e1218e8197c8cbf4910819400c8c27d8160e22178575a07c243dd21eed0bac045d14df9f17960681f090fa6abad4298011ac315a07f448d7a1c850e2a074a074f816f40b504e0e094c8c1f432c8afb80bb42bf103dd21eed0bac045d029909ab408d628e44390a1c890e468715038b81c641cfc072e03ae08dbc096885740294a18d83224aea81fde1cef0f9b05d815e1aaf291f3e845d0299046c50faa87214391aa3404d5a046b038a81c6448dc0e7e03930af550b0405850294a147513bc04dc0a030c1e4b978128d3e0e07de424681f6d5772061543170317c2a2c916439de07c842cf014c00b5028b316df27c10f7507c74904032f9197e922113ec0aeb510bc18ad57650400460f230fc0c421487029da12002064aec157501fe20fe887ce42992ba3860f2141135944a12315898ad38cf059e0e178ae8d0a601f223dc41292080284a6460faadd00f262b8a42c8816480b2807ed42dca17600e8a8747438a81c640e50075303918491408ec8475422e0ac6c25a45f8c904486b83fdc125136f4acd53b96074543a3a87090e2a07195341069006f7ab1382b11ee084ff814cc56e82b6c4200a307d09b004d903d8aac3028441005094c844a022583bbd0bb0211b482f84738200a129956322b3d440f011e808f6047c020681e350b3c211b43a2a1d190e8e8749438a81c5c0e32071c039a01d4c0eac075203b001c8c0e72214e42f1a17f856888c1f42c5015480aa811af0334a18580c5009fe0a110c1f4285214250c50061d431c016a42f541005565a07ed02eb8acd50e8a874754d221c28200a307d0b7685ba42d002cfc0b5205aa22b3040142532307d0bb021ae508da16480b28074543a3a1c540e32072803a981c8c248a04754f7fa131c098c17a6183e861c03c8886b83fd41a340dec120855cf0aee42a80a6f93c7292e548e092088a26a11b8252a2bb90aa01208431f018f00dec8dee46f7a1be50d1c0d1f034881a500d4006a606b7835f80d9806d0037501c040d3606b1035b01c280e2606ac038681a4c0b0084ad4972a0b385ef2a9e957301f1d25caa20e094c8c1f4299819040c8007fe03c983bf81f3e87b903f503ffc0fe6061d544901d590eb08715038c8175c0e42072a0922874a931c489e1447cab200bfa860d4375a347c3794609096e41080231c1295183c867042538aad10d1c06f1038081835247884c30301019e52fca870c43168347c0d84149a183c8670437b01c2c0e2412dc030aa19e50c1a9ee92549065538ff0670435521ab90d1c0694038083878552a19e608028714038f1488954da9268252a18094f545211238289e2094a8aee4338217f0e8042bb90a560653197d04a5460f219c10d1a8d1e434821a381a3e0691036d81bc40df60701036c81ab00e1a060e4306a197119fe06794301012b50bf6064d430801880451e16ca0ffca9723c72791a15dca9e942a5815f80af60550054f815385444060e4306aa9310c740cbe4380a1c0d0d1c0691036c01b7454a607fe152a01f1d0ff087b903f501e4c1dfc0fff03f9889a43fdc17e89cd41001183c85b554a50a92d081006140b4f0efe54952a2e5489046e151b01fe1548407b803f92a4395210a498f3ec7b0c261e945e0941832f90d1c069806bf01b6c2816a94a0f73a92685af01ff94e041c590e308717038c839fc0e76a24208008c1e5512078d440881e7d4204018480c282035409f063b031ea954860f21bc50de686f4434701a440d2406aa036081bd80dba06fa0382032f90cbc863a061f0a8390c26294a18ff07b80200a3079183ea926030aa18b40ff0a9f1426c01db00f0407ad03da81e91282e11f242998175c0e6c8e6f438a81c640e5007230922846bc08ea924e0f4f0efe03c981f1d088c0fff03f98a7983ef48a74256ca384530829e40ff1211a02f8211c83f901ee14edc100115dc8c1e426a013540f46852d0a0129be03dc81fa853ac85330f8f07f303ff01e4c0f8e8aee54e0a18e81dfc0cbe47ff814ac5124110743eaa1d590eb08715038c81c840e541245235f0efe0f6229b28872a8e494ce27bbd15dc852d14ce24aac0dec8def434701a440d4c06ac510b040143c981fa80f8e87b903f9816a00bae04460299816e94378874543a3a13400e2a07190ee581c500e46081f422c04768577227fc0a5a1208510707ea0200a307d5318298742c8816480f80935b03f621fb543c41f320f48941703d321ec142201ec6437c07fb50d707f882002a55d0d5486ab435621a381a3e0691035301b540db606f1115201a900d9406d90348024fd127ca94a03072183552d0292602db216d50832042708190400460f219c109aa04d70202010200c24061402d3816cd0bb8059d49a7a1a240d0c05430923290e14a501ee14a942bb90a5c8216183ca9461493018350b6c85b5432e2188149b41001183c8b1e058f85b38577230790ce0a92602db216d5197c865c429601880526c060e5442a2df819fe19b60d4f04004378a1bc90de6a27f03470347c0d22068d036b01aa0127ea276020c859d8234915e9492218f40c767ed6183c867042db216d518bc29184343819511bfc868e035301bc5442c1001183c860d4f7785f890de28615421381a380b32471a0dba86de434881a480de606a951b1105f423904014f6984fc028a68736438a81c50303a081f4233827b808e2941008aaa145c88a41001082204140b89072a49f821c640eb0441e0d1c8a92315aa38e0a68150a303e845d0f8f811a80a1c26de48f9a15a04b5a864e09dd05304b5d05d3063f28848380a1c0d0e08868e034881a480d5406a8037a0a214306c89e1442c17f4305c1138239489a40aa80509514b050a838a289c038c41bc544fe868e034692e58200a307d248a84d0039421ca90e56a1c2038a81c640e340721039e81c600e780473423404e55103e84eb059f018750b5216e233b41d1e0e028703434701a440d1a06aa035404b94f1bc19750e02a8960e0705d74db70400427125284c254104422bc30790fdc10e148fe061587f7211183e2c134514a412950bf405fb0bf2a1808256c1a380d22068d0972a2ac8883a455ca2ec1434293c2bb9510a854e054f9e7d82f987f882f91ec7860f278980c1a9e8825b91f1c094b09ff11eb217b00fd207b803fe896ac0ffc0aee43dc89ea10a96057b02a802a780a9a280e42df01e890fd4183643f983ffc0fb68793077f286982340b9e860fa125c09a2048a0250a1c910e4a8727438a81c5c0e340714039401d281d3e075303ab01d8c0e82074403a901d20502c284e540aa19a00b5a18760ce2a847053f215980ace28274337067c860fa19c509b828221413aa0e01f3e84ea0274816900c3a85e442d682ffc44b017ae0800a556082521930223485024380a1c090d1c0d1f034681af01afe050c428b213c008a61032094a84a6425a293b912fc48ae183e86714337033780cf8861d4275018a41f3e85e452ab02ffd2c9c4a691bdc19c5502005eb43020199c33e419b819bc968a094aa7fa52ab048a8095a897e03d121fa81dfc07930268860d90ff687db52c9a125c08b80566024302ff8af7412954fa604ad435521ab10d5c868e034881a500e020def070f032f9197e8650032309f600f448401425321fa80f2627d64225811301dbc8eef43b823b7d09a2053202b887c7d48ae14a2183c92e20ce104a65275a12b93e7425f80fd4079303d123bf80fe60f9f426889ee54f6a887f021d87c5d08ba26de438a21c540e5a739e0b3c70be08028c1f42c8816484f741f32091847ee4e961fb60a649eca0ff68f9f429927b183eea1f65092e8ade0ff685d61356843f120b007234a6b81c640fac8726450f04004252a3079255625f712db012b512fc0f9f53b109de04e92277c53770183109881578434881a400d4406b9036e81b940dce06e906f7814110a06958f4319013d009e204f3020621068137e104803ec21e791ddc078c03f101f710aaa91924204860203062176939a42bb9183c867053b9054ad0ce4995208008c1e430806b3d0d1c068d06df816f04e508aee430489bb842048adf13890194465f41005183ea6e742c8816480eea078a03f009d393bb4271d12f5814c80bae079d43e8a1344088a046b0ee48b6f83f6a9d240f3a85320222a1e2820021295183c85ee139a018310c0404c10262084094bb225cc0abc214110a06849c4348810600d2006a206f797a78577230790c1226ee108124f4c15be0cbe465fa9764345686210a09060c496e28f790c9406910eb521ae40a088503420b013d020642bb9183ca707430489bb842048adf0b2109c48197c86514ca30c1e4380a1c0d2c98868e0348819440e2406b90345218c4281c1001094a860c430101304098821024a95a97300c9415784d67a1271197e8691034701c090d720dbf068f814110b780699020c01154eb542bb90ce08672067f81a0445621185197f05321318a16f80fd49b7209d620fa0d1c069147bd0715039084748200a408425341e4d35441005183ea69642d5016a44d8284d00922a87080e50872a4395a1c540e32071a039081cf40e30073c040fa11640b40047342dda4cb50c4e4e56080284a6432c898fc4d5a04b4422d811d90e428722438a81c5c0e28071d040fa168009161d35441f213ac321c1ca14cb88715022c81c8423b412991dfc05d702d4097ac4d2c9479438a21c610e2a0719039081ca809689245022d811d108d61f5608028c1f432c899ed09a0124550e101ca10e52872a4395a2dbd0b748715038b81c640e340b3f02d001d680ea0071803a68190d103e86330234265d931f899d016de874750e121c6408b644d6080284a6460fa1964167e05a0132e012d108b604764390a1c8d0e2a0719038a01d281d3e0747040fa16e908d006434319816f45cf410050e50872a438a81c640e42071812e70475856f818082c8406154b350486037b418a830ec1005183e8729439521c5c0e320e3e038c01d60103e861d424b0119c09f810ba094c875a43ae21c540e3207280391812d108b611da0802871403a98207d092c17aa0f260fff4c5d0485290b0efe03f5262b82f707a2930a0307d0ff6845d10882167843c4863508cf2189c0c9c261c08d8a161c39004916094c8721439121c540e2e0728039f044ec25a4129908821479438a21c610e2a0719039081cb40e64073d03a701ca80e761245025a24f140ad007fb42cf0176017fc05c9425f2193809181f1f0277014390f4c19c14aac126f428221a38137c07010d67832f9197e904a0325a5d48577215b84bc021024b210194c197c87014b2621a3809e279120ce086720abc254ad0d2204f1035c850386b7a1ae50d1c069111ef1c308bf2a1a20aab4168841f411d508ec84580234081f82eb8b6f857721a990d4e86a84354a1a381a3e0691034901a340dec06b3036681b480e061578035d01601197c85044a2c0508c85d41aa90d5c868e034a01c041c3c0cbe51f80cbf8235847482990116c28c4129515dc84a7025a891590a960550054f015352ce4307d0ce2875603b1818750ccc19f24a6ca55603ff01ee40f2607a243f52593837429550374c12991dfc07de43eda1fcc1ffe254f0245013444a6e87244392a1c540e2e0714038f01ca01cbc075303ab01d8c0ecc074103a907c5c096885720249a56f860fa8ded0b3c211b42ec060c50c6a05ac23e3067152b2029f90b100567033e219b80c0c05eb42642173034641005183e84dc028122778419a8cde030ea18a409d805e3440fa179808cc10ba1ade86b9434701a440dec070b0381922182532307d0ce28efe03ef21f6d0fe6066803338122809a22537439221c540e50075303ab01d8c493804b4430ea19f109262481419b0497094307fe03c9860d90f7207ea03f981e891ffe24f7477f01f6d1f3e866702b2893ec0cd0048a02532307d0ce28497128c012850e488715039401d4c0eac0763124e24858200a307d0b18145a439421ca50e54872b438a81c5c0e32071a039201cf40e86071803ac01cf00944861d466f015250a94853c0215013ec103e850e020d85188253219c50ae4057328f70efe02532307d49de87db47cfa15940914936a0fb68f9f42b281229262c1fa80f260efe02532307d0f4487de43eda3e7d0ff687b903f983ffc0aca048a124f09315499e04b44a2d0124c48e484a1438a81c950eac071703a0a4c8860fa1ca10e548715038c81d000eb00a7e42750337830ec1005183ea4af42c2051690e508729439521c540e2e071903a001d0c0e300758053f213a809d2061d440fa125409fa152a092e0401460fa12850e488725438a81c5c0e2807561066a1d0414fc84ea02748187509fa207e0cd00667492d0c1f4338a1d580ec6061d4336867c860fa19c5092e2490466f019b8f25c1299183e86715240012850e488715039401d4c0eac07631066a12d10c3a867c431ca2598200a161028b487284394a1c540e2e072403a1812890a9485494215014f0e3e41c900e8004a142a3853e839ea1cf90e2a0717039401c890d1430790c9a8615489986fb83fa21f35304e07d243f60175808d604d10c0fa5cbd3e3c1c861f3ca1ca385f110f0e4312ab02ed02bb90ce0a3f9434881a400d4a06a8035a035b80d7206c8036b81b740dd20def0384014110a06a41a065fa1c050e04870443470347c0d2406aa036701c2c24de0d5f03698907c0c18a42f43390158cd3bc2bb90ce08679434481601157e24264d7e089b05efc30790c2a94a80319013cc0b68214917bf04a54304812e80bf805fb429504004252a30790ce08621030aa6b3d18be04f1027a013cc0d1c0cbe420621aa80d780dbf093781c09082c041a020c0347c1abe06e3037e08ff519fe04ba2ebd0aee425da158c418619360da40ddf038181c34197c8cbf51ed88fc10d1c8f8e183c867046b786b3c0a08862111f2a19c80d1006870b351a2b833826a3c33cc8f84416e1832094a8aee505c86708252a4b71098855e215dc8670432581584257419e608008c1e51e6a135009aa07aa03d901409459e8c8e465e849a03fe81fa4094a8aee5195217c40a960a9e03c9860d90fb687b903f983ffc1dfc07fe03f508e6d3d60a2d102fc02fbc45f407fb4306a4b710d1c04d1036d81c04197c9e1d4386a38790d22069406f781ab821d804ad43fc225f80bb004450a6b840a50a6005324731048a11b388e583fc43e7d24781f56092e236e0a2d012850e4887254393a1c540e2e071a038a01d281d3e075603a901d200eba129a11bda1678326205d80e5383e7d0bc892a405f7060e8200a307d0b7a05a802eb8847130628b3f02d001875103e863324a308be39cf0728439521c540e320724038c04a6825141299092e2335119ba1a380dec23194381a1c1127428691034901b740de805b54306a16940c022345425a817ec0ff685d60268812850e4887150394039784340a1e3425a2172c0ae41322094a86714256a4b7112fc067d026888adc09429f100392219f10e2a066e285b06f10380a318835521ab10d1c06910380837bd18cc2bb945aa23291195215403d148b0118342bb90ce08674067701e690aa08c520ce08d6f435ca1a380d2206f30381818390c1aa086197f2316030728c04306c1bc52a9a8c0e183c943b436821b490da6868e034881a480dec1561035c81c1035981856429e43b22556060e517f060d860f28b1d168419c1197e8cff3cb306704f1c8840945724b7208008aee460f219c10de286f24379a1bd12556926003470347c0d220692054f01534337086b5037201c2c0d4206e6035c81c100c2005d9033ca32f9197e8653061f818840c40050245dfa13d90804120615dc8f3e4870a1540955c17e4f58477ec30ac35bd0d72868e034881c2c0de60703105e8cbe860f21bcd0de88691034901b740e0879220ce092ab0307218350bf81e46508121a380d0e43b63e2e843b038a253700e2a072409430aee457785f78197c980d197f0400435401ae4127e893e42822140d08305232094a86a60378929c8a7ba1c9d0e340748423904b5437f06aa4347035bc0a0897f30a0714ef220f040148cb8c1f82eb92a588e4043f10bac64ce08441032080084230b4f0400420a059d825a2128d094884922377172608031def080107364737a1c540e320728039193bb8378a1bcd0d1c0691034681aa80d5078de230e10020bd818360800893e42db2109ca4341d590eb08715038c81c840e544eee437e863a07ff226882ec224d912b87f882ba015d80cb017420eac875843aca1c540e32071c039081ca80e3612450f9110fc830305eb8302067c83dc223d86b7a1ae50d1c0691037701bcc0e06060c505b8cbe8200a14cc088c110743ab21d610eb28715038c81c700e42072a038d8491408ec907443971ec4111421ff81dfc079302eb812990f7207f307ff81fa84226853302230441d0eac8758438a81c640e42072a436104a643dc81fcc1ffe0793077f01ff80fd4220c03fda88400f8e853302230441d0eac8758438a81c640e42072a025a249140bae74aa41ec20f5097284aad0e4c12990bb021f8507b083d425ca130a07cfa16780a64045d10fca51e50e288718438a81c640e42072a43d905a843c507c7429981118220e859e43b513603ad504014299011d908ea84590233081f8922812d108d411d215dc8518491fa15780c8c2151197f2166094d05d805b7a1d150e8e8715038c81ca00e464f020802875643ac21d650e2a0719038e01c840e8a072a038d82dbd248a05ac023b2116840fc16783fd417ec42d0060c50a48180d2a56a1a10ddd21b6094d04e5027211958f6221a389ad07c782d401005094c85d7108e285e50c641168a44c1d150e8e8715038c81ca00e4604b449229d2a908da17600e8a8747438a81c640e5007230922811d908b44bca43321fe2248a607e0d1c6b3e094c8728074f812d10c0a046a173f05300cb10401425321fa80f7207f303c983bf80ffc05d702d4085e428f2211c43a2a1d1d0e2a07190394039780e940e9f0391812d1248a060502350173908ea847242dea160c08b4522a094c8714438b21c610e2a0717038c81d140ea0072a03a602db90968859e0302811a80b7a173a0bf621610c190728074f812d108d406050b9d067050ad832fd197c864a0343a102820021c0d0d2206b90281a507d09e604f20b262138420641c112fbc461222fc82de080284a6423d011f0f1fc5f78e05c1001094a8aee433821a240d0e212f434701a980d640d6f036801c040b008cbe44b702afc0ac21208431f012711bdca0c7468f810080d481246080084a5457721a8c0dec1208065f21c0d0e088691034901aa00d7206d30281a160112dc049c4213049182eb9f1682ec132983a2a1d250e2a071c038a01d580e72842a42062bba1bbc65d60ddc82de0bb0059e022e816ed20ec92d20e8b0401460fa14cc23e48509427c813e09ac415403e3c19c10cf2870b4386a1a380d22070106f784820359e0cbf4c0997e58a0412838346a34790d20869343470347c0d220694036801bc40e020dde035601c340df2120841850aee4338219e50e16870d434701a441ade06c6036801c180d2006c402c024b940a6a20a5429ca138033241b742db412990e500e5e026404b4825321ca00e8404b442b9054a8a52870182002103109c604260a0105bc0b870cbf465f26f11416e05fb0c1906704307218350bf84ad6097412ba2665067043438603822284d4c3cb41001094a8aee433822bbc0d02067942fea1808412c897f1051849c8fa7860f9043c140125bc14de413e8536047f0533828041001090885644201010600c98141942322148032f4100115dc867042c0213150d02048e048f019e50818866b0a2c01a290a00923809ed1fc43f0b0cff25b9201810220817d0de286f24379a1bd10d1c0d1f034881a480d1a06d8037b01a840d5006dd069f0237d08e0a064103721ea8a4241001094a8aee4256a7e5012fe17e2424ea2a7c082a1212080084a54254880d508107a4a080084a54306a183940ae84a9101aa1020fbfc12950ce0a04f43d5012b019dc14844a518dee8252a12b5098608df434e21a750d3c868e068f81a440d46809a0d5486ab43470347c0d3806ea037881c041bbc08df4238218350c1c9e3d0f46065e8252a129c404a060d4307212e408e0869c434ea1a790d1c0d1f034881a8c0d5406d83f9104a5457721bc50de686f4434701a440d2406a30354034f808e084b6290104004252a2bb9183c9fce426a0135409ac07aa0202010203fc086f1437921bcd0de8868e068f81a440d2406a3035501b240db00709038581c480d320d7f035401b741a7c08df423827fcd094e047e290104a54577219c1095a947602618130812fe066b0bf12169c0af605b342cb0115d3daa0513433ca1968345412950ce0860d494184c3d0d1c069c046fa130c095a86ab4a6ca347c0d0e0689034d81b080a461196094a86704fbfa12b019dc118e290906a1036b01aa00dba7e8a1ffc077e03dc07ef43fc4182d0b0086810bfb05d3031e818ec17bc1f8303c901fa40fe41484437b237b91bde9eef43470347c0d2206a0035301b540db606f1035201b640d58070d030727e20080084a5457727e51094e05fb04b784cd5093a854e0248a1008084e059d0b6704004252a2bb9095a84c1049f21275153e04844201010640b4e16ce094a8670494192c583e3a11103d141fb80fea90e148fe14848200212950ce093464a4221bd91bdc8def437ca49f80d1c0d1f034881a500d3806ea037881bec0e020dde06ff81ab00d2604704faca129c098604610231018350c18840c42f6878f428b205fd432f219c832a412950ce084ad425c811480c189e8c0301a19790ce4193615dc84ca0265813303e521f340fa321e8108881f16094a9f3f03df01f0c0eda078309721f2b8f9e07ced08883bfe08881da23e648def434881ab00888079a079f122f83d1a11103ca410013e5693534a4221014081210dd0f3907c147bf9484831f018f018fc0fee03bb03d7c0f1673da28fa10060baa7c660bf07afa08d6607e0e2a07143e2f093e499a81304256c16a00b3c2dba290610060b5016ea0aac1f1e094684a4424a01258a6e41d8d0ec88765438a81c640e380724038c01cb0080284a64251a12910910048625a91353022287c18200a1299183e859102c901dd40f1407ec43f6a1f010b72853302ec041d90e8a845c237b06f646f7a1a380d2206f1035613ad860f218ac9a3c1001183c84d4026b0101089841224090e4c9e0c961a0a080084a5460f21028081608ef023c01855093c93870ded064b28a513f5236307214391a1c540e32071403ab039bca3341c34f0ec19c10ce4064a09d98cbf82f8879e83fc217c83d1417c03fc41c050e08868e034901bd0987c30790ce09e260306a4c3d0d1c06db0380816d90b6a8cbe42cc031780d0e5f960c1c93a10378a1bc90de68cbf465f21a381a3e0691037201bd80e1606d6037301b740bb20400460f219c121d81e80030aa19440cf2864a033f01775177c84190b3704004252a2278096c040c4212049d8252a19c10d0e04c30c07068e036d81c040b6a85b6465f231780b30778e183c8620061f85dd8200212950ce09e694339033fc0bf80cbf438121c0d27988d1f0348813040d4206a8036e812750b6c8419090904004252a79650e028703434701a440d4612dc435401b74094e096f02daa1275084e1246094a8670465f277b80d0e06794385a1c310d1c0d1f0375037780bfa84a70c07067c430ea45a03b2416d90c4032fe0e16620618bc16d615dc8670438584d9d15bc19e60bc2859e0f1b04a54338212e40b8277c20ce08672335904a5495892b48252a19c10c1c860d42fc017e425b8868e034e01c0411be8cbe426181a1c29b212b60de286f3437a21a380d220692037b01b740e0843ba0ce0860e495b060d8380a1c112742868e0349017e00bf206f4261704004252a49f83c0812214385a1c351c3c868e034881a500d380690035712738200212950e028705434701a500d1a06aa24ff10850b6b0c1e4338232fd197c8651062f019e50b6a8cff036ea47d8307433fc2fec10d499c430790ce08cbf465f24eb00c941de34328831780cf2954d29210c1e4338218552fca86f6434393858287051884ff9d228a27853d8338260a43a8a98220347072e808e09acf065fa32f90c90064a02e085f950d0e18320b54046820c3105f08eb06480325121b8200230790e028703434701a440d1a06f6035c81b74315a05034d7e0185509e8063202062165c82442d783a92844e020021295183c853202228175c08b61d710ec7032fd0e0287024381a1a381a3e0691034681aa80d7806c106df81bd80dc606b90285816f00b8885c542fd812b53ab00615431201668290e1032183c86480eb4a1c2d0e18870d438721a381a3e06910349035bc0daa06e2038081b081bde06be0370832f90c2a850b02de0317c0ca21d580a4f04d3c0b38170e094c873d439f21c540e2e072803911d2b8a2a0cbf8338219c50c8c064a028ca19e50b0a05690342019f10ec68765438a81c700e42072403961051825322bb912fc04b4439421c540e4204754230011ac0f4e865202b70525865fa51282e2419640a64044502eb9d3d8200212950d1a06aa096b8608808e09d2411bf0476439121c5c0e7c0ebe028c248fd0ad2327e094c85bb483b21d150e8e845b038a81c640e500723025a211a823ac1001094a93f80a28211c128b2045223fd05be02f8873bd18fc063e031e060f90b3c07930e7e873c9094a8aee460f219c10f580f5e03da018550dec8def434701a440da006e8037501bc40d58070d05ef818390c1a9cf102fea12b50d0204c40b010c1e4e7921eb01ebc07b4030aa4b8c917c30790fd61090497186158e18983e8a03217f0de0c67610ffa1bd942cf06fd039be878907af1c3182b40121ce70419c10cf2864d4385a1a3837dc2ff825f41005183e9cc14264848bd0d54868e06b781bc40e020cbf43230719d10bc1cc90e18a136009b4053238d71bb6430284b4823684c88200a129908f4047b023e072840a64045d2ee5040142532722908f4047b023e01114e5941c050e06868e034881a340d7205044bbe05038e50812890e4a8727438b81c680ea4074803ae8178d0bb00c1f432c82dbd0b76863503128643860fa16240b14058502aa812810e4a8727438b81c680e7c075203b001d200bc285e342ff019a50c4a06280327016ed0b8c147638c4868e06b781bc40e020cbf43230719d10bc1c71386318320a3b067143b181d98a0c410050b0e058c0a2d21ca10e548715038c81cf40e3070562218516a08028c1f426c013680a6404d1022e846c50a34934a0e450c1e4d6781411358a062133cb0401460fa1aa80e161c31426c0136409b404a5425322bb90ce08532026881174088a11b14e08a1c850e44872348b3a1a100e2a0717038c825f80aec0679473f01cf80e4c04ad42b1814690a30864602c2832fd094687044249813180d2407a9429381b4c0f4e856b0b010445385f157838070c1f432c814c809a2045d02ec046c50e4287224391a1c540e2e0719038a01ca00e7c072603a381d7025888b6f42dda16140c6a18b70c8705a83063081f422f051d82d4017545b7c19c50a6411b14dfda1c85193c6fd6094a8aee438224f4d0d2406d3037a06ee02c04129515dc86d2037601bcc0b00860c425d05fd8338a14c8236299384390a17f80e2a50ce094a8c1e4338215600ab4078603d603ef8095206740c67850ed0da086d14a4c21a381a3e06f60a34230fc0a6404d1022e854180fae848a02aa97728d9306e8d0fe41bae065fa32f90ff084380c1e862b50d1a8d1e434821a381a3e06910368037780d58070d03f4819c1245e1b8a0338219e5094a8aee433821a200d0e058049eaa12e83064122481941005094c8714039403978103e94de09690494237b07014381a1a380d22068d0374862b45efc1f61091412920e4893da0e4d0400460f219c1363c1b87458f02c7c1f7c061103f5a41210db686dc436ea1a381a3e0691035501bb80df806f30381848bc197e864d4339033fc34c455e2183c8670495586d98197e8cbe4db9a1840359e8c5f03470140d0d5406ee035c2347c0df8064d433a048bcd8643079358a19e54310814111ade86b843470347c0d5406eb0d7aa1fa4917c2bb90e028703438221a380d220692034681aa80d7206dd0369814110a069b5242650132c21209a150d7e164c8200250ec36801b070b2621ec009c004e10299013440fb0840c42aa813c009e407dc49c681758b97c1001183c862a0319013d009e604f10206226fc083410480c1381ec00fb887d84268811740aa6048a025221c910e4a8715038b81d580e7c698608008c1e442f06c7835ca87ac07af06c643d841001183c878603c481e3125561b07430806b28359e868e034681bb836188703434881ae40dba682a183c8670465fa32f935ae68ae183c9ac50cf2a629c35f80cbf4d7aa1884245e85044c0706aa8380a1c0d0d1c0691034681ae40dba67e2094a8aee460f219c1197e8cbe43108604d0a088687034401ae50c18869102fea1b48a48c1001183c9ad8458f02c7c1f7c061303f5a41210db6868e0355048bcb8744aacd60c33fc0ca20c5f03062140d0d7286910cba9578860f235bc0e020503462f8cbe860f248bd271686aa462f981b8577219c10ce40674355704014577219c10a64045d021d821fc103e8714438c21c6d0e2a0719038e01cc80e7a073b03ac869290ce406740d3b06a3c197e8701438121c0d0d1c0d1f034881a340d5406b5036181b380dc806f6038581a841abe06b3037301ae40dba06e90917814110a06958f457797a08577230790ce086470340033fc0c2a86f646f7237bd0df2868e068f81a440d280d5e06b781b401b3c06ac0349814110a06922f0bc285808577230790ce0862a0d30832fd197c8680067f8317c0a068d6f435ca1a380d2206aa037701b48245e05804cba860c820023079183e87014381a1a380d22068d035c81b740a088503426e018c809e8040c44df81068209007d842b2818750c9c147608008c1e4d11868d10e028703434701a440d1a06b9036e814110a069a360cf2a18c809e8040c420d041203fc430790c205c3a183c8670465fa32f9345686100c09a33b80d1058a60ce094980cf2a193528760651037da553433cc2bb9183c84ca02658681433ca9a15065fa32f90c9a8c5f037e2140d1a3e1ae208008c1e4380a1c0d0d1c0691034681aa80d7206dd0848250a10a068632027a062b8824430790c20061e0cfb21c050e06868e034881a340d5406b9036e84241285099df0a0704a5460f219c1197e8cbe43230188424ae85044287235bd0a3c068e0355037f8095a8cee0ca90c1e430aa59300dec8cbf4347182082002307909c20624090b040c838c81c8c87e41295183e86704cdd217d40bec07b403f7019cc0c1492ab4c30866e110bc07f5430f014c809a205d808d8a16780e428723438a81c640eac0747030ea16ed0c6a2dbe316a07f2336906f24a4b06f4868f81bf0326c19c132cc8672033a065d0335807f842cf19a08252a2bb90ce08cff0340832fd0e0893cc434901b4c0de815010b0104004577230790ce0860e49d081bc50de686f54955a32fd197c868e034881a5010bc06800323819400d1a06f6035c81b500b00861542b5018a818be06520a4f01031107e07b903c981f550a6404d108d8a64c508d6072142a981c54c0b44864252c2bb90ce084ca0917a4f300d5486ab465fa1a381a3e0cff0378837780c06182a15dc86704c71065550996138b4917a1aa90d5c868e034a01ba80de20e1e02fe819e50d0e182a094a8aee460f219c13258868e06b781b400dd406f1037d81c040c1c860d465fa32f90bfa864d4343812e80c200621033ca16010a02870c42908347c1bfe19520a6404d1022e81760236285c949fd07228299013440bb0182f42d618318252a2bb90ce0869a035181aa80d6006b5036181b240dec070b033ca64413102060d437921bd10dea8d1f034901a500dd60704036a017f5197c84ba257504004252a2bb9183c8670430724e840de486f3437aa4aad30520cbf465f2347c0d220694034381a140d100653032881b1c0d9a0697035c81b500c2a85804310830fc290e0501421d2119009ec84120c73a129c157e0534293704a54256a1591098a85400a7504a54577219c10ab0055903c301eb0095207e142cf0633c0b0086d1436a2347c0d2806eb037a817f43074307d09920532022e811140bb011b14390a1c890e468715038b81c640e280728039f01c980e8e12c442dda2dbd0b0a063508cf219380c4e147630ec18610c4ca1fa4c2fc12280948976e21f9041a081914aa08010c1e435c81b5c0dba185028510c1e437521bad0dda868e068f81a480d1a06b8038101bf828508cbf4310864d8252a19c10c1c860d4c47212a40ce8143b42fea1b451a3e1bae094a8aee4338261e10d1c070b0c40a19c819fe06810999232fd09884616094a8aee4338219e525b886870344812e8230a32fa183c98490ce10400460f219c1163c0b1f07df018440b6486db436e21b750d1c0d1f034881aa80df806f30381848bc197e93f90c1d12ab421c183d860f248bd271686aa435621a380d220d6f036a81b6c0e02069006f7850a1197e8621030aa317c18bc149e02ce85b2820d05b686b781bec0e020cbf465f233fc0c9a86870310819e5262050a218fc1fe2080086f14955a1a38c15421fc238c307d306819c615dc854d0fbd0660033105e38c0b87288a7ba4c485b7c100508ba04450bb9241608ddc10cc8e341bc530324aae0fa48a5e0f9b06870ca905fd434706ea834e244cc94841bec326c175808ba11d210fe44f60de2183a0d1c0d6f0a07068e034692d7838a873d839a039f809fc14a6183c86210323814112ac2868e1adf0400460f219c119fe1803426a01ed80a0886794aa68d6f833825ff00a068d6f434701c2c1ffc19e6183c8c5f029085fd80a0897e01adf0c1e431083ff8bf2c10010d5486ab435621a381a3e0691035301a901b3c06900a2b0103108305db6183c92340ce106911bdf093e4a40860d8347037f832a41001183c8701438121c0d0e08868e068f81a440d24068d035181aa80d6a06bc036181b380dec070b03508357c0d6606c7036b01bac0e0e06a8035c81b740dd206f402822140d21c204d40bb581df82f4817570bc2a3ff8080084a5460f219c10cf2933242fe017e0098804c00306a5e7d0938841802422103109c049860934177847ff01e482f0a84004577230790ce08679493784cc90bf80cfe02fc033fc0adc056c029a854182f1486100312013d9085005b42dc50c1e430aa52a00c6405b417bf04004252a1831098804ad4a2b01031083004160977040042382237d082c533a094a860d4307213101ffc0792266505d802228129108ec944e0e4d049c42a084918577219c10cea0672034482b7c15bc056d0306218352e80175703bf030790a18174e030aa18c809e8171c2ea504004252a23bc08f0049c1dff04a54256a5c3d12de522e080084a5460f218400c4804f64203810a0084c04ad4824017e412de049c17bf04004252a307909341734030aa13d90c4804060203810a020905b92183c86100319013d00efc5c8e08029058023aa1c850e468715038c81ca00e4c04a348dd0125440fc12950a18171c0b87a12a02bde8bef17bf04004252a17b40b688664020d010310b3a88ef023c82dfc2340053909c716e4094b04004252a2bb9183c86704b60a156415de16d40b6ea1c050e0687044b2621a380d220692030901a340d5406ce035c81b740dd206f402822140d21c206210270818900c46040c4278013c8085010480b7121a2415be060c4306a12b50bf22f7e2ac2944942b8217e017be540e094a8670465fa32f90d1014c60a668542521c25b1a080084a5460f219c1163c0b1f03f7056e0197e8cbe434405318299a1509468f81c300cf28cff090c860c820022bb9183c86704ad3219d819dc06720b14a5a8d2094864c0380a1c090e06870443470347c0d220692037181ae40da6050442c021350143e126f458f016402e241001183c968a42c702c78163e077407df83f780f9695b80338232f90d0e15a80252a2bb90d5806d20379816010c18855e05f7017ecb36c129515dc8c1e4338259082c980cbe4343859a80a088d6f435ca1a380d2206aa037b01b480de6061542c0218310ed607ab03d701ecc0f4a855e025d02fb8095a897e026894b782002129515dc8c1e426a04aac0c2a860c437b237b91bde86f942fd81a381a3e0691034a035bc0d9806d0035881ab00d26050342c0212b528b0040c421281098262c1001183c87014381a1a380d2206f6035c8185509a81412094a8aee460f21920197e8701438121c0d0e08868e068f81a440d240dbf036681b8c0d7206d302de014110b00862402700171109701592080084a54577230792b7c15e6430904aac2c028701438121c0d0e08868e068f81a440d24068d0372049bc0d9a06e6035c81b740dd206d302822140d0b0084e10312013800c46040c42b2210a00974096e0824055e43074129515dc8c1e4338232fd197c86210343814110c1886b8435ca347c0d2206eb036901601097405da0bfb04a64250a1c910e4a8715038b81ca00e5c4846080084a54577230790ce095564a802135009aa04d7020401a380a08869a035181aa80d6006c9035c21ae51a3e0691037e01a780da4070302c0232fd197c864d434281a1c0ca6051102b08150c08e004ad423201240262c1001183c8b1e058f818442b6e95a80e070cbf4ad8814110d76869406df153e8577256a40b0085100326a1bf11a3e06dc2a7d06d2434881b74a9f41001183c86704aa6055c90ce606740abc21a440d2006a2035c81b740dca06e70374837bc0a08850342698563d163c0b1f2a7d04004577230790ce086154323813840c4804e00311832fd08188704421401a48209006d302c021a040ac613a142408512c5efc2bb90ce086d20381816010d0032fe183c86704aaa055ad0f5407b20309154f860f24aac21c215564ab0a1a381ade070102822188465fc30790ce086f60385819e5287694684369218840d2206b90a090c1e489a1500860f219c11f7c07ee0308819e52a00868e0e170400460f219c12a70152b458f02c7c1f7c07ee0a9e019e50e16868e036d84120088a1fae0c9405fa065fa5128a1fc1001183c8670426a01ea80f64050446b7a1ae50d1c0691038581c0ca85430790ce092ab08708544c0c2a8648065fa51a00e0287024381a1a381a3e069106df81c2c0dc606b902de019e50a0885fa031205c2833821bd91bde868e034881b400e02070d0a1d84cdc65fc37fc0d700702297b0400435081b1ca5d41295298c04c40c1b0aee46b781b400df60701028221601197e85100c9b040142532129109468489024381250092c4086080284a643ab21d610eb28715038c81c700e48072a038d8129109468494024b0536825a416789624124808d81322080291bf094d0485103f06aa48c606ab825321c850e468715038c81ca00e4c129d096904f008190425081906ee437821a380d240d6f038081c00a5ec1bc50de686f4434701a440d240dfe035c81c100a068cbe42908654829c214e50830120a087604014253221fc103e8714438c21c540e32072d0395012d1090e527e08665092291a16da0800841a09c70d1f1a3d068e03770603868f83778301c10010826138a08b612fa080085034209850182a1a151109e4247e0da286d3468f81a480df8070403268cbf825d0580836d81bc40b648b7e0c1d042608190491093904c8424c081f8217081f88fa840082cb840c824b081f89fe0c1e843f810ec40fc47d835441275127e854e09230440021e081f825a2505833e410050882043d103f0aee42a71473836e85b282002129515dc8c1e426a8135c0f5407b20256a15b0123c150a2876920823270401460fa297c0a14850944f7827b89ac41ca025a42fbc92c410050886087e103f12c0094d045008e104de04df85648279013c02b8451282e2c43989af44cd8577415b02c044b5c46fc4ac83a0c1c64391c1d250e381ce60bb21782240c1c0a0ce08701438121a381a3e070b038801a0833cc15182a8c198c30ac1001183c8b1e02c805c28252a2bb90ce0855802ac8580820021709082e17160ec619f2080084a54224011242e2c11542e2c1d4c2f5c11a4238c129508a804b62301040042822140508440438081912e5028224c2809c0159225ca1412080284a6423d011ec09441e0208a614520d1819f2088c1ec20eca871c0e59072349f121c6413de4a9a248a045b08e3097e09690717072f84c8837885018307448203e3c4bcc25ca4aae183c8670437d81c040cbc8c3e27f30c1f430ea4db127c81d5a0c7a063b0c2b07171d3d0cff0c9b120848e092d789e487368391a4f8926e68719027d12a6860fa1ca10e5493ba438a81c640e6c075802852142509ca442208ba4d520e2a09ee22390c1f4390a1c8d0e2a071903ab039bc27ac18760e2a0719039401c8c9df4139428541ba80de24f360e048704468f81a480dd606f402fe860c8380a4e850d1c4cca0e2a1d0a097c8725438b872e82532117408b607f903f184b4892291b182ec047683fa21fd80fc4124521f90401439421ca90e2a0719039b01c609acc19c10e0293a14347017e80e1619e6245e18360c904e3215dc8670429582bfc0c1a8687032a219e51bfe8d1f0e190701438221a380d2406aa037a048bc307417ec96e417e80c94060e48fc065c8253219c508d605d7023b2161c0a30855d0a1d046b0fa5063d197f0aee457f848bd270c32fa0d1c1a9a23641aaa2330183608b612d20fe885d7173d0400460f21c050e06868e034881a340dec06dd0206218550864063b02d305b58200a1c850e468715038c81c501cde4d66183e915d030ea142922361d5a0ce086bc036081c2c0a1606794329852382de21a386dfc14290a1289ef22bb04460fd904460ff1123d103f081f4274061d8223078c82d0881f892284718223011103cf415580aa41e66094a867042fd017ec974c27b840fc1c5c39f4146d0b0214a20c581a2a08008c1e431d818f40c2a86f6437ca1a380d28069c03498237911be84110218040c8325067982b105138252a183912de24fe094a8670435501c2c249e12b60cb2074503ad12b988d984a382cf05bb82cf0b6f8200a12990e8a8748438a81c680e28072803938442c40fc1a350d208693434701a440d280701038681be4910c16ed09488748438d07278918869082f704a0c0c1c85f8096e060d8577230790ce085500937a1a381ade06d00380814110a068cbf465f2188418be064b0288018550b008def434412b883a2a439040fc17b8968c10050e8a8747438a81c640e2807280391841d040fc12b50cf286ae434a0e1e88d104008256a40186f7c19480ca6061543238679853f853582f904a48252a19c10d54070b094004ad82002217c086810322214207e0e9c910c248b04a5433821a350d20868e034881bc40d58070d0941818390c1a9281095b04a642f982dbd257c84ce04cf84b48200a128d0948842d237706880b0106430b7706910386867982fc01a1c33cc12b508fc24fe0e2e1c96080085ee049fa24f911fe048e081906f1434701bd824104a5e0d221aa21cde142620de490a0de286f4434701a480dec070b03821221824304a4849f21304306c10050884043e103f0c1e4379a1bd10d220692035c81c10944c30790d3c8d3f434881a500d7207050281a1411197e8cbe462f8188430ac17b80bf2183a0bf006020cf30d3f24e704004252a1bd91bde86f9434701a440d28069c035601a4c11be8470444f811448ff41001183c868d037b01c2c24428703434881ae40a088503426f026f8081884f40c2b06f1437a21a380d2406f6038581c10241048860bdc183a08ba0532028d2146d0aca13ba0c0a132208d005aa173d05fc0cf304a5425322bb908c0046a0293212d10adc04b5095b04a644cf0134025a4100520b01084103f051c42c3051a8272050a865fa32f90c92064b060f219c10ca40653030aa19e51bde86910e1b05fa0c1d04a5457721328099612b6095a86aa435621ab90d1c0691034a01c041bde0e1e060f219c1197e8cbe43248192c0c2a86510cf304c40c07068e06b7850482141048857722af809ba12100b0104be096906d0436921a380d2206f6035c84820280c2f7c307430790c7846f21a3e1b8e0de286f243470347c1b7e06e302de05c58256a11842064466037b4159825f412f42f0c168041f41c110d241bd20d221bce0a0284220a0905680a3705330a150401460fa182023ac87244392a1c540e2e071403ab01c740e82075203aa8207d0c3a86270313018940fb68488081a820f914fc845802b3818002f241005094684a448e80207d09101f6e094c8718438c81ca80fbc87db42498121825a410052046129a0d1a10320946842e439221c5438f41be50d281a4e090c04882043110c0969063e0c2b0489103f04a64251a129109260485096907240947116a0d7104940969068e0e0305d8022e847682eb811ac23ac100115dc84cc02c021b410da4868e034881a340d7205034218810d82064193022d6412a183e8659030ea190d0eac87150eb5068e0de304e702730187509f4207e0da68cbf43490704840fa116025a41bd91bdc868e068f81bc41bbc06030c1b0432021b840c8382216010d241b4e09688469222904e20a6f101e0eb111691bbd0c1f430ea45188bcc1c54390c1299183e861d48aea1d5d0eb08467038b81c6408e28e7f03950116c0a2e4446223014561a3e35fe1a3e37ba0e321d62094c8721439121c540e2e0728039f012d10ad014620c0c132208028c1f427201394103e861d438da1c703acc1005094c8507439b239bd0e2a0719038a01c780e500e7e0391844f4103e846722890721438a87568238a11d52274845b025a212480b9410ba08b2046b08e305680a3b04a64238a14a508b605740969072308ed0615434706f68346a1a3834b414490a26864c08ad110e0200a12990e6c8e6f439c21c540e32071a038a01ca00e460727040fa128d0948841c222d07360a1307150e6d0513465fa35fd1a3e1c0a090a438e0c661876094c8728073f012d10ae8149e0e2a39fa0e6c9046438a87288251a124825a4193432e413e830ec307d0c8206400c3b0400460f216d90b6a90fb062f010310b3218560bac40a6183c868d4349a1a380d2806db038081be40b6a8cbe465fa31780c40185621d832fa0e0232fa183c85b642daa166018bc18560c3c185613dc14260e4287150e2904b4426304718252a19c10bea05f60c190400457723079088804450807214b4211a10b3020621a351a3c86904349a1a381a3e0691034a01ac81ade06db038081b640d5806f90848242500ba60c7e065f232fd2174861003100169c82442bb9183c8615462f814090a068a9e09c70400460f21110088a100e4846810310d1a86904349a1a380d220694036a81b6c0e0206ac037c842410ba60c7e065f232fd20940649084a0185518bc104842daa17b42cec12950ce08cef033c04ad8252a1fd40fc212b608008c1e458f02c7c1f7c07eb4802a41210d1c1b6e08029079025221c990e4e8719038d01c8c0e900476420e85bb8200a1070083c0476482f85bb8253211d908ea845c023304b48200a4190094687264393a1c640e34072303a4011d5085816ea0802842b0216811d50b748723438c87478200a1c840e480475421584a3838a21c610e2a0719039081c900e5404a342522129908ec8475425e0131825a417480c9832fe0ba60c7e0b6904014253239bd0e708719038d01c8c0e4e04a34252210ac09240471425e04b48283a1c9d0e341ce208b4048802522307d0e488725438a81c5c0eac071d030ea168c41f41005094c8475423b211a008d4045a022e0207d09688718438c872a860fa1c850e468715038c81d581cde050a4283a18d80c821876080284a642250112c238c1001094a87be07bf81f0c081884ad434821a4435641001094a868d0355010310fdc12b6

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 12816 16911 == pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 12816 16911 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 47 (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 2 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 2 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 27 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 33 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 36 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124)) (b39 : f 39 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b106 : f 106 = true) (b107 : f 107 = true) (b117 : f 117 = false) (b124 : f 124 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [78, 86, 97, 106, 113, 120, 128, 145, 193, 207, 213, 215, 234, 248] := by
    by_contra hno
    have : (pos 39 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 60 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 103 ||| neg 106 ||| neg 107 ||| pos 117 ||| pos 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
  · rw [show 215/2=107 by decide, show 215%2=1 by decide] at ek; simp [b107] at ek
  · rw [show 234/2=117 by decide, show 234%2=0 by decide] at ek; simp [b117] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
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
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b117 : CertH5.Sinz.extAssign p w 117 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (117 : Nat) = CertH5.slot 52 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, false, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b124 : CertH5.Sinz.extAssign p w 124 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, false, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b39 b43 b48 b53 b56 b60 b64 b72 b96 b103 b106 b107 b117 b124
