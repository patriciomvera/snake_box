import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 469803011) (leaf 738238467)) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 9866141827) (.fork (leaf 10939883651) (leaf 13087367299)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 20341569134595) (leaf 11545744547843)))))) (.fork (.fork (.fork (.fork (leaf 20341837570051) (leaf 20342374440963)) (.fork (leaf 37934560485379) (.fork (leaf 78582687194285503361908741) (leaf 1105927)))) (.fork (.fork (leaf 12644987756547) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109412615250051)) (.fork (leaf 1122313) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 22541666164741) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40134926082057) (leaf 84122371432583)) (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 92919001325703)))) (.fork (.fork (leaf 110511187370119) (leaf 110512261111943)) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))) (.fork (.fork (.fork (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)) (.fork (leaf 118482109776551452888604806) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 23641312026627) (leaf 85221748859011)) (.fork (leaf 1155085) (.fork (leaf 42333143932933) (leaf 42334217674757))))) (.fork (.fork (.fork (leaf 42334217805837) (leaf 80999653353768227677749252)) (.fork (leaf 95118293082253) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388)))) (.fork (.fork (leaf 119691183188135269071143044) (leaf 1171471)) (.fork (leaf 43432789794823) (.fork (leaf 43433863536647) (leaf 43433863667727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 81604190059559036492267526) (leaf 87420906365063)) (.fork (leaf 96216999387271) (leaf 113809185431687))) (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113810124955783))))) (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 79724190736521)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 114908697043081) (leaf 120900256599719085723451528)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389)))) (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 29139004465157))))) (.fork (.fork (.fork (leaf 46732801187861) (leaf 46732801122309)) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 117108525703317)))) (.fork (.fork (leaf 117110136316053) (leaf 117110136348821)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (leaf 47830433718279))) (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118208171532423)))) (.fork (.fork (leaf 118209782210711) (leaf 1253401)) (.fork (leaf 13745439023113) (.fork (leaf 48929945346069) (leaf 48930482233367)))))) (.fork (.fork (.fork (.fork (leaf 48930482233365) (leaf 48929945329673)) (.fork (leaf 48930482233353) (.fork (leaf 84626873552489231146975240) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760)) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094446217) (leaf 119309428007049))))) (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 2080612379)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 6107144219))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (leaf 3959644179))) (.fork (.fork (leaf 6107127827) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 12550643867))))) (.fork (.fork (.fork (leaf 10671579283) (leaf 12550660251)) (.fork (leaf 14698143899) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 85837127663781805736230924)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))) (.fork (.fork (leaf 52228882915351) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 1318945) (leaf 35736342749209)))) (.fork (.fork (leaf 35736342732825) (leaf 106113677910161)) (.fork (leaf 123708011454623) (.fork (leaf 106113677861009) (leaf 123708011454617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 29140078338053) (.fork (leaf 55528894341157) (leaf 55528357404677)))))) (.fork (.fork (.fork (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860)) (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 125905692598437)))) (.fork (.fork (leaf 125906229469349) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100616656707719) (leaf 127005875314855)) (.fork (leaf 127004935774343) (leaf 127550160255335989672951942))) (.fork (.fork (leaf 127550160291368085226799238) (leaf 1384489)) (.fork (leaf 26940786647049) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))))) (.fork (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898341) (.fork (leaf 24741897609229) (leaf 59926403964965)))) (.fork (.fork (leaf 33538124849165) (leaf 59927477723173)) (.fork (leaf 90671650296583557193433100) (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238057828838834188)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460010125) (leaf 130304812884133)))) (.fork (.fork (leaf 130303739076749) (leaf 130304812884109)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 34637770743847) (leaf 61027123585067)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 91277957943849737030778894))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458746027)) (.fork (leaf 131403384938639) (.fork (leaf 129968307114532419996565670) (leaf 1450033)))) (.fork (.fork (leaf 35737416622125) (leaf 35737416622121)) (.fork (leaf 35737416605737) (.fork (leaf 91882494582086001678942224) (leaf 132504104607919)))))) (.fork (.fork (.fork (.fork (leaf 106114751766673) (leaf 132504104607917)) (.fork (leaf 106114751733905) (.fork (leaf 132504104607913) (leaf 132504104607889)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))))) (.fork (.fork (.fork (leaf 64324987412517) (leaf 64324987297813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))) (.fork (.fork (leaf 93091568025198314593222676) (leaf 103915996881045)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (.fork (leaf 30239992635415) (leaf 65424633258023)) (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))))) (.fork (.fork (.fork (leaf 93696104730989123407855638) (leaf 93696104730989123407757334)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))) (.fork (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)) (.fork (leaf 1515577) (.fork (leaf 35737953558569) (leaf 35737953558553)))))) (.fork (.fork (.fork (.fork (leaf 66524816023607) (leaf 35737953542185)) (.fork (leaf 66524816023605) (.fork (leaf 35737953443865) (leaf 66524816023593)))) (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288719513) (leaf 106115288703145))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 106115288604825)) (.fork (leaf 136902151184537) (.fork (leaf 132990990575935767857922200) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (leaf 68723839311925))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 139101174472877)) (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079)))))) (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372703)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 8657575997))))) (.fork (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 17248559293)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953526449) (leaf 12953526433)) (.fork (leaf 17248559289) (leaf 12953460897))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 97926681115941660810297348)))))) (.fork (.fork (.fork (.fork (leaf 125908377215173) (leaf 136617030250594996665729156)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821735768159698950) (leaf 118210990497927)) (.fork (leaf 127008023109831) (.fork (leaf 137221566956385805480247430) (leaf 1646665)))) (.fork (.fork (leaf 40136939708425) (leaf 57729259986953)) (.fork (leaf 57729796874309) (.fork (leaf 48933166948361) (leaf 57729259970569))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 110514274869385) (.fork (leaf 119310502125705) (leaf 137826103698209809360273604))))) (.fork (.fork (.fork (leaf 137825513366366805143617672) (leaf 137826103698209809360273544)) (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))) (.fork (.fork (leaf 1679437) (leaf 44535388921925)) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59928820162629)))))) (.fork (.fork (.fork (.fork (leaf 44535388872717) (leaf 51132727140365)) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))))) (.fork (.fork (.fork (leaf 61028197556295) (leaf 43435743043599)) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 131406606491791))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 44535523156041) (leaf 101553901350691461298454544))) (.fork (.fork (leaf 132506252353743) (leaf 123709085573265)) (.fork (leaf 132505178595473) (.fork (leaf 132506252353737) (leaf 123709085524113))))) (.fork (.fork (.fork (leaf 132505178546321) (leaf 132506252353681)) (.fork (leaf 102158438020455122562727954) (.fork (leaf 102158438020456222074355730) (leaf 1744981)))) (.fork (.fork (leaf 64327672045589) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)))))) (.fork (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 117112149942421) (.fork (leaf 134704470319253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 103367511432038939215151174) (leaf 103367511405016791359471638)) (.fork (leaf 135804653068499) (.fork (leaf 122609976631447) (leaf 142057860602721072089546950)))) (.fork (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426882121) (leaf 66526426865737)) (.fork (leaf 66526426865689) (leaf 66526426767385))) (.fork (.fork (leaf 103971162662587912732344344) (leaf 123709622509781)) (.fork (leaf 119311441764553) (.fork (leaf 119311441764505) (leaf 123709622509769))))) (.fork (.fork (.fork (leaf 123709622509721) (leaf 119311441666201)) (.fork (leaf 123709622493385) (.fork (leaf 123709622493337) (leaf 123709622395033)))) (.fork (.fork (leaf 1794139) (leaf 67626206978075)) (.fork (leaf 67626341195803) (.fork (leaf 67626072629275) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103053717661))))) (.fork (.fork (.fork (leaf 143871470702081848601313436) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)))) (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699579551)) (.fork (leaf 123710025212113) (leaf 145080544100153216969932960))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (leaf 6913024067)) (.fork (leaf 6913024035) (.fork (leaf 7718330435) (leaf 7718330403)))))) (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549)))) (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852))))))) (.fork (.fork (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365639))))) (.fork (.fork (.fork (leaf 61029808365607) (leaf 65427854876743)) (.fork (leaf 65427854876711) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411)))))) (.fork (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 1908841) (leaf 66527500755017)) (.fork (leaf 66527500754985) (.fork (leaf 57731273269289) (leaf 66527500738633))))) (.fork (.fork (.fork (leaf 66527500738601) (leaf 57731139051561)) (.fork (leaf 66527500509225) (.fork (leaf 132506789404873) (leaf 132506789404841)))) (.fork (.fork (leaf 128108608430249) (leaf 132506789388489)) (.fork (leaf 132506789388457) (.fork (leaf 136904835899561) (leaf 128108474212521))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132506789159081) (leaf 147498100627510491568734376)) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 1941613))))) (.fork (.fork (.fork (leaf 68726792429645) (leaf 59930162339885)) (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621)))) (.fork (.fork (leaf 132507057823917) (leaf 139104396091565)) (.fork (leaf 148707174039094307952623788) (.fork (leaf 1957999) (leaf 69826438291535)))))) (.fork (.fork (.fork (.fork (leaf 61029808201775) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (.fork (leaf 110621361578709332567834670) (leaf 140203907735783)))) (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423))))) (.fork (.fork (.fork (leaf 149311710744885116767158446) (leaf 132507192107241)) (.fork (leaf 132507192107217) (.fork (leaf 132507192074449) (leaf 132507191877809)))) (.fork (.fork (leaf 132507057856721) (leaf 141303419314385)) (.fork (leaf 149916247450678124873580720) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (leaf 68727329300533)) (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104664461525) (leaf 139104664330421)))))) (.fork (.fork (.fork (.fork (leaf 134705544077493) (leaf 2023543)) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279127) (leaf 66528440279095)) (.fork (leaf 66528440148023) (.fork (leaf 113039213249465437307715638) (leaf 140204310323415))))) (.fork (.fork (.fork (leaf 140204310192311) (leaf 135805189939383)) (.fork (leaf 151729562424653919393988790) (.fork (leaf 2039929) (leaf 66528440393817)))) (.fork (.fork (leaf 66528440295513) (leaf 66528306077785)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775456441) (leaf 122))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615723) (leaf 8389615707))))) (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8255332459) (.fork (leaf 8255332443) (leaf 8255332411)))) (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 8255135803) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))))) (.fork (.fork (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607261) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067180253))))) (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 70927023825015)))) (.fork (.fork (leaf 70927023825007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 115457138711701987074490430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578824415)) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 70927023808577)) (.fork (leaf 70926889590849) (.fork (leaf 141304358904001) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224686273) (leaf 141304224555201)) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))))) (.fork (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227333) (leaf 4243717)))) (.fork (.fork (leaf 4309253) (leaf 4210951)) (.fork (leaf 4227341) (.fork (leaf 4210959) (leaf 4227349))))) (.fork (.fork (.fork (leaf 4243733) (leaf 4210967)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (leaf 4210975))) (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4358437) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4358439) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4243755) (.fork (leaf 4292907) (leaf 4227373)))))) (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4309293)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143)))) (.fork (.fork (leaf 4292911) (leaf 4227377)) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))) (.fork (.fork (.fork (leaf 4243765) (leaf 4325685)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227389) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4243781) (leaf 4211015))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260167) (leaf 4342087)) (.fork (leaf 4227401) (leaf 4260169))) (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4227405))))) (.fork (.fork (.fork (leaf 4243789) (leaf 4342093)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4292945)))) (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4325725) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4276581) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4227437) (leaf 4243821)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4211055) (leaf 4227445)) (.fork (leaf 4243829) (leaf 4211063))) (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453)))) (.fork (.fork (leaf 4243837) (leaf 4292989)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))))) (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4424073) (leaf 4473225))))) (.fork (.fork (.fork (leaf 4505993) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))) (.fork (.fork (leaf 4424081) (leaf 4456849)) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4538769))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (leaf 4440477)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719))))) (.fork (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177)))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))))) (.fork (.fork (.fork (.fork (leaf 4407727) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4473273))))) (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (.fork (leaf 4456897) (leaf 4489665)))) (.fork (.fork (leaf 4555201) (leaf 4424133)) (.fork (leaf 4440517) (.fork (leaf 4407751) (leaf 4456903)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4538825))) (.fork (.fork (leaf 4407755) (leaf 4407759)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4407767))))) (.fork (.fork (.fork (leaf 4456919) (leaf 4424157)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4407791)))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4555249) (leaf 4456951)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4522491) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 9663807499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11274616843) (leaf 11275427880))))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214951990)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13825564750) (.fork (leaf 1138779) (leaf 15033171979)))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875))))) (.fork (.fork (.fork (leaf 16107266160) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (leaf 98965710602256))) (.fork (.fork (leaf 100065222246416) (leaf 9664159760)) (.fork (leaf 12550537232) (.fork (leaf 9664225296) (leaf 13087408144))))) (.fork (.fork (.fork (leaf 109960827043856) (leaf 113259361976336)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))))) (.fork (.fork (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))) (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543085075) (.fork (leaf 12080021523) (leaf 12080799796))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (leaf 1204291)) (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13825064979) (leaf 13825630286)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 131951596797976)))) (.fork (.fork (leaf 10201489432) (leaf 16308699160)) (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11544059948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080930868)) (.fork (leaf 12215148598) (leaf 483363))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13825064995)) (.fork (leaf 13825761358) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 94569274638376)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176))))) (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 113260972589096) (leaf 11275034664)) (.fork (leaf 14698217512) (.fork (leaf 123156577386536) (leaf 11275165736))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (leaf 16308830248))) (.fork (.fork (leaf 100067101294636) (leaf 11543207980)) (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 131952938975276) (.fork (leaf 11543666732) (leaf 11677425710)))) (.fork (.fork (leaf 13087653934) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 131953073193006) (leaf 11677884462)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 131953475846196)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12550848566)))) (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 113261912113206) (.fork (leaf 14698332214) (leaf 123157516910646)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (leaf 548923))) (.fork (.fork (leaf 1597499) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13825065019) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1925307) (leaf 16107044923)) (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715)))))) (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13825065027)))) (.fork (.fork (leaf 13826023502) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 876611) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990851) (leaf 13422518344)) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 15772221512)))) (.fork (.fork (leaf 131954818023496) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 13825171534) (leaf 14698528846))))) (.fork (.fork (.fork (leaf 123159127523406) (leaf 13825302606)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))) (.fork (.fork (leaf 15033172059) (leaf 15034179680)) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16107069552)) (.fork (leaf 16309420144) (.fork (leaf 113) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe48e442a18151021a4b26d640ca131473fc35ee47ff123910a86054408692c9b5903284c51cff11550ef35224c878cc3cb22a8122d50a1c054102a112065167e48d824524370a449013140a3248cc03fc0399c0eca078e03e481f600fd841590ef50ffe0f7927b98917c988e62aa01ff41cde076903c881f340fb807fa23e10ef787ff922480e780e7e03a283a381d3c0e3f20ac873e87ff03ffc91244894245181cf01cfc0745074701d281d2e874e474f038fc9074486442d4461d9ff4c869a4491224c9128489b21b8320e88aa8486a90c9483324491224c912804c52448a1516419519543b3521a078f51ed03fcd21d98aa8058803fc0399c0eca078e03e481f600fd80fc663fda10b89066487b144e121f11bac86d40372011a08acd20cc87c41b491b4c0e37080902d3a40cc3ff80ffa0e6f03b481e440f9a07dc03f883fbd311cc86442d448409e1582d59e1943ff81ffe079262aa0e7f87ff03ffc9066481942a1015102024866a21e321c691c6e87fd073781da40f22079203e681f380fb807f103f901fe81fec074e46cf83698311c86e2037481b489080846d0830823d98f5a465f0f430ffe077baffa50a2805a30262c15987ff920cc0a8a0543025010f190e9b20ca8f821f661ffc0fff2413b1ed00940093f0f7301cf01cfc0745074747b087ff81fe00ff20e6703b281e380f9207d803f603a5d86e0c05b449f013163fdc3ff81ffe47f103fb03fb81fde87f803fc8399c0e68076503b301e381e3c07c903ec01f640fd80e97593690dc180b6c3c64262816180fd0c7f823fda10b88cb243760ef4851402d1c1598287014640a2c0a2f03bd23dfd7ab03dba1ffc4552232a91ed08f8247bd428701500878cc3cb0f7307bc98fc4c55403f947d287ff03ffc0e780e7e03a283a380e98074e474f038fc161c074863e981cf97f04ffa608db1d4e1ffc45540c4721ff41cde076903c881e480f9a07ce03ee01fe88f840ef7428c91ea43d0cf5e5e15c3ff81ffe07dd62aa0e8f87ff91edc1cfe0746074b01d36328c3ff88aa807928c9d0ffe07ff81ff98aa83a7e0e9c8e9e071fc61d87ff11ea5143c144c0f810ab702fd03ff88f4407b9428c11e7233143ff8162e479803e0228b88ca290124fe301c6975a238de8f18854202a2040493f8c43c6438d238dd3de48d9f06d30619de90c3ff88cc4854021e3216043de48585231d8f4858ee0477d441391c842c9204421ebd046802df11dd111dc040e46cf2367c0e1446a10b87116546cf81b88112c11e608f8979f44278109419ac866c4337219c519ae066d066f019c819de0d2f03628365c0cf406ca035d0b1ac8eae3b0b4232a11f47472e98a171c862a029191cadd23c3ff81ffe073c073f039fc0e8a0746074703a3c0e940e9603a601d340e9c8e9e074f838fc0cd446514287015000a78053e028c828b80a3043c64f7521d110e8685810f7921610161c3bd142fd0f48578503a2e02344727831f211690c6a05b4284d46f0424602db8116e471821fa84798344aeded19ae0666066b035b80d90080f454f3a9585c7a19110ad806e246e32371d1b3e06d106d3036780e1c071a036d01b940e3a0e170248a170d0b7205bd032821944081c88774413813440c1a3a62032d2edec189e0c5e02ed2179889e804ca429a014d889e08cd78cc9047c45c731a548da4979f4212833590cd8866e4338a335c0cda0cde033901b141b2e067a067f81b280d742c6b02df012488d94046502432170d7616852202d93b588249016f88d9405c36364b1a840e1cc6c11c3d0fff268305c342d9119a0403cc6a1235da1c691c6c8d9f036881b880e10047949a9c47c87ff815b0081c88272354011e50dc48dc646cf81b440dd806da06ef821d8111c07424268059252c6613821ffe08a6044701d09097016494965172a86cf21b411b3e06d10371037fc0e100479623e21644107e33f60b3b04221ad3851ed1b3c86d0436921b551b3e06d106d301b580db20dde038a838f80dda0e370388016f8171e864447ff815b00b8685b202db019418cd0201e633701d09185c06644637817690c18061e443b02f18270c15b009c416494268058cc10ec13822f0c85211dbda199a242434bc0d8b13ce1ffc455403f9465185c7b196930ca8bc60bd389968bd384cd86cf2367c0dc4049611ed0ffe07ff81da98aa81cf61ffc463662aa01ff41cde076903c881f340fb807f1231f03bdd785685140262813c882b2c3c642d1988e8ec7918e020c2591e0b021ef25e18988e8a0622258b1b419111ffc0fff039e039f80e8a0e8e03a501d300e9c8e9e071f9187508da461462dd227982158c3c64388230d80c3806d60cf481b5630343ffc0e7cbff2428a0131413cc415961e32168e09fc11b48b7889e621e322c388c0e86e243722367c0da80d9e06eb07ef487c518143f7a5e421b3c86d043692369d0daa8d9f0368836980da806d6036c81ba41bbc0de7037c01be80dfa0706038501c541c7c06ed071b837980e2045df45b7022dc0b86847a42de819110ad80650623f22cd80aa28c5e0b2b064442b6021d88bb28a67024d1dd08322215198b9245d30328216f8ebb41911193e17e2452b218c008b804b4023d21401119e27ba171e86444294819410b8045bf0332218790c1809b765310b8f46138758e240419111ffe07404513916a88ac28c9f22d79155d1b3c8d9f0385017002e2c1b891b8e8d9f06d30411ce86c3ffc0b021ef242c202c380e90ae2b22b12275c0a7a0a7e04ef813c4186e074243a0a16f8171e864447ff915b5196c0c9f22b28124808d0446b4371237191b8e8d9f0368836981b6c06f1070781c380e3c192b437a0385c0c62063806378170d0890874444f7017690b64083f20b3a12e0176c447c02ce310d40992859021fe827fc3a1c19118aca065042db0170d1c2e8da606e3c555838d2367c0dc515568a9f0fae0c88c55e42db3d6082e321c291c2e8d9f06d3036781b8e17904a13811a2235c279c0b130f1a645227ff878d27ff0e69064457158289c897c848c05b7022dc8a664540047ba1b891b8e8d9f06d301c6a29bc191177e6c52c46cf820dc0e34047a46e3a36981bee0e1702a32ff802e1c295c14ee44da4211114ac08f4846a08b33bf385c7a19111ffe056c0371237191b8e86e446cf81b441b4c06d4037881bd40e1c071a036d01b940dfc0e0e038e837dc1c2e06d80248aefe50b86843060e7016e40cc608270328219447446065a43a1a13d8189e0c5e02ed215440bcc3c0942cd07f5c0e88bb7b22782335c1a5e06c5227a013290a6d13ce29482e3a099484c8429cbac98321a35b80d903b39563583279766a854e02560319c754484ca42642f09d0d8c8538029b015e80cda3c0c434c014104fb419110ad808f74371237191b8e8d9f0368836980dd8071a036d01b941b9c0ddf038e8385c092285c343318194110ee860d1d118196918bc04b60c0089bea241b12302cd88422049703ffc08f488a6022e01d0d09340a67032223ffc8930870a470b2367c0da20d9e070781c680e3a040e43282209c083a04920298814c80b6c059c43a221d09164c172e48a70b18500f419110b8685b6032821c691c6c8d9f0368836b80e100430420ec47c832221b891b8e8d9f06d301c681c2e05be807f062a279d43f202a32148223d41868185cda760b840b360b2905c342c8859c87ff8124808d005be2214911ad0dc48dc746cf836980e340e1702e1a70bc88d41d1287ea23da0c8886e246e32371d1b3e06d106d3036d80de20e0f038701c680e3c06f4037c8385c1c5c1d7604f7019410b868cb602d91112414acc44c4330030b8167c883f08910b8f430f2d24cc95c190d149e045c100f213b8886a17864344a1a2919ae066d036401a400d982c6b064f21828586eb5a14627b69c8321a5e7d084a0abe066b219b958c20cd7066f0353c0d9434b615dd0b8f432223ffc186c43f5047b21b891b8c8dc746cf81b441b4c0d9e037881c380e34071e037a0385c3aec065042e1a64ad087a0c6f0e17818c40bb4874444f702ed80bc20bc6220281d0d08b814021ffe43fd0ceb81d0909da052c0b24a12e1d69c1a251a2e8cd7033801b2076728d8e1635932f8a582367c1b5c7ff20df48df746cf836981b8e04680a5808f687ff816a05c560a270f83811a0400884220b00880250d4486a543532335c0ce0067206b701b201b1c068c0e890b1ac3856064043a1219050e88863102990da58351e39ff0e870ffe07ff83fd91fdc85890e9b0b8f47ff03ffc87748bae05d7839b80ed00ff647f721d350cd4cd721ffe43a142a28e7e073f28ffe07ff81280127e3bd4439e039f80e8a0e8e074781d280e9c8e9e074f838fc7fe4b36303a42168c0a290006855e436221b830d9486d4c36d033510e28872a878503e28f2c43ccc3ffc8720438d43af10e1c747c3ffc1d4e43871cff3cb11e59a1d561c3c1e341f5e3cb10f3d437661c0a10348434436745abc22585c7b0de50a940a96054b82e9c0baa05a8846d421a0a2222d5e1b3d0dbc7864b9fe079b10868582d0d9e7ea30da61dfcb9fe1dbd0816040b8f2c4727c3ffa1b443c7a128c1e4a121c1e2079623cde171e85d802ecbcdc87ff03ffc098a43494547039780e60075c03af01e180f880fae03eca1f751f7e07e00747a19a88698434d42171c0ba158077682870146482b21dda086a0ffe07ff90b3485b6c2fe039e01cf41cfc0e7f03a281d181d1c074a074b01d300e9c8e9e074f838fc66c60748618110c1186201fbd1ebd10c882fee06206191a367c0dd2070a196aa387d1b4c0e37860b071a863d431546cf81c68863a3cc8862d0e2e46d30371c0dd404cd42072108089442d59bf942e3d0dd20715026721794310436790da486d546cf836980dac070a038a838dc0e2010ac02d437f287ff90ba839f43ffc0a1c05191f84073e85c7a19111ffc42e94313031380e740ed7079303e7c1f7c0fe707fb81ff96cbac2ed05a787e6855b90ba80b501df608db056e7b52b363210d01f840e620f0f03e303af80fca07d2075f81e2057f442b01ddd0fff03fc01fe41cce076503b301e381e3c07c903ec01fb01d2eabfa2158077a87ff815082024bf5c038d238dd1b3e0da6037481b481c3e42bf03b303c7a03a43ff81ffe066a03fe839bc0ed2076a03c881e480f9a07dc03f881d3957f40ef7428a414087ff03ffc167e4254613530a8d081a072603c921e501cfe866a84d70ffe07ff90a3c0ffc073803b501f740e9cbda955fd040491dee871a471ba168c1b3e0da6038001b481c3f01ce171e866a2140a1528152c073003af01f141f5e428420978fa6a1410168c3bb414660dd410d41ffe426e039e01cf41cfc074503a303a381d2c074c074f03a7c1c7e336303a42168c0e7c851979950b8f43222da60843508761ffc0fff07f7a1fe41cce073403b281d980f1c0f1e03e481f600fb207ec074baafe80ef4c25548092e72482b43f1a0b47016e846042501fa88eeb079f43ffc8486866a2123a1cc00ebc07c507d790904747c3ffc796207404727c23387ff01f75e17c2e3d8466854a054b02a5c0fc00ba702ea83cd973fc077649a8b06e90a34f092796207a3210d422087ff03ffc081a0726075381e140f1a0f1e43c9239fd0cd441ba4287014f00a7c090e7a973cb1079ba1d5560b4cd8c1d7e07883c6d047c4321a2adc83f68a37028e014740a3c075a03c203e3c841a3cb10f3105a50a060ef586d2636570a3b042b00c408c3f4226b0174181e0c1e021b010f40f4aac4c080f8f57a0fc21d741e1c78da83ea844e03a9193b85c7ad859094204a5025302538129e0724075381e140f18078d078f83c9c0ba805d620e022cfc839441ba4322215b00a1c41c1428c81468714c365709a8a1c291c2e8d9f06d301c440c020620461fa1839193ee2960c88860d026e84144328506e90a1c053c029f107050a3238a4026f210e9ea5cff8c76f505901dfcb9fe076f30615084506e20924090e79bf0c760513817e88334078a5033216086ca8200942d401a890d4a8cd70338035b80d900d8e09a8ab1ac0c8286404e15838596d2c0782436881e05145c06f4022e30ed8322306202062870a470ba367c1b4c071a0388818040c408c3f430b030bc0ca087804306813b60b4438bd0da8070c206341814717a1b500e19057618ec0a2702fd105940c020620461fb05cc0f149c0b4517014600f04bd210f030644430b030bc0f0084ed0818a1c291b3e071a03282183443ea3bfe7cb6179f3fa5415f0e23415c428c810b8132c86ea46d30385c0b5040fe1dbc85147e1105147efb0b8f47ff03ffc82988bae073703fd91fdc874d43350162466c63fe81f8f0ffe07ff810d48280840c03b321da90e7a866a02c48cd8c80a63afe165f04fa161c1d22171e8ffe07ff904b90a940a9603eca1f751d1e85890250019a8826040011f4d0b4f0300391e87ff03ffc82468f1e43c9239fd0b1204a003350cd8c7efa1e221ffc0fff204122adc80a607f607f7a3a5d7b7e4099208b81275f89416040b0c07e8605283dfd0a2c40f307b7212748218289c81c904220a3b2fe2152928bef02fa835b91ade86b856212335c0cda0cde0677833d80d080d1f03510355819fe0d1e03650af4808ecbf9a759b40f116df3f888a4e2213808480cd64337219c519ae0cde033901b140d9406ba1ff0aa38823e23db93be2c0bc4a4e2213808480cd64336219b90ce28cd70336833780ce40cef067b01a101a3e06a206a781b140cf40d560362033fc1a3c06ca035d0af48817e08e7445b21234554a05310be6201e823e2119908faa83e7f10a94945f7817d41adc8d6f435c2b10919ae066d066f033bc19ec0684068f81a881aac0cff068f01b2857a404765fcd3f868f5faf96c5292949c06b721ae158848cd7066f0118019ec0cff2fcf054202a2840497efa871a471ba16180c3a0d9f06d301fa180aa06e9036903dfd28ec3d580f5faf96c099c8f6e54a4a527201443ffc80d48542080921c691c6e8d9f06d301ba40e0006d2070f901cd0cd43f501d2f0ffe07ff83fbd0e9c87e44c470217c169e3d5924c70ffe07ff9016d80c6074e425006239ed4c3ffc80be074845873363825006238f1b4ccb5693251da1ffc0fff07f7a3a5d1f8c858867fd0e3753aa9dee87ff03ffc800207fe03b501e480f9c07dd03f901fe80e9cbc2b4250013c8098a3f7d42c087bc90b0a3d79807b05c34533929487ff0f6fc804a4022480921c691c6e8d9f06d301ba40da414760267277b80f809f255f2d8f5605292949c03dcab10912cc0462541d05f41fc4210890024fbdc1ffc3f8852ba0a52517de05f506b7235bd0d70ac42466b819b419bc0cef067b01a101a3e06a206ab033fc1a3c06ca1fc18af480f8084765a3381ee57f3440021fc31df19d66947687ff819a87fc6073d073f81d181d1e0e9603a603a7c7fe4bff042a08fe083de4fdf61ffe39fe0e8104c504f3012787efa85810f7921611fefce7f8f7543ff81ffe0ff647f721d35094005897efb07f65293052a28693dbf1e6d8fbdc08f8864347ff03ffc4ae83f8854a4a2fbc0bea0d6e46b7a1ae158848cd703368337819de0cf603420347c0d2a069c034e81a881a9e06c5033d0343c1a4e0d560362033fc1a3c06ca15e90fe0c58d6047643a22d2980e86bf9a1fce0203d53a284bd023322a784000081f026882498124e056144cf0bd6c14ec89de44e7a15e00c2205744573a195464f4209c759a103a0c86852005278a839403c8400055381054591608b642b0a10e02f54860a02b7032790af88cbe15ef2eef420031f98375236981beeeb2a594c11f21ffe0a2f028b01d0d7ab01d121ffc0fff1fb921cd81d9e0f1f07db01fe90fec874c43351e3687ff0fc4914fe054202a2040490e348e37438e2367c1b4c06d4036e01ba41bbc06d2070f81bb87eb83f5943eca19a83eec3ff80ffc866a0ff30fff1fa7219a80e680766078f03a5d7ea039fe1e7d14760c2f90f887ff03ffc0ffa073803b501e480f9c07f207fb01d39785684c50a3b040a40b46044d43f5210d8203e05821e6d813407e6a3dd542fa10f885c7a3ff82938884e0212033590cd8866e4338af96c19ae066d066f019c80f808cef067b01a101a3e06a206a781b141aac06c4067f834780d9406ba0ef72a52430caaa8e05e301780137c1eaa1ffc0fff1f8401ff80fba0ff607f7a1d39785684f27b533ecc1cff01e780f320755072781e801e6c10d2079f21e8c1dfc07a202d1831d87de22f744211052710ce28672035d0a5250024fb8129388cd64337219c57cb60cd7066f019c8636686c5036501ae858d6294903202da58320c169426a2b65703852385d1b3e0da606f78fb3d0a0631b35937a17d05292b2b61a218b7154e8c28d913de2d6264df09e602d18f951145e05161f6123efc0f788f665eac321385c72190d1ffe04891f53218840c4406230312839d80ed80f2703fa01ff00ff08e9e43dd21f0555ae2ae21ed503f590b043ea742120a16d0be8b1a657d8ca06086a0fff1f4fa1d900f1a07ed4f1b0e969f3d21e400f28078243c0af5607cb6149c19550fa2552928d6e435c2b71458848cd7066f0203d08c00cf6067f880008274d2d4733e2bd84407abde40cfc86805b48a115819ae06721973298190d8a0d966d2d0fff1f3921db40ff28e9f43e123dd97ab0c7ee1ffe3e6a039e83a5d0e9a07445f2d85271967cf9881fdc07661a22a3dfd1edcae121eac07e88f1b21da00eb08eaf42d28f560605e1d8619ac8671466b819c80d8a06ba14a49b3283222f919122e0a3e051f81cb41d6c078503e281f290f9807d118db210888e243ffc7c74073d073f83a3c1d2c0e9743a683a781d3e07201e641f3f85c7a15b07c048a96054b83ebc0fb28fb707df81f8008120ba71f08217d052928d6e435c21ae919ae0cde0339033d819fe067115e90527008ec88a61a33816941ecc9351581a8e2986cae34bf0386a18810c1c86d6052781bf0c224f6b4642685a509a8a1c291b3e0e0f1f02252712494863102df0b379777a1001934c2e3d7bbe85f41ef20f7b9094a04a603c683c790f200f2703ca0f6b40b4a1351470ba36980dd4099642113c4e9ef621fd4c8f4f7a10ecc876803b6bdab85c7a19117b862a6b30930816048b01cd11cdc0e777b5704351eeba1d900f1a07ed43f801fd45e0a62467b8a04887ba9399f5ddf3dca478f21e404ff686e943752367c1b4c071a070baf7285c7a191168b6a85743032f3085c7a19110c4c0c4e03fca1695b2ec15347b2a29491ed68f6cc293832100407ab9bd115c0b661b29aec6866b219b919ae0cde036281b290a94caa95f7e52726f8e42b25c24cf961ffc0fff03fe839bc0e70076903b501e440f2407cd03e701f700fe207f203fd01d39785eabfa077ba1695ec5435b90d7086ba466b833780ce40cf6067f819c457a4149c6a0d0ffe1eae01f910a280ffe02d18f5e00b8a870a46cf8367828ec102903f52f5e47abc85f440090ffe7ae90ffe09c101fa97ae08a2f028b01ee57ab01f020b04140c02de851d87abc85f40c32a2ed87aca8400021231f983222bbbd109c19f943288194128161c6a26a299601c2f0ab70c678d99917fe62720b461ebf54a4a35b90d7086ba466b833780ce40cf6067f819c42938af62171e9444425081294129c072403a901e101e1c078c078f83c9c0f28040802ea017581dfcb9fe076f228b80a30051a03c121e057a4004960222816f826a2870a470ba1c311b3e0da6036a037f81c1e0e270388838bc78ec0601187f3a3e2815056c055b82178092c04451e7081135087a04990222017150f00870a470b2385d0e18852c0276812e01b3e06d106d301b501c1e0e27036d0377c1b8e07020717810f108f284d104df249840c1a0b1705978475d19ae06b202d20f3c4187e856a4ccb016482cec17d00c323ced4318b6af8fe887f49131e89570407a4948082804e44284a26791a6c866d0d1d06dc5ad20dbe85c7a19116d30f36679621e8e0a283cc965550ffe07ff831d87960073c073f039fc0e8a0e8e074781d300e9c8e9e071f8f2cd79904d4658ca79f21ffe070a470ba1c311b3e0da6036a036780e1c06ea0717842b00c40b2d5421107ef465a0073e43a4214500b46bdd21ffe07405cff3c2c82df017150e148e16470ba1c311b3e06d106d301b501b3c0dfe070781c381c4e06da037501c441b7c0e2f1e358f1c87908846d1e15ae7f80a280efe072701e881e7e075403cc01df80f34365e1ca181e711e6e85a31816a10882938ac833c3b0b8f47ff0f1cd0f24840802ea017581dbcbbad442f01804187e846802228488830248444332d144b78650b8f454b02a5c1e6cb9fe03bb211a02ce42e3d78523c66454b02a5dc9342e3d1ffc3c4b425081294094c072403a901e101e1c078c078f81e491e4e0ede53fda26590c00051402fa010880f1085a319550e67c5dde04450f150b8f47ff0d97828ec2f050226a1ff41cde076903c881f340fb807fa03f523bdd5b12982b04cb2133917bc05f402ed22ffc0fc885a33c3b3bef1dbf05a002fd1d4587ff01e8578563c0877df0ffe1cff07a182173bad82d01d458321a1b200d9c86be0e148e16470ba1c311b3e06d106d301b501c1e071a070701c080e220e2f1e0983e9910bc15a2156e0601061fa18810c88b9241c908650823e219f80d0661be116e1652086a0ffe07ff8effd0a84066a03b501d393f8c459277fa85a841a70fff0ffd81cf416acefe20ad8951a26a2870a46cf8289c2960d6c21b5c06e20218220dc23d43ff81ffe076e077ba1de40ee8077603be81dd40ef80ee703a803bd80e460751039f21c880cd43bd142c482adc6ca085f416c68ef55b2fcd9586df42cfd00243ffc127e04a00e7d0ffe1de503bdd0efa0eee433502c39b3f43ff81ffe3bb703a723a7c0e90866a058702d5c2750369243872367c144e06e20385017153f78092f11ed0ffe0c470eec00fc8885e0acf8eeb88b2419a8233e51120a1c7ef2092c44721ffc0fff03fb03fbd0ff007f9073381cd00eca076603c701f240f9407d803ec81fb00fda0e9743bd224f8771a8542080921c691c6e8d9f06d301b880da4106105a714369d11216040b10058607e321fa10bf40b4e1d69214380a7c0a2e028c03dfd1edcba3f42d002259db9c1a2519ae0cd606b701b207672ac6b02a73a95823e22e39092404681dab25e7d084a0cd64336219b90ce28cd70336833780ce406c506cb819e819fe06ca035d01194090cac6b1d85a14880b68062a1d1d865683222ed25193e3b4c4bc32d1d90c12068943050335dd9cc1ea12ea0860c2ee506445d96236790da48d9f06d301b881c6e04794328222980ca23b3045538ecd47656064346b701b207662327a171c85c802a7051782b14ec385c74eba0101e92ca425c14ed9d942335c0d12164929db047c4321a191119ac067e02432ec3d0c8a065102da019410e348d9f0371011e5114c040e44138203d153c086e096525d2912ee060828dd149d761b11da27bf080f4457bafe8321a33590cd8866e4338a335c0cda0cde033901b141a6c06ca035d3ad6823e2190d75d0080f454f0eba519ae0679034d035b80d903ac7464f2b1ac08fa086e0297011942c8a9474485a8ce783449605823e2190d19ac866c4337219c575028cd70336833780ce4047d0362819e81a6c06ca035d01194193cac6b02971474890f179f844b1d9186cf836980dc406d22c8f0d9e46cf81be80a62151a0c7c850513ed0b8e4321a19f80d060d6e036401b38202aac6b02968ea547546895702642132975448977029c014d80d8c85d14a2f019b418ae0562434c035dc13ec8bbf4282014140c100c9e45bb032fd0af412562ee8203e171c84c84265225dc0a6c05d1462b84cb90c7c86bd4282819c00d3227da171c864343452345d0d18866d0338019c81aee0d8e035301589154e0aa60407a174512ae0c5705dfa505c31f42e3919ac866c4337219c519ae066d066f019c80d1206a206bb01b141a6c0cff036501ae8202aac6b02968e9950a9c365202e8a13210c6a063e427c0a0f85c721589265c57de171c864347ff85e7d109e0abe066b219b919ae0cde033b033bc1a5e0d66036281b280872045a16358e91c193c986e42da8d29518ce05dc0256136883150148c0c7c89f7427e218d40a0a04c6271717a14bcfa33593c6a6b360c1016460c7d179f44278335919be8cd70338033bc0d120d2f069701169d15c50cd0b420b66359d04ee0290812a466f484fa44c7a315c260a13d618bee74668b685f405138e8750844cfe274340fc6442f33f8855b81114169c1fbc08b2241851b3c86d046cf81b440dc40712038a837fc0e1007140234011e97406845c07b725e3d2dae5ad6093204440b6d2e6fcfffc117023d43ffc08da0a261cfaa1278093a3a5e1ffe072042500734821a83ff81ffe39eb471fa1c840e480e5e0733a78e0737c3ff81ffe397d03fb03fb81fde87f803fc81d940ecc078e078f01f240f9407d803ec81fb00fda0e9759368e7410b10058607e321fa10850da6e16de196a735839cd421439cc9cdf03f19739210127383071a471ba367c1b4c070003690387c28f8511a68b696e2205919963c890ab702fd0168c171cb5bf1b4d8caa8733e2f791b47a2a785f328cd7066b019f81a1c0d3f03642fbc859f8e5fc0b4c0fc6458b8d6fc0bf4369b19550df040fd0b99d022307ae8413810018fbc13b467e81fde0ff4078a008ea84765cc92ba015c8c8a9e7307047c571d074490d12868a466b819b40cf20d0e069f819e07304847d100001199104ec7de202a88b64a3c2fb58214016987e3419111ffc0fff1ca0a16b016be05b002d883b180ec80f1703c683e3c0fac0faf07ef81fc00fe487f403fa83a590cd4058904f3862450e148e1646cf81b441b3c0e0f03870383872b0842803f122d3dca1c1694728607e245c7a168c6b7e05fa1b4d8df041f9e87b6422301eb53fbc0476423aa2298117c059542ce218c0bbac51f02058d45a171e8ffe07ff8e455151c054a054b02a5c0eb8078603e203eb81f6c07dd47df83a3d0cd405891c8e8e4ad724a0b4f1f4d135143852367c1c1e05be024b059c9b4db2138322216d8195c2c9e0c8885bd03300b379c8c0acf8211010a01f4c8b4f02b421c091b4c0e1726a3048905c7a3ff81ffe056c1bf821284094a04a604a70253c0ea40784078701e301e3e079003c923c9c0f2805d402eb039fd6484066a02c48e29d084404281600a1e2119ac866c43372335c0cda0cde03408347c0d8a0d27067f81b2857a40b4f1c5304d456b4c070a470b21c310e1a8d9f036881b500dac071a036d01bd01b7c06fc0226a10d871760c3f461f217d058d638cb077fa10f13c8804ee024838ab8321a19110c1a2c4d4328214f009240cb60b78a4139193c86310293016d00c808471123f0c1e09a8a1c29087a0d9f037a8389c088a0444024b01260332c07804286813b423b81e0a181e1fd50a51014043c0c1695c50ce28c713483b88364377d0da20e1626a3064449a8a1c291c2c8e17438621c351b3e06d106d301b500dac06f0037a8389c0e340ddf037a038981bde0e2f037e0e0710be8385042688e1680f0084ed1c34030f90c1a06505c380299c0a8c96f14318819080c700782451b2592513de0689466b81a580d3404f46e9d0a770b78a18e0087a07824296012e023b259260c888c1e030c826f90a7c0a770294819410cc0050a03c1214b0097034872c9306445c2a21864185c09be429486508322230f913ac860d2c590eff42770e0c43ff48c3e4f2201944181e1fd5107701e29707e078049ec827590f02853c13fd06434f2c87f9857a4383403c125e197046868943088335d728cd6240f02851513fd0c1e1c0c2138841dc0644430c26658196c06621c1181e090a1485150a4587818bc3214b009700689466b83498087a273a0c408c3f460f0e0540f008c2f0617106c8322215b009c4380f03072327dbfd419110c1a06504331019806ff607825c008ca742c928689466b81a341a4cdfe61ade86b84336833781a4e0d1e6ff3046c0a1b20ee0c310644426881834133c065046170de703c041881694230fe1ffc0fff1bdaa113808a00ea603ad01d741d8e0ecf03b401da90ed8076d039ea19a80b1209e71b28216946fb284281b3f0ebf85c7ac0d46f8e102c075fada6c0ec285bc02e2a1c290e188d9f036a01c686cc28e2f02e90178907e41c391c3e8d9f06d301c281c6ebdca6b7e34b51b48811d555d0b68f466b820bc0d1204c94264214e5b3dc3ff81ffe36aa039e039f80e8a0e8e03a501d300e9a074e474f03a7c0cd437a14211010a00e908b0e05a7935287ff8dccd0be837361bccb7348276814b0097013961ffe0b0e1b0da50306d2609d7029e829f80a8009df027881d090e828b8f432223ffc653a85f806b7235bd0d7086b9435d2335c0cda0cde0338019c819ec0689034e81b040d8a0d36067f81b281a5c067115e90b1ac6d9c13515a86a1c291c2c8e1746cf81b441b4c06f1037a81c680e3c06e106e701bd00e3a07021b9c01d0d09e8374c431e0dd380e88b6ee03282317c6e548c171944017690a048639022eb56f8296012e0507c2e3d0c888475423b222f8114c373e063f218c468968c5f03180194123badabe189e062e59f3a18280a4a04a86af706434290b6b387ff82d3c5c561d221ffe36cd03a1a16941ffe3729458707bc96d361d220b6c196a1ffe140c1b498dc906d601d22171e864447ff82adc2058369244eb814f414fc054004ef813c40e8487414fef079643fcc2bd21b6704d456a1a870a470b2385d1b3e06d106d301bc40dea0e0f038d01c780dc20dce037a01c740e0436e603a22dbb80ca085b6062f81969181e0c171944017690a0486390453011746ade359c08ed0b8f42de818e00cc88c2702ed2154024c42b3e0a5804b80b24a7f490d12868a468b2d3d119ae066d066f012a810de0696034d01b200d20069e027a0b1ac141cb4bd423001490821c1689a8343ffc6d62074845870190d1ffe0b4f1b498da4913ae09df027881d090e8285210a89279640d128d164ff30335c19bc2bd2036401a7858d635894aae0a76855b8da6db56419110e34071e300f1ef202d1b26f87ff0da65311c9ee60f7921624085007fd03b481e440f9a07dc03fd369b826809bf8254050082fd0168d7ff4610cf1b41898189cd976171c86434b0f34a88a05870e88163650822b0d2d423b4203d19ac866c4338a335c0cda067203628343c0d740b8e4d99049296cec85ea025f213b571d4d94120588b4f319f34b51574211d919ae04f923570b8e4407a33590cd8afbf09252babd19ae066d02e401a240d8a06c4063721321177c50a626a2870a46cf8367828f8d436171e93e02ef905be25250b7f270305be02e2a1c291b3e0e0f024b059d8717a1b500e184d460b04580619aebbea0a9c0a9e260b0fff1b230d86d0e4a0ea6073f21280582c144448d0344485c723ffc151e054802a481cb81cbe0eb703ae81f0c0faa0e8e42500b0580fa48a2702fd05111167e363102d40775823e210a068ee056347d3a1a890d4686a542c10335c0cda0670033f01aa80d50067c15e908b7c08ec8486424682478573c3ffc6c2a8866071fa12800b4a5112171c864347ff8d7f10c440623031281928192c0c97073b03b580ed80e9e42500b0580fca9444459f8b1a4144e35fe02d4077c8236810a1940c3ffc6a12073c039e81d140e94074c03900289c1ffe35ed03a0ad278093c7cfe0b501cfa1ffe04d102770d6d1126c35c5459f851386ba0073e47ff8d7000e90ae2b09a8a1c310da80e2f03102303c3f781c0b42110d75008d011ea1ffe045c03a1a1249a3b4af4908e408df0238019f969060cd7194e81a24099484aa4a7735b807ff8d6dd6b7e073e49d4351795e9233fd19bc066e035c0b004653ad412169e0fff03a42b8ada92cd59d167e049e0a2735af8fde1c0b87ff8d6a06a2e074842d181cf93f7858da26a294b10e1507154717a367c0da8070c65813466426d2335c0870067e2087329d0f2c892603a249fe603452d3d10cda04aa043781a40081c84da441b810740a40059e4567a16499bac12a40a42357b194e8132968ec8689468b2297819ae0cde036401a7858d629da1adc86b8466b833780d120d1f034e81b28131c89ae56358271853b422986906840e594401179117c041c08a389fe87ff8d4d55c56329d42fb01d211adc86ba42d50335c0ce40cf6068f819c46aac8422024f3517824f03ffc6a2eb55109d4073e87ff811d9114c346703a1a4d450e148e1643862367c0da206d406cf01bc41b9c06f40713038bc0c408c0f0fea85274101eb3780437813696510052067cf0fff1a9107fdc0e88a02e03a1a14540b4a3525455b81278582a35174a1381cf90924d1861ffe0748424f228e87ff810886a3685aa05ab01d2108501cfa1ffe049e1a8b88a383a44cc65a86c1c291c2e870c46cf836980da8070e0381038bd97444d451c2e8da6038112638250010d40910d25e08ec845568f90b8e429d014e057a4b2e6433f233fd19ae0cde034481b140d7004ca4264a1901177c808e171c86894345234591a2e8cd70336833780ce00cd60346835381adc06be0364019e00d200d3e035401b080d98069e06ab83638101eac6b1a61a149008700a765a5ea2558697805d1454f8d31d0b68060a161bab0ed09b08c7705578267d138e2f5e0c868c9e43170197831f411f1090c88b6045f88e682db0317c2cacd2e453b42e3919ac0d6e492106434980a557026d4182864f42e390c868cf6433ea335c0ce40d6e03640363c58d6161e10d421905193c8632216908de68cf0ffe06a7835f8182c2bba0c8885c6482e85c5838521c311b3e06d40717b44386cf2c9c1a47cd2491c5e86d403861f3f830614758310230fd3ff6d2260da486d546d301b581c6e071067f5337b560b2d8d8344a335c0d1a0d262f230d6e435c2335c19bc0cf6067f8af48473411f157a40486423b251e12a44cad9958c11f1095205210a8924f650d12868a4f2c87f9819ae066d024321a340d2004382f552dc565c70689068f8263909b4897658c3047c524c0950109542000096204ca87ff03ffc0fec0fee07f7a1fe01cce073403b281d980f1c07c903ec01fb01d2e849d688b050244ffa12a013dc898e44b7850c8487344196c6b32d838701c699fd4cff41e7cabfa03bd2145067fc8ab702d18d0590844149c42120213819ac866c4337219c519ae066d066f019c819de0cf603420347c0d440d4f0362835580d880cff068f01b280d7429490d9903dfd0a2c2c80162881fa10f508582555732aa1996a10a828ecb3ba06cf21b490daa8d9f06d301b580df40715071b81c4067f429e4424c0100063eeadbe16c08b6f10a40151a66c63f1a098a33f7441b332d83102cb8861fc7ef08b24cfb199742e3d0be42ada0d9086ca466b833780d12066e035c0bdace8943078329e062059e08cf919b94140566f8140a657a40a667a2077a4830a1b410da486d5595e81b441b4c06d6038401c501c6e0710023405268332c049905a70b3e82368cee808880499024b01039296086d046cf81b441b5c0708038a010c5332c05a6167d0b8f42f80cdc908440a2719c18cee5657a103a171e864442b60ce1d159c05660a3e236790da086d2436aa367c0da20da6036b01b800e0c0709038901ba00dec0714071b81c40293432e202ed21eb909861996030c27f54182e04ed0331016e0087a049605972117966fa0f7f48ee234991a4e8cd7033681a241ade329d2c930ab646ff2367c1b5c10c610bc106143682caf40da20dff156d05150a19051513dd044166e504a9029084fc85c722558095441d21b9c06f41944050282b6010391b3c86d2436aa367c1b4c06d6036c81b701c6e07100226acb88121c10f2171e8fff03000cd6d175e076803a6a64f083543ffc66783335475b01e140f94890f03a32128010be056c05a78cc64081c855902b4a1c050e0487034368836980dac06da036f038b81bae044d4310210f1107c04dc09990fff03c681fb51d2c84a0042f8cb80c48c3ffc66240766078f03a5d10be05a66635194f187f090e0220815b0081c8d9e436921b551b3e0da6036b01b640db80715071b81c40089a8620461facb8821e443751b3c86d546cf81b580e000715038832e885c7a3ffc660c84a50253039fd0940085f026621ba91b4c0e174a630fff197e21cf50940085f197002d3c5ee4871a59768e37824f0cbcd65a08d9e43692367c1b4c070a071bb2f2997032ee8322216a80b8c90620b8b0b4f26a30d9f06d301c000e2a0e1f03102525c61fc14e857a49e790c830456101f0b8f48f0064483852385d0e188d9f06d301b500e1c0702071781881491e30fe171e84cd42672950c0bca176a085a103a1ffe074857ba2c9bd529285160517835b90d70874443a1a335c19bc0cf6067fabd882d501719239e17161b3c86d2436aa367c1b4c06d6038aabef838521c311b3e06d40717ae479957acaa17b9cbdcd0b6c05a502e2aca69950cca4c5292bff65c3887154717a367c0da8071a0386019110b6c065045bf191485c7217d80bf017460e348d9f652d05da45f30997838901c5415fe7fea1adc86b8435d2ca1919ae0cde03390127019ec0cff0338b00d85c7a179425ac11f10d70ac42466f011848ce4c0b555ca0c7f4362a363d19ae0672066b019f80cfa327103dd228bc0a2a07a24bcf07c1956baae886cf871582490243908d43ff81ffe0fef44f38e9787ff03ffc63f2325e07f703fbd0ff207d903f683a5d13cec7de1ffc325642a2019a80ffc07dd03f903fd98fbc3ff8644a89d708692c8a464843246192581ff80fba07f2647d0fff04f383a3c1d2c0e9f64690ffe07ff81f3913ce1d1a1ffc0fff03c92279c73fc3ff81ffe323403b501d3909e007aa529d8926028f0c65608f88fff04f38277c09e2073d03a121d053fbc253b0a3c305187ff03ffc0e4089e70e713220440b824581cdc0e7763ef321b43b201e341f5e11d031230b8f590ba17600bb2c7fa171eb21318fba2ebd90243ffc0fa884451d1f047c42a68ba0d16ce0b66172da31585e068cd7033f01b205da8121a1ffc31fe18fba1da01fec994f20d50fff03b683a7d1fae85a52705047c57918b8e823e22e390c86b1a34553815580830041904170b1080ba2854e18d6a33d90cf8867d4f3a8335c0ce00672033f01b0c0d900d1706c78b1ac4350864146372315c177c065e032e813204abe048642460c6cc61dc0ffe07ff8c7041fde873403b301f281d2e87e8479f2bff120248e3746d301b48814c3ff86376866a039c01da80f9c846a1ffc31b618d921028605a1ce21ffc0eb6181687ce8fca304a87ff084690ed4875555800761823aa11d109382bd2433f2335c19de2f03462b0315c45b43ff86318073803b501e480f9c0fef4a838c65028f03195433f2335c0d44c64260a0419a1ffc067c433801a940ac8858203f5216950b6cc6152024866a071ba1cd00ecc0f1e21bf3166187623ad80f94afff58bc81ec962e89e75187383ddd0a2c1e660a2a0a2f07bba1e65606ec35a0c86b048429d0af49606e067e434021e6519ae0672028b01b141b2c31501eef0b8f4321a1294129e0f1e587783bf9629e8a2f028b01e050f049e75186b2af610a74067e43402335c0ce406c506cb0587986a42e390c86b122467b233dd0cf8867d466b819b40ce006720346835b80d900685034801a941b1e2c6b10d42158d0ac8864142a70160815be05700627817450f14863202d2816f0193c85c54315019501c2c8781425881b442f5406f4077fa293c4ff411f1171c94781883215380ac686a24351a1a9519ae066d0338019f81a9c06c803540363857a404865635811d9091a091e0320a17700aec8aee42c10ad69880a335c0d44056442c130ee85c7233580cfc0d6e03640af480ba2ac6b023aa20bc082a20ee03c5216083e960640431902f38c5ccbaf041dc1e2a149e13fa1ffe30b6074bac34c088a1fa219ec867c433ea335c0ce0067206b701b200d4a0d8f16358158d0c82864042a701a180d18bfee08c41e7508eb146f0c81047c45c7216084ae805644fa581a890d4686a54fa80335c0cda0670033f035b80d9006a8033e0af4843509478023b211d5202a882f020a81234123c2f0a15dd0b8e4321ac27c60fe853a15e92c0dc0cfc8cff43402335c19bc0672035101b140d700d9602b1a86a10c82854e02e8a18d5843c2e390c868cf6467ba19f10cfa9e75066b819b40ce0067206b701b200d0a0d1703528363c58d6056350d4219050a9c2ffb02e8a18c8193c862a1840a7e500910bdd20eaa304a5fff1478023b211d5105e046202440bffd60901f9418252baf0609e3056023e22e395ca00563435121a8d0d4a86a6466b819b40ce00672033f035380d9006850354036380d180486456b0b1ac435086414246824780aec85dc5ff7047c42a70c13519ae067e02432123108d4395d0a2a395a0d121e6f427704c98797a145479742e390c86aae8555eab71419ae0680435101b140ce405634b0f036580a9c0c9e50d4218c82e8caf4926cabfae0e0c8e0e46cf81b440e340e165ee505bc0f3205c585c72190d1ffe2fff43110188c192c0e7602e5017301d3caae5180fa17d161b431fd0d8a86c646c72363d19ae066d0338019c819ac067e069f81a141a2e06a5033e811d56016afd00884080f98030a16d101e8582054f2ebd8200020bc557a2f3003d12132136ea13260912bdd25d78bbbe5ff0bf86509abfb2171c8643574f05d185c72155408c610f756210b1100a9c054d02e8a16280c6810d90b332e125eeb0b8e429c0af490cfc8cd7034481a8809928563425e13ae85c72befc101e8a9e087ba15505f9e8cd7033f035b80d9005d156358bf410cfa867206c7afc09001047c823e22e3919ec06c5100007f80090c8cff4340233780ce406b806cb0174558d6189d212b0cd64fd7a7ae08becbed50cf8867d4338019c80d4a0d8f5ce3179e023b210445f5405580f23a1a990ce4068c0e89012f826442e395f3e1e474352a1a990ce0067206c701a30435085ea09910b8e42f482f58435084c84f280d8e85c7233d80d1206a203628158d5efe1d1217c5233f90d00866d033901a801b2c86aa171cabd20bcf011d9082204c845eb01561097c86a14339068885c7219b12494866d02f481a802ac41ae95cf88672054f104a95fa2c80821aaf7082de05c483222169494bcb89c5d6a2f2842fa0bd597b442e3917dc05f90ba3047c54a4a35b90d7086ba466b833780ce40cf6067f819c4101ea0004b2d06434527219140ca80c6e18fd047c47ff8209c0bf4294946b7235bd0d70ac4256e28335c0cda0cde045f022fc08300415067b0355819fe048655e9011d9091c2dbc03a4a16080b4a2f2f438521c311b3e06d4038701c681c5e0c3f4a4d2dcc97829f3f82e3217150b6c05b90823a15f91b3eb6165df88400023e22e395e0c85820b0087d2c3ea00aa70c7121a890d4a8cd70338019f81adc06c8033e0af48435084764a3c011d5090c882f020a81234123c190d42a7017450c640bce316f0fff5d9f070a54258e17867b01a880d8a05634320a10600a7411d61ffe2eef5d9f0b8e4321a33580cfc06ac03640203d57a40b16064f222b97674190d0b0416010fa587d4031c4880f435121a8d0d4a8a9e066b819b40ce0067e036401aa01ace067c15e90b1ac08eca0000320a22b8103e219c15dd2c6b0a3c219050cfa86721b1f1e390e93047655e8a19f518ac067202e8a363c0c6486a2171c8cf6035101b144c0c847642b1a14e80bd281a20ab0158e0b04160102c106bdd3cf486a54bf4147882de0b9250be82e7f42628b8b174c42e390c868cd64337219c524948cd7066f019c80d080689036281b280d742c6b02e8a19050c6405ea064f213250990862a36eb2e701714a6451171e86444385238591b3e06d1037601c380e340ddf1725a1780187c8c2f030b013400ca08529271f1425462b018a572dcb94172343ffc3cd82e700e810b8e46b7235bd0d708cd70336833780d4406c5035001b284354158e0b4a4e065cc88cd7066b019f80d58080f55e902c58115c0476560c058e83510158d171c9425462b017450bd2124a12a4260685c72190d5ca005d142ab0158d0d449202466b818c80d90327a1adcac42466b810600d44158e171ea5450bb52e2c0f1881c39716c35b91ade86ba466b819b40ce40689035101a800ce214b302ac1e4785c7233590cdc8cd7066f01a240d8a06ca0a598132958d605d145df0641838d11868c8b0e2f87ff817e83a043ffc4ada1d0608f8864347ff816b40b5c0b5e02410323c0c92074a4222ae1185c7a19110c408c3f4306818300c2c06140328278ec2ed4446485643f390b04257416f68a745101e84d1054f0b7fd0be805fa14a4a1e751adca857466b8303c1a9e2b9a171c8ffe0fa5863890d4686a54336819c00d500d7f033e02b9d15cc881f060b211d90bb8053a0c830b8e45538b7583e9618e24f6e81a890d4a879d466b819c0509a06aa06b7019f020b68af6457ba1538082a05d1423aa2f388e0c17d00bf4294943cea35bd509a066d061fa3558183c2bda0b7c1e3046cf837f81c1e0e270911199286b721ae119ae0cde067b033fc57a4aaf60fd817a452932d0316b6a10885b082d8d4a3b2a15d509a0d9e436921b55187e8d9f06d301b58183c06fa0385038dc0e2011860a4d07d000fec0e6703b281fb01edc87ae54a4a145017de05a315ac835bd53c8ac4243d4219b4080008bf04178105409d817e046938297c4e7420d8081c84314fda8d9e824c012640a8c9d380b8b071558d5050e16c081e756b1411f1145e1f9447b781ed41d5c072a02d18a52558848d6e435c21ae908c00cd7066f019c819ec0cff03389e7b823e2b1fc5ab02d5d42870b589145e1f9447b783ab80e54b2d208f88754079f83938596c3cba5a582c5303aa03cfc5aae3cba09a2b3f60f2aac5e0226a64f00874043d061fa1110183c0796423e214500bea05a314a4a35b91ade86b8435d2335c0cda0cde0339033d81a1e0d27067f834780ce22bd204cf0527008eaad300407a8000090c84600493ac498413820bc3c5e8a57139f112414268b20058a2044d461fab3f4086c043d060f01ea10eac07a9039403d390a2805a314a4a16081adc8d6f435c21ae919ae066d066f019c819ec0d56067f819c457a4149c14a4211d5154e046202bf21e910b721d1d32290b8f4322218180f4087b84517a857823e2b3b110ce0434072721cd40802072a45178a15d181e0bef02fa8a52532120d6e483c84d9966b0b2950ea887654757228bc22482c800226a1d810a2805a314a4a10d80b04295946b722afc0aba0cd708450353d513c2e390c8686020301818100c0a05c9079fa3dbd145e11241640011350fd2851402d1810d8087a0582165f0a8390aba2c484829057c820002a9c0af886aa466b81a101a3e2c6309b305150797aa5250b460d6e435c21ae919ae0cde0339033d819fe067115e90527008ea9d1e57a7047c56328145017de05f514a4a168c1adc86b8435d2335c19bc0672067b01a101a3e0cff068f019c459142c8b0bd5210e010de04864a3c080f92c104b18607818810e2a8d9f06cf040a4293aa6aa0ce28672035d2949888caad6823e2190d0b5a0b5e03f703f780f3a87b545178a15d224829494607811351adc8436066b8353c0aec855e0aeb11c50c870c1e187f0b8e4321a2e780c94b0da5292907229390b8e45db84b1823e221bc08704066171e8644436e236fd22480d9f036b01e550e1c071a038c11e2872721ca150ae912408e18113509ba611209d8106e483f04d8825e89cf834281a4009b2881e096306ac562006ad86b721ae119ae0cde067b033fc57a411d61ffc0fff02c182b585734182832b42e390c868ffe07ff82e7c0c420622031181894192c0c97039c839d80ed80f2703e803efc0fe807fc02e5019200ffa87f8474f219a8094009e702c48affc582c1f9619ee866d1abf0b4f58150d9e43692367c1b4c06fa038501c541c6e05c543102454c61fcb008319e135143852385d1b3e0da606cf13498a06147c82130108c407c2adc57f2077c55fd017e83d1410b88d0c11b40a282bc542c10afb87eb451d90da486d546d301b581c6e7eba0bf42b000f452bde467fa33780cdc05fa157281e8908ea8516051781f050f748462156b880f82fd01e890a2c0a2f03e0a1ee908f8abd2023b211d508a80460090d20b408f908ae058f2357d0cda0cf71000011f1115c0476458f224dc2fe2357a0bf407a255728ad380f748a2f14268a15d187e8c0f060f0aead0800084e15d98103908862ab453c906d2436aa36980dac0e3703880ad64230ca83a56aa2b80467b233dd0cfa8cd70336819c819ac068d035501a140d200d8f0407a12c418fc8a6f15c2a51d91b3c86d2436aa367c1b4c06d60385038dc0e2011860a4d03f591ebe85a50553821f80b8a85b90afd11240226a10d8556817aa1ead0475445f0adac101e8827020721b410da486d54368836980dac0dff038401c501c6e071008c3052682444199637b5047c43372337819fe2b534a3b21b490daa8da6036b038dc0e20118615ac83d59541caab94a3c11cd832225f310c1a06620ca104220a4e24490089a8436155a0aae47ab4ab5c56702b0b42110527119ac866c466b819b41a5e06c51561234d818fc8521029a827dd08dc050803e0a14583a3a7cfe08f88cf6467ba19f555c40cd70336819c80f828cd6033f034980d300d8f028b0203d18fca84d0413814d414de0539061fa27dd13ec8c1e022a012a0090c840e46cf21b490daa8d9f06d301b580dd20e3703880265d2934118604b783d7d29423f5a08eaaae8466b81b1455848c7e4268814d40a722afe1507279900b4a40c208c411080a3c0aaf508300415041781f0519fc851603368a1341a4e0d56035b030fd16ee0c1e02bf027381fac8c2f1ebf0cd6033f0aaf4407c11f1126e049c558b0cf6433ea335c0ce40cd6034d0363c101e8c7e4231014d428442139569ca134187e861622eb04561564a33dd0cfa866d033901a601b1e09f745378c7e823e211d940000937029d012193cf29cce0d080d2f0362812c050ec31fa08f89478023b211502434335955668cd7053781b15399c1260be6433590cdc8cd7066f01a101a3e0d1e025897aa950d0aa955544079c43ce8a52553c41fb00fd0a94955170fff14a48aa3955388e661540074a8d99085482494aa38154b2aa1c39943ffc5500073d073f81d181d1e0e96074fa00487ff01fc40fd49b3210a90492954701f46152a2aa090a9c256c0ac119f94258a75683350162454f68fe7153c0fd7953ba3b1c0ec29b3254c52a3315358a9cc3664a99208f8864342d6816b816bc078c07d7073407e742e3d0c888bae05d781818174c186550af2a5f43ea285482494aa3854b5215209252a8e054b2878a421eaa5488e185124087a2a5407e7a004823e22e393e8c19131524a11f40a481b204bd5250a5177c12c608f88643445b01219126e08e7424a0a8f50ab80aa60c372191463742e390ac0857e42a702f382e8c190d2c3c0c9e4cfca315ca14c1458545a0f7707bf01ef00f04801254568fae36651b3242d601e300f908012509a2857461fa303c183c043d0577215f90b6405b902e221c292244385e087029491507a16b01ccc0ec703c601f201f5c07ec47f3a00492cb047c85c72190d1ffc0fff14ac8a7910c0606040326019340e6c07fa47fb81fd90e9887e943d4a19a80b1209e702c10a7d852f6256e1e7f047c421c021bc101e8cd64336219b919ae066d066f033d81aac0cff0243224dc08ea84940493057d823e2190d1ffc0fff14e8a3258192e07fd474f23f591eac89e702c10a16d0bf425bb5497210e010de98e61ffc0fff14d2216040b04073207eb81fa11f1c0fce07a721d250fd489e703350a6a8537c297b12b6a5bb85c7215c40ae0086f0407a33590cd8866e49252335c0cda0cde035101b141b2e06a003650158d42be05e90ab105fa14a4a96ed525c86ba44379049823e2a6390bf429494869096ed1adc86b8435d2a52119ae0cde03390a59819ec0cff03388203d10dc086f040f81e952bb43ff81ffe182514bd21cb00f9287cd47cf81d150f4a8f8e42c4819a813ce25740407a21bc52f6256d0f3104c55291047c54b12131421a4294854b30a5a50d4486a5466b819c019ac067e033e0203d4000081f4aed0b8e42b2a97a49d743f391e9ea5740437880f823e2190d4b76a06642d702d78090406490f6e8fce823e22e39113c089f076703b580ec0847442c1033d90cf88cd70338035b80d4a15fa48410b8e949703d580f4a07a907a783d390b0425740407a2a78526a2594023e2a4e00acaa7580d45047c45c722fbd400411f1171c8411146906c8917de05f54afd0b8e4321a9f010c040c0f030501824516084a805c72190d1ffc0fff147c2188c0c4a0e7603b603c9c1f7e07fd43fc23a791fac866a02c48160850b685f403102a15d0e2a8e2e428b028bc1b3e0da603e0a1ee91b3c06ea0257051d8101e84cc466b219b112de0cd7033681b141a6c2733429a8a0f87ff03ffc516228dc439601d680f0807c403e4a3e5c0f9a8f9f03a2a3e390b12066a12ba0203d095c07b145178a15d3f5a11240226a2438093004413c5f0fff145a22a78095c28ba146906c890bea28c603a52582823e2190d0d4686a54336819c00d50067c10000974d0b5a0b5e15cf0ffe02fa017d44b048e66076381e301f5c07ec43f8a7b980cd4a15e145e1f9443da81ed1344c85f54b050b8e4407aa1c8839c3ffd3b243ff81ffe27f81445216040b040adf039903f5c0fd0876107eb03f380e92878a03ea01fa90cd4289b142ba17f8c32c1458145e07be43da2a23c101ea5940f35a115808c008265422902f85c7219c5359a867202fa914685c72190d509e080f466b219c519ae0672069781b140d742869543aa28bc50e405d14311018944e6687ba453789f685c72a1c40ba285f550bd0ffe073b01db01e4e0fbf03fea1fe10cd4a19a1ffe0e9e12ba074985c723ff850bc85f402fa817450ffa858950af285b12ba03f38cfcc2e390c8686220311a321831021c551c5c8d9f06d3036780dd4147621f10a9e12ca2844838aa38b91b3e0da606cf01c380dd41476222b119b19cd047c45c72190d5068280e42d682d7815ce8d4f43542335c0cda0d6e0351817450bea6c8a171c864347ff03ffc0c4206220311818941cec076c079383efc0ff807fd43fc23a794642866a02c4817d00c40871547172367c1b4c0d9e038701ba828ec1115451781ee90a42045604fb220990d3286700ce90b8e4321aa01119ae0d6e036401745193c85f503191800823e22e390d441b2242faa59a87ff03ffc0e4085890e710b8f4252812984cbc11f1171c864347ff03ffc0a38051e039601d680f0807c403e4a3e5c0f9a8f9e07cf81d151f1c85890335016084ae8080f454f09f310be805f50310217450e2a8e2e46b72367c1b4c0cd706cf01c380dd40ce60a3b02099222a8456051787b182b2a60740d46866d067381a400d840826426b222b808ac0539325b047c45c72190d4e3227af428e014781f2c0f9e07c7213650b040d1f4c3f2335c17de05f53f550b8e4321a9cbc4f2a86040302819300fd2858213cba347d0d20869143492335c0cda06700339033580cfc0cf7035a01aa44950203e09b28536135f047c45c72190d4e988a9e13ae09e210b5a0b5e07f30955d0aec8bef4cbb064353b509db10c8c0fd642c109dd44ee08cf6467ba19f519ae066d033901a340d200d8f0bd5229bd399c24dc0a7405381399a42d52b5c11f108ec88ae13ac186e85c7242053b4c966423e43ffc4eba8cd70351015950b04073203f421d840e92878a03ea1e3993ab847c823e217d44aae2753466b819f92cb41494bd5436980da451da171c86a203628158d0bd2188b429c864085c72203d19ac866e4338a335c19bc06720677833d81a3e0d760362834780d9406ba0bd5229bc4608854d1399895640ba285f512aba15285c72190d0c44062318fd0b8e4321a14904e4004da426ca13b00c0a099f4346a347919ae0cde067b019b938d4347d0d208cd703368335819ee2000101f047c45c72190d09502696447f023fc0a48049c135709c0d0c0805c903f4a9a6d0b040cd7066b0203d153c20005335057485c72190d1ffc0fff1364a18880c4605ca03fea1fe11d3c8fd6534da19a80b120582066b88c8519ac068d0693017d0101e8a9e0208812b8400087ba467ba19f10cfa8a2f0336819c00ce40682034801aa00d4a0d8f048fa15d10ac28c7e42d9015e00af20535029c813610b4a099f42e3227391c2e896f06d301ba84cbc11f1171ca5820407a33590cd8866e4338a335c0cda0cde0339033d80d8a0d97134da1b100d9406ba023b22fbc177c091e092526cc82852215f18dd0b8e45cb817300b9005f5134da335c19ac06c80407a2a784000867c433ea19c00ce406a506c7886a42b1c33d80d082000023b21150258c988008f886435341a14700a3c0f9607cf03e390b0425740407a104412be103446b72335c19ec0d1f4ba90b8e4321a99a50c08064c064701fa50b042674466b8353c1acc057442baa15342dac11f119ac067e0407a1219153c0411049b815d108ec9fb60d51047c45c72190d4cb685ad05af03f981f9ca55742c102fbc0aea85d148ce8d4f823e22e390c86a63743110188c0c48064607eb216084c808cd7066b019f8101e8486454f01044126e0476467ba19b40d500d5f06b382bb9163c16d608f88cf60362831f90a74047642088203d4b3019ba08f88b8e52c10203d19ac866e4338a335c19bc06720677833d80d8a0cff036501ae8090c85d1449b82fbc12bc047650a908b685c722e5c0b9805c812f283e381f9c25d302fa897a54c06080f454f010440ac685e913032335c0cfc06c80817a86a1126e0d8f423b219c833ec33d80d8a11c108ed0b8e4321a33590cdc867149252335c19bc06720319017a419de0cf6034201b141b2e06ca035d0158d42a40c9e454f02b78460806660d82065685c725ff90ac885e92495047c4321a16084b90851c028f017d44ae817fe4407a1a8d0d4a84110336819c00d20067c0e6e04d8823e21a890d4a8cd70338033580cfc067c0407a12190822524e08f885f512ba0955c2ffc880f435121a9508220cd70338019f80cf895da0c86879c43ce81e550f300754079f81e880b0425740407a21bc153c25a042fa82a983e9617fe4fa3042c90d448cd70364086a10c640c9e43292008823e22e394b04259412caa18240ba286b8466f033fc0924121a4aaa964a114e1e6640010b8e52c30174517de1f4b0bff260a50d468628033681aa01ace61b21adc97b8466b81494c37411f1171c841104af817451adc86b8466b8337819ec0cff1000011d9126e121a171c86714b00a19c80bea0bef228d05fa0277248e82bc8574823e2190d0cd80cfe034801aa0101e89af454f0147815dc85ad090d1478449b822fc19ec8495466b868385f7831585dfc3f390b04621e171ca54745f7817451adc86ba4bdc2335c0ce40a6e067b019c408ec88ae101f182530d70877092305bc030a177c85c7a2f780be230fe08f8a530129d8121928f08332171c867e467fa335c19bc0689033701ae0099297a649210b4f207f047c45c72190d08fa043802920127008ea8476445f0229808a8091e022a892ed49b6868943452345919ae066d066f033580cfc068d0693035b80d7c06c8034801b300d3c080f4e8f0209c469a082f020a8939409b484d8425402558133e85d1427101840139c85e605eba295c0a6a0a5f0318832790cac8c4f1277893a00f7a8f67428a8939d1b3e05be3c61045103ac23abd0a2a24e742802367c6f3c2d3c9d54373c0dea792e171c8643430501824193c85d1460f82f5d196e065e14ed0b8e4321a13252f0c082f0407a33590cd8866e466fa796419ae066d066f019c01a3e067a068781ac41a3c06ca035701199097c899f02c502ab80bd404d842cc218280b74327a497004c94417a0cc87ff03ffc0d12868a468b2335c0cda0cde06a7034f80d500d57056b0160c0aea8609493f047c4243224dc08ec84120457015d115ce860a0b6b047c421c0127008ec891e022a82a7c573c2e3919ec867c466b819c019ac0d6e068ba00e883685d185a79497855b811f1171ca3424577891c5080c080e044f0227c09060484076703b5808e88cf6433e219f519ae06700339035b81a2e06a506c7813252f4c05d142f52209823e22e39481c8a8f02a4015240ba007c303ea81f680fbc0402020282e580b9a0563435121a8d0d4886a543532335c0cda0cde0338019c80cfc0d0e0346834980d8006c8033c01a400d5006c2034f019f01b1c068c0264a13292a24243844d30269c09a4099f42bb2271848780486424e22e08321a24dc14ec8652240b047c47ff090a8482a8438026a01219126e241f023aa1848124c04600493a416823e2190d0c1404d5064f2907c090c849c023b211540c5c50a608f88643449b814c008ea8a764230024980cb804e6097d04d842bb229b814de2304423b21630320c11f1171ca35d11f62128809480783078b010100b9c04ca4344a1a291a2e868c466b819b40ce00672033f034fc0d20067c035308fb8090c9fe002ac015910ac68adf02b809af821c0149026b411f1171c864351bd88f7047b2886f0255013290d14866d0348026bd09ac8602028e21f58321a19380fdc87d608f8864351dba14701f2c08fe0240883004124a3c102b1a15380a9a0adf02b808e1144fc0cd70264a33580cfc0d6e0407a12f081d48ef8099297a646ed068943452335c0cda1e4f43480182482842e390c86a1f5430101724191c23a951bb013250d128cd7066b019f8469a203e47088cd7066b019f8101ea390467ba19f10cfa866d0338019c80d2006c2068b81a941b1e151202b22158d0ae0054d026c218b814de190608f894780243210e00a48049c026c211d50d20882f033681a28264c33bc19ec0d1f0351015910ac6857002a688c1026c411f1171c8643428f018150fac11f1171c864345eb010644136080f42e8a40d019ac866c4337218080c0a0cd703368337819ec0d1f0350033fc0ab09fe00243210e1058c2e390c868fff05cf818880c460e9e51a288d4919ae06c518ff0cd60407a8d0c2aac04461ebf047c420c0106409928d174338019f028f08c92095404ca485b8d1785c72190d46408b9e05cf818880c460c96064b83b581fac8582119924839328093020d45047c5191015910d4486a543532335c0ce00672066b019f80cf8068c105b880f82432127023ac2a9c303a31fe171ca2a3117c88c010d12868a468ba1a3119ae066d0338019c819ac06780348019f00d4c230142c1080250aca920e0251012900a9a230404d7215c826b429b80a4205244415078945650b8e4264a13292a2417a60251812a916d411f1171c8a8f02a4015240f8607d507d3a158d0b0406a24351a1a9519ae066d0338019f80d5406a8033e08b7c090c8438024e02b9d123c11da08f88937023aa249809282bde171c86435159216084030993803010180c0c080605032603238457284190407a33590cdc8cd7066f033bc19ec0d1f03510359819fe056542a688af1087020b3207d22b1426c214902dac15910d448cd7066b01aa8101e84160af907e940710b8e4321a2f580832080f504d833590ba28cd70301018100fd28d4f02c10575823e22e39080c080e044f0227c1d9c0760423a2160819ec867c466b819c01adc0d170352813252f4c056445eb05d1823e23ffc43ea8867021a012141c7e8724072f010040806047e0240087d90850220444e9068a468ba19b40ce006780348019f009b08a6e0290a20a85c72888844b08d6e46b7a1ae119ae066d066f033bc19ec0689035101b140cf406a00365013252a2421a842f50896408e888b642a68158d2ea215960a0c119a171c85d1511c089310d4486a6466b819c80d90068c10d4217a8264c2e39441285ea031a817a40992a02e02b1a1a250d148d1742a68335c0cda0670033c819e00cf80466045b047485c721b150d8c8d8e46c7a335c0cda06700339019e40cf00d170352819f40992951204bb82f5808cc0563423a2153445b42e392184220002e8a15500c68056342b22153415be22094363236391b1e866d0338019c80cf00690068b819f409b095120537022d823b486a10c8086c843330335d0b64182412ac17a648c009af86b721ae119ae0cde068f81b140d94109542928182826c47fec39142e39410e20c010cd885fd08000a9e0427821bc09540563426521a250d148d17466b819b40ce0067e0693034fc1a9c06c803670339c0d500d6706bb81b080cf80d8e041328744435ca1ac42d40778823e22e390c869e4a045381158438485ad05af0323c0aec860902e8a18b80bd231fe08f88b8e4321a2b58434c048642ac224dc17ac0bcf02f4811d5124c049404938273826028a6f0292832fc64f42e3943040ad610d3015610bd2064348e28640823e22e390c8685541058017450c120bbf42bb22478194e16d61adc86b8504da335c19bc042503448347c0d8206c5068f054482f4c04c94aab01064133e056342b22153415be0570026c229bc0a4a64b61ffe078c07d7206d8321a3ffc42b28ec703c603eb8191e074a47e727fec0ef0842802d2885b119ae0cd60407a209c0b784746171c8689036081b142a2417a60264a174517ac05ea02b1a31fd0a9a18ba3f5e90954304814940c5006660cad213c4211010a02f3e8cd6466b81b150a5c2e390c86924a48d503279196e063240d105a510648851140e4207710658834d00243ffc1dbc0776039f21d441dde93514c64070a901c283450d128d17466b819c019ac067e034d019f0101e882702d2811f1171ca0ed42368806428f0048642460127008ea8476445f01060114c045402b1a15300a9c05d142f3083b908cc7ee4f9f42e3d0b7805c54385238591c2e870c4386a367c0da20da6036a01b581b3c0e0f038701c681c1c0daf071781bf041e220f4107fa2a58152e167241f8102902191f3e85c7a3ff808a4076803b5216590bb485e1230d07b24a24a14547bbc191116be05b10b290fff41c90fff02de017150e148d9f06cf0383c41c620d442228e7f85c7a3ffc152c0a970747a1dd9166e859c5062a11180c6208be04bb01eb10a5814264196103a1ffe14441d2d0b8e4bd3013250ba284bc1016880f87ff8511039ec3ffc0f0a07c50a22074685c7a2a58152e07bc446b059c85c721a890d4c8cd70339033581adc068c0bcfa00e8264a20bc08ea8937416508b62927049c090d052409b10b8e4427821bc095405634265215500d12868a42e8a335c0cda060906a70339c0d500d7705dfa2b58104c858c0aed0d6e435d2335c0ce40689033885e7c101e84aa09950b8e4214015950ac8854e0f27a335c0d1204c945eb01064c964160840308422021405e7d19ac8671466b819c80d8a06ba02d2881d040de878c076f2702d145c1b320f050fae03bb2702d145c1b320f790fff1036251103a543ffc28881f070e05873e82e8a3158320c11f1171c8ffe07ff88088407007a6077f81ca40f50874143d523d390940066a02c105804401286a24352a1a9919ae06700339019f81a1c06aa06b7019f00d181d121003a5e783cf48937023aa11d9117e049404930203d082204c8425f22f580bd015fa1ffe04ee100c01cc80ec2078a03ea01fa10e9284a03c7320060c870b8e466b219c524948cd7033901a240d7417a60264a17a82e8c807909dc20180f7907e887ff03ffc0f50874142c487aa8f13178685c7216082c022009435121a9919ae067206b701a302f4c04c9426521745095441b6293c483e194e19063ff61dc2291686453fed049204871f3e8ff0012190938442620c28d9e424c1de8841b043082d41444883502e3d0ad841de3fa25e1a171c95124a45a1a251a2e943543328335c0ce00c5706b7036380ba286320c810cff4b6f019f919fe8cd7066f01a240d70744a126e046108eb0cf6433e2335c0ce00cd606b70345ce8941070106e285e171e864442b610808b24a190d0d128d17466b819c01adc06c806c705e04193c8c6723f50ffe07ff840490cd40e3743a723bdd1b4c06d220c30857081d0a2e028c01464a0ac11b43f521fb43f63066d19ef0d9f1b5d0ffe07ff819a8fd5c16f8106c79fa3a7e2e3a0e20461a28ec902121591e1e0e9d0d6e0ba3047c42c1058043cf410d20fa5863890d4486a5466b819c00cfc067c02432747809380514023b2229c101e91083f250516051787b08fa807d813f0e947646cf21b491b3e0da60385038dc20247cfe1ffc0fff03a721d110cd40531028b016f808f88fff035121a8d0d4a8cd70336819c00cfc068d034281a400cf80486424e011d908a808a7048f01234091c07434c86a16940a9c05c5425881c352f5406d60da60741823e23ff80f428f2f433506dd136948515035121a951e5c8cd70338019f80cf81793090d06434fa3069390ccc0ca60c830d8e4c0ea19c0080006a536070b8e4321a18240c141a3f4cff120288a9991482df191487ff03ffc3e6c8ff643a6a19a80b1209e732330fff0f31214380a800542029e07b890b021ee60f7927c8d3cf41eea428b07c950b121ebf0e890ffe0f5f87c087ff03ffc3e381eea428c83bdd0b121cfa0c868ffe0f83a16241dee8a2e028c01f010f7293c8442785e7d084a1acd480f219140ccc062a0d3b0148c0b6864a20c868fff039f228b80a30074443a1a4f21109e179f466b26b35264a8cd70322819980c541a76029181538264064a21ffc0fff0f7681d390b081d261ffc058902c287ea87ff03ffc0e8085890f430ffe07ff81fc50b121d2a0b7c0fff0f1d07b193c641d2a1ffc0fff02140580435ee86a24352a1a9919ae06700339033b80d540d6e0360019f00d181d120e6d8110015ee857d45530c268f5827acc1ffe1eb5428b07af93d6285823d790fff0f1907448f5b23359264a9acd466b818a0c8fc7650321c3ffc3c641d021ffe1e7a0f19074987ff07a09098a1e760f3c23bbd1dee85820321a31d83d300772428a83b993d3c97f843228319c90945278241c080f4c9c0335922ee6cca13de191443852385d0e188d9f06d301b501bfc0e0f038d01c781bde0e2f051b211b008821b014911019443024863124250fff0f3ea14643c641cfa23a064523cec3b7e0b04644e3a3c121a0b0474d622ee19fa1ffe073e428c144f833ea5fc10ce4066506338363c32041a100d1204b209911e6432290a9e043781158095c047444132495867bc1c293c801c321ffc0fff0f0e878e40e9c8749433502dfc0b0878ea171c8cd64338a335c0ce40689035d052cc2f4c17460ce0345e171c8cd606b704c18407c130c286422b810de04aa23a9179f0407a2a782b1c2e3d187e8c3e42f0191c86cf81b500e1c071a071791c088fa8e378f1891ad8f0fa19a80b1205be3c650cd70333018a88d5c44d11b3e070a3229056c0207236791b3e06d9037d06d2c21e410a02c928689468ba335c0ce00cd6033f019f0bcf43ff8088a1faa1ffc0fff0577816083a6c07f103a7277c90a881012438d238d91c6e8d9f0368836980dc406e9037401c200da41dfc45c7a3ff83be60ef74e9a81e8530ca85be05e302659221477d21ffc1df3077ba74d40f42910b0266a16f82db074ee0b5058da0b4a7796099c84cd425a1026838d238dd1b3e0da6037481b48885c15191b3e1bea0b503bde3b1a85be032223ff83b1c1db94299024b814ce05310ee781e853a6a0ef7447b21b891b8e8d9f06d301c681c2e1d690ca1186545ff019113b92065043289d75838d238d91b3e06d1037481ba00e1007190c32a2e3d0ba40bc6031d026593024842109890b8f432223ff83b220ef74e9a81e85092c113446cf81ba40df4070a02a32170d0cb204410222043750da086d2436aa1b441b4c06d60374037fc0e100e37038805b690ca085ed031c0176909880bc6132d1d68432285fe0c71411a011ec91350dc50ffe3b170ffe0ec3a43493a6a0ef7444b9c0b82df03ff83ac486510eba875d91b4c06d206e381ba82c6c0ef74e9a814500f42910b0d1287c08e91064487ff024b80a6207c0428806b343ad00ef7447b2371d1b4c0e1702db05c38c08a2a9c2ffc98250c0e9c2b84b385da85c7a19111ffc113446cf81b880dd21636077ba74d40f4284cd424b011040888040e43692752d1b4c0be6071b865b10c7019420da086d106ff81c2030249c0e156d0b8e42a904308215291f942a7019c524948672031a1146822081110381c13120e1a86d60df9066a3a0b047c4214028982c021af7435121a8d0d4a86a6466b819b40ce00672033f01a140d50067c03460746c243437dc1c2e0546432c85c3850f979983852443c70bc127008ea8476445381150123c048d0407a20bce8642e392aac14b3027686e64407c385c2e2c2e39099284c84277012c90a9c05dd15dd047c4321a3ffc397e85ad02d702d7811fe074a42c48279c22c80778428a073410d4486a34352a1a9919ae066d0338019c819ac067e0355035b80d50067c03460527039aa912403cea736c101e8a9e0573a1040103e04ca429c0476855382bdd082c04150264a14e023ac1135087a0436057ba40f8573c6c8836068cd643362580519ae066d02140353c1aac079d489201135087a0436057ba1570573c11f1171c8fff0d6806bd837b21c54039f2644c372e10d203a0271fc36441b03466b219b10cdc86714b00a492919ae066d066f019c808480cf603420347c0d8a067a067f834780d7404864d99012700e88846602988239d114c0454048f01238091a07434c86a15380ba284b10cfca18c82f5406660c9421d05189e09660527814090a8c86f443688df6823e23ffc0d4486a34352a335c0cda0670066b019f80d1a0d6e034281a400cf80d8e0a4e012193856049c03a2211d90a6208a7022a02478091c048d03a1a64350a9c04b10bd501d05149e0546437d237dd1b3e0da606cf01c380dd446fe1ffe1c29435121a950d4c8cd70338019c819ac0d6e06c701a300b7c05a80234063b50dc48dc746cf836980e340df7070b8170d385607444298870bd13ae10ce44ef813c42f3e074243a0a1329095445160c889a8f42a3218e0a26c5fe12f02603e171e8fff0e03043480e8085be0234063b50dc486e446cf81b501b3c0e0f03870389c1bac10ac0266a1339381c05da42f28103933d2897f0210999285c7a2f9c17cc604a0b7c05a80234023d92226171608f88b8e47ff813142408120e0407a33590cdc867149252335c19bc067203188347c0d8a0cff068f01ae83664048643a2214c4119e18ed437126a3d1b3e09df02788373c0dea0e0f03a0a14310a4804380bd5225580ba285e60261a10840b7c604a0b1209e70d7d8459036e89b970dd384810241c19380407a33590cd8924a466b819b40c6206890362835580d6c06c40d9902cbc0b7c044403b8a13b4171c8ee64298811b0375a05d14637219940c828bbe04c7a25bc0b4a050c42e2a475437ac2a980c20063202b022ddc087a40f2171c86a243532335c0ce40cd606b701a302f3e044403b8a13b4296611454265212b42e8c11f1322604280b0086bdd0d4486a34352a1a9919ae066d0338019c80cf2067e034281aa00cf8068c024325e7809380475423b21199114e0454048f01234105e0aee4264a13210a9c04ee0965047c476fa644c0b7c1b4a435121a8d0d4a8cd70336819c019ac067e034681a140d2006a8033e05270090c9799024e03cbd08ec8531045381150123c048e024683cb915dc85a502a7017150962070d4bd501b580f2a86fc05278546823e26c8832701b03466b219b10cdc960149252335c0cda0cde0212033d81a9e06c5033d035580d6c0cff02432127036620f2f4bc09acd823e22e390a0604660473a2478091a0aee42a7015700ba2843d05e7018c816ee40f2153c084e0acb047c45c72190d36068cd64336219b924948cd70336833780d080d1f06cb81b1019fe0d1e0365031b9090c8c9e42e401490087005b40333019592f54862a0963149c0901880f8322219410c70192b4c092309c55b444902386044d424c1ae8890217fe87ff8289c0a200514086906b710b12112e077323b7d0a62112408e1811350a8c9ae046cf81c38222a86ea46d30385cc3841b64220c982b02ff190483a221d010e7c88cf0c76a1b890dc88d9f036a036780e1c0dd6237f0c0f024c1aca8d4212128321a19b93014492a171e8fff0ca086aa113ae10ce44ef813c4144e1a7603a121d0534401212431886a100e889aac039f263b50dc48d9f037a837f81c1e050c42df0604917ce083f156d04280d1fa580432804516171c864347ff8699c0e808a270d10069d8242486310d4201d11351e18ed0d2ea1cf90c1204ee0214068fd2c0206a24ca00335c327067ee0dc48dc746cf836981b6c06f1037a81c680e3c0df70d3f85468321a319c27768c9e4b6f979f832221431142c84f64294020f80ca0992b4617044885c72190d0c100ca60333019050d8a8d8e466b819c019ac0d6e035285e7c296817461ffe1a0f4268868c034ba8510028a01d110e7c88cf31db064347ff8688031da073e4d27232980ccc064146c7260750ce00aa7021201a942b242e390c868ffe0d1fa1a890d4686a5466b819b40ce006c806bf83638193c9a31182d1a3c4553810902b242e390c86981d0bff219b92c028cde042701b2833f28c9e42ee1429837121b911b3e06d4038703758215804ce4266a259cbe8c685830228aa70c0726001153c618a1ffe0468039f211b00e889a160c08a6811154e054e30c906434322818202ff013250bfe22a9cbff43ffc0e82860a0304865a133aa99da0cf1067a4340099db45c723ffc08d819ec0e890fff0cf819d883512335c1adc06c80aa905d185c72190d101e98250c00219b90ba28cde0319180885c723ffc31da073e4c08a2a98154e64b20dc48dc746cf836980e1c0e2e0856061e861b02238081c8d9e46cf81ba409d4133608d01cfa1ffe05100ceb07448447040e844711be87ff866950bfc10ac461b01c391c3c8e1f43882367c0da20da6036b01b880dcc06e9037d038f81c6e06d502a3266d50a240510028a01d0d0e88873e4467811e1204c04fd132d040e44138235c0b7c064447ff820f8132c896e4294013f40ca08478033221cf90c626002331a8d9f06db0383c1c4e0496024c81121107e083e0266a1ba91b4c0e2e0cc9061e85c7a19110cc00bdf0c310b8f4cc70186117be604a325c1912171e8fff037101ba40df006fa038a81339099a8546430f217c432f407444cb621440084019730894073e832224099098004b402072295932d21b42171c8fff03a2265b1104e18250b2318008207213112fcc1b42193e423632a8195f46cf836780e1c10ac0310238b91b4c5fd20e140715061f2188121588bf7070f21b440e28061842e01914824c82238329c10ac03102459838ac19110e1c8e1f46cf836980df4070a038a838dc0a8c85c4461f21964a4c41624c9dc1000095417fe48cd04ca889a8715889a2367c0e1461c21adc86ba466b819c80d4406710407a4810154e18ba1dbf06603025062e0c8318250ba3064443282411c3324190d0c8286c543632335c0cda06c803660195864f419988d5c1fb50b1263560c88856c032c060e8835238bd093206d40386016942e2c15482184184742b2218d02494527221648aee4553858d46a7c2e390ba284b146b72335c34246391312e0b8f47ff0616830be858903e703fd80bb485ec02f682f78132c86e943752367c1b4c071a038f037dc1c2e101231d905a811ed0644424c012640a8c86640328219640b4a170e31c016e230bf149c090197fe87ff063191fec866a083521c551c5c8d9f06d3036780dd45fd61ffc07f24c2d219a80e1c91d53123070e470fa367c1b4c070a071b8404881fc367c1b3c40a6171e84890245062c40bb4870e470fa367c1b4c070a071b84048c38452702b241608154c06aa035a81af80afc8bd7431a0b7785c7a19110bd805ed05ef026590dd286ea46cf836980e34071e06fb8385c20240498024c815190b888664289b06280c830b8f47ff01769215805fc0fc9070e43882367c0dac06e9036a97f5832222d7c0b6017121ffc0589058787e4868f81b1409b48a6f0c81047c4321a16b416bc076203bc215d51a9e98740d51047c4321a14700a3c075903d2a3b9d09b28d1f43482335c0cda0cd6035197fe82d2903f824a848686a7835980b6a2bba171c85d14c2e23158a57c1b880da46016226a615e3000980e4633821382ff015961ffc0fee08560fef85c72609c2e8c3ff80fe010ac0fe50ffe037d01c280e2a184e47fb23fb90cd4058920d50ffe02448122830900fef4b7110ac82d298468bf998178c208610c0930151a2024912d1c6f0b8f4322229fc14ee0441024c8170d0cb2040e436821b490daa86d106d301b581c7c0e370388019410bb485ec02f6866482b6026d821e419050ccc607e23540c56303f0d6e435d2335c0ce406a2033897fe8321a43a0a1541b151b1c8cd70338033580d4a5ffa171c90c208b1a5ff90a9c41ce0b4a2cfa2ff897f8463392028321a203d3000866e4633833780d94327a0ca085bd0cc90ffe059f8168c2c8e3bde09d01342249412020407a5270ae3415910ac0949c42a713258bc70643838aa5fc87174409c4cb41ba887c415488894367cbf2c335c8e74190d19ec867d466b819c81adc06c806c797878338067c8bcc9015836886e886d301ba82fa21336171e856c2f85064346b721ae119ae0cde03420347c19fe0d1e0365012c4202a8c9e421c01828bd542e3d1b3c070e0207213082ed4293c12cc0546437d237dd1b3e0da606cf01ba828ec133a1b3c86d546cf81b580e2407150388018380bb48c270c3d0d6e435c21ae919ae0cde03390347c0d440d1e033881585154e080f44378136909b284ec133f0420081d04ee04ab04ca86b725e5119ae33da1edc85112f1f084f20f1047c421405e64090c846028ef049c023aa11d908c408a7101f14f1424e0115023b42678272c593847b458ac7b741a890d4a8cd70338035b80d900d8e0bc08c9e827701329099289560255130585c7219980c808641431a909985c7a15b00e080705038702b5c0b00855a0bb5043e023216f08bb205d8c088807ae4276812e00a5804c94344a335c0d1a0d2604cf010f427241f250b120a670baa02e3d0e1c071e0823817690b8a8c270386219910da805ed07178c3f86cf81c280b7a17160b0415620b46077a451703dfd2e52844a282b0b8e4ba1225dc260a85d14b22a35b919ae339a171c8643492d8203d19ac866e4338a335c19bc0672034481b140d9406ba0264a32790ba285390315018d431f413b4097004c9492d858d4344c2e3d2dd816f50b7e041842e1e8d9f037605b8d1bbe86d1036e81c58089a861e42c303078185c0c2703f421eb90bb484ed025c02ed82dfa1326171e86dc06ef01c54089a84e1430f2161809500c1e06170309c0fd087ae42ed213b4176c04ca485993df86cf21b491b3e0da606ef01c540dda5b76171e90dd46cf2367cb0cc1c78b1a433580cea080f4553909683872387d0e208d9f06d301b581bbc06ed036a85a5827041c410dac06d521bb06ca466f066e827021879185c1342167c8441229308d7081d0b8f437101c542c6c9061421481b410da486d54368836980dac0dff0384038dc0e2016c44306045d8b5e4191108d005c1022282258187c922203300b3e85c7258cc088807ae4276855582948132a0c8885a303bd25a642d548d9f037101b98096c167e4306963b8322236780dd8071a08308194108d005290306823d91b8c8dc74368836981b9c0ddf06fb964d85c7a17480c185a56293e103a171e86444b35a2f182cfc8d9f06cf01bb00e3410610328211a00a5208f646e32371d0da20da606ef837dc137c8546429904d08371037780df407150b3ba29dc08d0590e0a8c84e144df259b120c2844c0369230f91b4c04e9037684d0849708f68b2fa367c0dc40715030f218810b0c0444030c21c510da206d02c6f064446cf0389c0e34106103282556908d0052902c3023d91b8e8da606fb838b80a8c906f0c3d08ce081d0546429901340096c26fa09da04b80993139011ed06350ba30957054f082683222151911ec85290830a19410da48da61c6f0650471ba36980da41061023408f68981080f82e086648344a1a2919ae066d06b701b201aee585614cc19422aa2077a449f057c10b02058602c401fa11f8c95f60b00854992c3853b60ccc062a0c8304ed02652255c8a2c1b981bbc04e145e304b685c722e3d0c8686444607818300c1a05da432821798196c05d1464f212b00a9c062d177f0957020721329088452d6171c8cd64338a335c0ce406a2035d015950ac8854e055305d18344a1a3119ae0672066b01a98a93455b4121c15ab4adea418510bc042906cf21b410da48da7436aa3f191b3e06d106d301b500dac0dde037c01c540dd006f6038a01bb41c6e0de603880404809ec15c503d4254490d12868c42228335c0ce407e8466b01a980b045486153c1596171e84440222813400fd095bc4adb217b0261c567caaec2e3d0c889161031024e3c0c1a477a171e864442f6017690c30940a09c7a19800cc40f7f429f050a8ac7055691b3e07150ab4a36980da406f206f70387c09ec159e42a1116485c7a30fd187c902c02f003f190bb48bde02f6810390886041e03f4250281efe8a2e142f0b8f4830a21781b3c86d043692369d0daa8fc646cf81b441b4c06d4036b01c540dec0e3706f301c40202404f6061fa30f90bc005da45ef017b4088a0496024c01fa10a1a140a1eff08270200055a021be0e372ab31061442f036791f8c8d9f036e011242aaa844403d7213b48a2c555c8b24182814be327a0e3411644809028b89b8c13b489ec113510bc04452a5f0632193d0b8e4a882148808a8049c023b233d919ee867c466b819b40ce00cd6034b035b819ce0698068b81a942a2407a84a93054812a5a080f4413844c4297605d142f3052cc0f5c8c2f0a7601fa1293c3f1a171c89570a70021b809f885d142ef082682c0816180b1007e849df0fc689de056585c72546c2a0a080f4a7005d185c72209c2262150e02e8a12b0099084fa44bb04f58277012a42654534429e253de171e85e602ed2183022cc0715061f2404921be38de095804ca429c814d818ae06414362a1b1919ae066d066b01a60101e845609f90b8e4a7701745095804ca427694ed823e21ae1297c532e296604440f5d0b8f42ed240b00c18040e46cf21b491b3e0da6038a838dc2024188212ae04560265213210a70053604bb811d919ec8cf7466b819b40d2c0698027a84fa8344a345d29248cd7033801158a4b435b90d7086ba466b833780ce40cf6067f819c4202a880f449b8115823b452b119bc093723390b8f45db012b00bb484ca430a813b43d742a982b2413b4097413261b3e0d9e28f70bbf4363219b46bbc35b90d708cd7066f033d819fe0475445f901584ab812b083a41484a50421fc4e7412a426d41108268416089024209c20741090109c203e0c8892c206170650883e8b8f833f019f0202a893708ed0689468ba335c0ce00cd6033f019f0a3d4190d0a4204ee0254813290d12868a466b819b40d2c06c8034c013d4193c862a13ed0856081d0836081d080f480aa22fc126e11d60854103a18de176a171c8c670284a18f912ee42d218ce327a171c8643466b035b80d90080f42e8a327912ae0c5703330148c177e8656435e23378366c2e390d4486a34352a1a9919ae066d0338019c81adc06c806bb836380d18132e0ba30a2e272314430c8906590ca10469081d070a4a1d8e178322228f8147e151a205813530ad30488252706e246e3a367c1b4c071a070b838b820c017161b3e0da606cf0371c20c2111e11ed14300c8705bd0ca1062c02d081534a1441a251a2e8cd7033801b201b1c0c9e4332864189d694258216040e886e05d18321a5064235406414332832790d9086ca466b833781abc06ad260f06c5498586c686338182064f43ff81ffe13914211023bc28120fef43a7241851b3c8d9f27530582279113a8041b04eb120c28d9e46cf81c280e2a13ff09a88f3e89fe84d447b7440fc0fec0e6703b281e380f9207ec07bfa3f190bf40492023e210f4088807ae4276812e00a5804c94344a335c0cfc068d06930121909c8899e4268810e08cbc17b02ed42e391adc06be02e8a18d4154c4d9a0a4204ee0254813290d12868a466b819b40d1a069004cf89ae8277012a40c1404ca432b2445834544eed0ccc062a0320a1b151b1c8cd70338033580d4a0565490202a78407c2e390c8692124633818d4193c86c843652335c19bc06a2035c015950a9c17460c6c4e021ffe0e9748b301c289a8c19111ffe085e021601d181d2e874d074f810391b3c86d2436aa367c1b4c06d6038501c541c6e071002e2a1719205805c026a1048926f5046a081d0b8f430601881178c26fa171c8cd64338a335c0ce40689035d0263d095817460b78044323a3062c02a68472c18fe8b1f422c91a887ff04dc51fec8fee4835238bd093206d40386115d87ff03ffc26d80fef494c074e87ff84d910ff292981d3f04fc4537863e84bb8bd7880b06b887ff84cc00e780e7e03a283a380e940e9743a6038fc0e80874443a1a4d500e9085fa268f0b5726a5083f081d134f02df05c58825862083852385d1b3e0da606cf01c380e04102c24c70fff0234016a0092405be02e2a1c291c2e8d9f06d3036781b8e0479421e82298081c8827044701d0909da04b8029604b2890fc11a097dc18a831f4190d18ae04ac05dfa13290c100539064f2319c31f42e390ce2924a4339018d48a342e390c8686a206bb048100ac0880f4553019b90ce2924a466f019c818ce06ca035d032790ba2862a032a812b05dfc335c0cda06ac06af82c582c6c15582e8c2e3912ec097720e90cd719ad068943452335c0cda068d03481070823e22e3925368b3f094c01fd80ff00e6703b281e380f9207d803f603cf91efe8f6e4966a18f40bf405f802fb017451adc8d6f435c2124819ae066d066f034bc0d640d27067f83478090c8522059781691087a0444022c01eb909f884ed025c014b090a44951156e1135257d047c44ab8496d109e086e02642121923361a26171e8c3f43102185484bc1b700dc407150226a11e5087a044502208111009320436045301eb9232e840e4276812e00a5804d103682498424b606d10407a37fc0e100425091101325167c868943188335c24a4068d215d1299494c078e8948a16a0949c17150b8c85bd02db0650824c811048e8c2e390c8687f603fc0399c0eca07c903ec01fb01e7c8f7f47b7249550bf005f602e8a35b91ade86b8466b819b419bc0d1f0693833fc1a3c06ca0249040550a44043d0222811100fd087ae4276812e00a5804e444e7226790c2204a9021c032790c14136a0ad28559081d066c4337219b419bc0d27068f10ae84ab82a78109e04c848e9082683368ce7892403f19226a47d21a4c8694466b833780d120d370264a1050284c335923624832171e8644455b844d11b3e06dc038a81135169c043d02228126408820444021b01fa1232e8582020721b410da486d54368836980dac0dff0384038dc0e201222059f218c42424865103282198018de1154187d0b8f48a48473055b4203d19ac866c43372335c0cda0cde03448349c1a3c098f4272212a44cf448082408120c0407a2a78109e15960c868cd643372335c19bc06c5036511fb83328c9e821282a9c2b24190d0d4486a5466b819c00d900d8e064f21994320416080aa4116348cc056486d30e1f85c7a19110db807150226a10f408820444021b0465d081c86d2436aa36980dac0e370388040b0187e86204306818300ca08c270bb504b8029609ce860f85d18344a335c0d1a0d26215d0d9f0e15082642652459c673c171522cc1c2a0b6c411e0cfc121a0870121a0be030fe1abc8d5f466b819b40d9006c6235d0665223b0546437d244886fbc14e8320442b08c3442b0885c10391b3c86d0436aa367c0da206d60374836dc0e2004484856025f8266c335c0ccc06c50c8111aa212b0d9e0447840e836286418333018a4320c1b151b1c8cd70338033580d4a117f101f0519227905a80f1d05a802d48fc6866b8d6e867f8486866b867e8346219c835342a7883c41ea10f5c8f7f4290813b80952052c025c0263d0d12868a466b819b41a4c069004e72414c26d42e3d0c888620461fa18500c2c426222d01a2a084a05550ac70cd643372335c19bc06c503651095866b86c582f305da85c7a191121580620461fa18500bb48c1702f281941099c871a46cf86e9833686908336868a86cf83678207411a08ae416080aa41582171e864443102456061fc2d582e2c44d11b3e06e205a708f6832c0194114ac8c27030605da8322212680cc20546432c06508322229dc14ce06504306865a85c7a17b855b414304f741ae82e8c1a890d4c8cd70339033580d18080f4212812e4264c3ff8121c112e07f703fbd0882113346cf8367886ec441921588710420721b5836ac1258895c36980da44376224e8d9f037102d5847b41c68202405a8223906dc436f2367c1b4c070e03751115820f040e83330c9e847b2371d1b4c42b60e2086d6036a9029833686cc8856040a0266c422c70bc1450084810c20ac90d9f06d3036780dd404cd4260040e8453847682120118c23ac15b00db206dc037481be8089a84cd426721260204e86d2421e23698136c436e204e1336171c90c202b1a1090109c080f466b219b90ce28cd7066f019c80d8a06ca035d109e85c721b210d948cd7066f035d80d7005d143048bbf86d301b48207411042074182032b438dc2024151a171c86b14865219b417de05f506b785d187ff0433909e409e70f430ffe07ff81d3913cc1d020d6086b1466b819b40d8a06c9084aa199832042e390c8686a24352a335c0ce00d6e036403638212a8646213b0c7f43380d8e833686c6862b85d1866b86898577215810d50866d0d47099e09c90e17207f0b8f45fb817f82ed42e390bf40a2702b021a890d4a8cd70338035b80d900d8e084aa19980c808641431a018a02e8c1941182e176a12ec106a171c86434847832790c44062318ff066506330640836881c5030c436986e3c2e390d548d56466b819b40d440d6f02b0217d417de1746195c0bc70c1d104f1a3f056a42b4a17900be0176a19ae347e084a203e187c8c3f42f0060e8407a17450ce286720d75099f09ad05320c3104ec09cd04bc101f0e270222061885c7a19110c0c0c0e187d047c47ff01f340fe2121a0b6c41160852103a0b8c8620461fa32bc0cc219420d4486a3466b819b40d5406a8057b22b99183c41120cda355a0cc6151a12ac26ba19ae349a08f8878403c60486865786508338880f8407a19c8338c19110e3405c00ca10c0f187d047c47ff81d140e94121a093217160a9c0aa62075057e42b68afe823e22e392068048643f703f982e8c2e391f2c0f9e0ba305a802de05c5823e23e381f9c121a171e85fd05fb05da8221840e86cf020f820742e3d098004c10207217690daa86d60e210442081d047c47ff01f340fb807f10407a12190cdc8cde19ff047c43e481fb0243419111ffc100807f703fbd0ff207ca03f6833380cd019420c888ffe0667819a40cd407fe03e701fc81fec1942

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14585 18680 == neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14585 18680 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 0 0 [1, 2] (by decide)), (m.upC 0 0 [1, 4] (by decide))⟩, ⟨(m.upC 0 0 [1, 32] (by decide)), (m.upC 0 0 [2, 4] (by decide))⟩⟩, ⟨⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩, ⟨(m.upC 0 0 [8, 16] (by decide)), ⟨(m.upC 0 0 [8, 32] (by decide)), (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 8] (by decide)), ⟨(m.upC 0 1 [4, 16] (by decide)), (m.upC 0 1 [4, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [8, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩, ⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), ⟨(m.upC 1 0 [0, 3, 17] (by decide)), (m.upC 1 0 [0, 5, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 1 0 [0, 5, 17] (by decide)), (m.upC 1 0 [0, 9, 17] (by decide))⟩, ⟨(m.upC 1 0 [0, 9, 33] (by decide)), ⟨(m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 0 [3, 0, 10] (by decide)), (m.upC 2 0 [0, 6, 10] (by decide))⟩, ⟨(m.upC 2 0 [0, 6, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 34] (by decide)), (m.upC 2 0 [0, 10, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 34] (by decide)), (m.upC 2 0 [0, 18, 34] (by decide))⟩, ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), ⟨(m.upC 2 1 [3, 0, 6] (by decide)), (m.upC 2 1 [3, 0, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 18] (by decide)), (m.upC 2 1 [3, 0, 34] (by decide))⟩, ⟨(m.upC 2 1 [0, 6, 10] (by decide)), ⟨(m.upC 2 1 [0, 6, 18] (by decide)), (m.upC 2 1 [0, 6, 34] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.upC 2 1 [0, 18, 34] (by decide))⟩, ⟨(m.sepC 3 (by decide)), (m.upC 3 0 [2, 11, 19] (by decide))⟩⟩, ⟨⟨(m.upC 3 0 [2, 11, 35] (by decide)), (m.upC 3 0 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 0 [1, 11, 19] (by decide)), ⟨(m.upC 3 0 [1, 11, 35] (by decide)), (m.upC 3 0 [1, 19, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.upC 3 1 [2, 7, 11] (by decide))⟩, ⟨(m.upC 3 1 [2, 7, 19] (by decide)), ⟨(m.upC 3 1 [2, 7, 35] (by decide)), (m.upC 3 1 [2, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 11, 35] (by decide)), (m.upC 3 1 [2, 19, 35] (by decide))⟩, ⟨(m.upC 3 1 [7, 11, 19] (by decide)), ⟨(m.upC 3 1 [7, 11, 35] (by decide)), (m.upC 3 1 [7, 19, 35] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩, ⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), ⟨(m.sepC 4 (by decide)), (m.upC 4 0 [5, 0, 12] (by decide))⟩⟩⟩, ⟨⟨(m.upC 4 0 [0, 12, 20] (by decide)), (m.upC 4 1 [6, 0, 12] (by decide))⟩, ⟨(m.sepC 5 (by decide)), ⟨(m.upC 5 0 [1, 13, 37] (by decide)), (m.upC 5 0 [1, 21, 37] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 5 0 [13, 21, 37] (by decide)), (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))⟩, ⟨(m.upC 5 1 [7, 13, 21] (by decide)), ⟨(m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)), (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)), (m.sepC 6 (by decide))⟩, ⟨(m.upC 6 0 [2, 14, 38] (by decide)), ⟨(m.upC 6 0 [2, 22, 38] (by decide)), (m.upC 6 0 [14, 22, 38] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)), (m.upC 6 1 [7, 2, 14] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩, ⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 22] (by decide)), (m.upC 6 1 [2, 14, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)), (m.upC 7 1 [6, 5, 3] (by decide))⟩, ⟨(m.upC 7 1 [6, 5, 39] (by decide)), ⟨(m.upC 7 1 [6, 3, 39] (by decide)), (m.upC 7 1 [6, 23, 39] (by decide))⟩⟩⟩, ⟨⟨(m.upC 7 1 [5, 3, 39] (by decide)), (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))⟩, ⟨(m.sepC 8 (by decide)), ⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 8 1 [9, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 0 [11, 13, 25] (by decide)), (m.upC 9 0 [11, 13, 41] (by decide))⟩, ⟨(m.upC 9 0 [11, 1, 25] (by decide)), ⟨(m.upC 9 0 [11, 1, 41] (by decide)), (m.upC 9 0 [13, 1, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [13, 25, 41] (by decide)), (m.upC 9 0 [1, 25, 41] (by decide))⟩, ⟨(m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)), ⟨(m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 9 1 [11, 25, 41] (by decide)), (m.upC 9 1 [13, 25, 41] (by decide))⟩, ⟨(m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)), ⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 10 0 [11, 14, 26] (by decide)), (m.upC 10 0 [11, 14, 42] (by decide))⟩, ⟨(m.upC 10 0 [11, 2, 26] (by decide)), (m.upC 10 0 [11, 2, 42] (by decide))⟩⟩, ⟨⟨(m.upC 10 0 [14, 2, 26] (by decide)), (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))⟩, ⟨(m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 1 [11, 14, 42] (by decide)), (m.upC 10 1 [11, 2, 26] (by decide))⟩, ⟨(m.upC 10 1 [11, 2, 42] (by decide)), ⟨(m.upC 10 1 [11, 26, 42] (by decide)), (m.upC 10 1 [14, 2, 42] (by decide))⟩⟩⟩, ⟨⟨(m.upC 10 1 [14, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩, ⟨(m.upC 11 0 [10, 9, 3] (by decide)), ⟨(m.upC 11 0 [10, 9, 43] (by decide)), (m.upC 11 0 [10, 15, 43] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 11 0 [9, 15, 43] (by decide)), (m.upC 11 0 [9, 3, 43] (by decide))⟩, ⟨(m.upC 11 0 [15, 3, 43] (by decide)), ⟨(m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)), ⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 12 0 (by decide)), (m.upC 12 0 [13, 14] (by decide))⟩, ⟨(m.upC 12 0 [13, 4] (by decide)), ⟨(m.upC 12 0 [13, 28] (by decide)), (m.upC 12 0 [13, 44] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 12 0 [14, 4] (by decide)), (m.upC 12 0 [14, 28] (by decide))⟩, ⟨(m.upC 12 0 [14, 44] (by decide)), (m.upC 12 0 [8, 28] (by decide))⟩⟩, ⟨⟨(m.upC 12 0 [8, 44] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), ⟨(m.upC 12 1 [13, 14] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [14, 8] (by decide)), (m.upC 12 1 [14, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 44] (by decide)), ⟨(m.upC 12 1 [4, 44] (by decide)), (m.upC 12 1 [28, 44] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 13 (by decide)), (m.upC 13 0 [12, 9, 5] (by decide))⟩, ⟨(m.upC 13 0 [12, 9, 29] (by decide)), ⟨(m.upC 13 0 [12, 9, 45] (by decide)), (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 13 1 [12, 9, 5] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩, ⟨(m.sepC 14 (by decide)), ⟨(m.upC 14 0 [12, 10, 6] (by decide)), (m.upC 14 0 [12, 10, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 0 [12, 10, 46] (by decide)), (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 6] (by decide)), ⟨(m.upC 14 1 [12, 10, 30] (by decide)), (m.upC 14 1 [12, 10, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩, ⟨(m.upC 14 1 [12, 30, 46] (by decide)), ⟨(m.sepC 15 (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 15 0 [13, 11, 31] (by decide)), (m.upC 15 1 [14, 7, 31] (by decide))⟩, ⟨(m.upC 15 1 [14, 31, 47] (by decide)), ⟨(m.upC 15 1 [11, 7, 31] (by decide)), (m.upC 15 1 [11, 31, 47] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 15 1 [7, 31, 47] (by decide)), (m.sepC 16 (by decide))⟩, ⟨(m.upC 16 0 [17, 0, 48] (by decide)), (m.upC 16 0 [18, 0, 48] (by decide))⟩⟩, ⟨⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [18, 0, 48] (by decide)), ⟨(m.upC 16 1 [20, 0, 48] (by decide)), (m.upC 16 1 [24, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩, ⟨(m.upC 17 0 [19, 21, 1] (by decide)), ⟨(m.upC 17 0 [19, 21, 49] (by decide)), (m.upC 17 0 [19, 25, 1] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [19, 1, 49] (by decide))⟩, ⟨(m.upC 17 0 [21, 25, 1] (by decide)), ⟨(m.upC 17 0 [21, 25, 49] (by decide)), (m.upC 17 0 [21, 1, 49] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)), ⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 25, 49] (by decide)), (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))⟩, ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), ⟨(m.upC 18 1 [19, 22, 26] (by decide)), (m.upC 18 1 [19, 22, 2] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 18 1 [19, 26, 2] (by decide)), (m.upC 18 1 [19, 26, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 2, 50] (by decide)), (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))⟩⟩, ⟨⟨(m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)), (m.sepC 19 (by decide))⟩, ⟨(m.upC 19 0 [17, 23, 3] (by decide)), ⟨(m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 27, 3, 51] (by decide)), (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)), (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩, ⟨(m.upC 21 0 [20, 17, 29] (by decide)), ⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [17, 29, 5] (by decide)), (m.upC 21 0 [17, 29, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)), ⟨(m.upC 21 1 [17, 29, 5] (by decide)), (m.upC 21 1 [17, 29, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 5, 53] (by decide)), (m.upC 21 1 [29, 5, 53] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)), ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩, ⟨(m.sepC 22 (by decide)), ⟨(m.upC 22 0 [20, 18, 30] (by decide)), (m.upC 22 0 [20, 30, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)), (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [20, 30, 6] (by decide)), (m.upC 22 1 [20, 30, 54] (by decide))⟩, ⟨(m.upC 22 1 [18, 6, 54] (by decide)), ⟨(m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)), (m.sepC 23 (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩, ⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.lowC 23 0 [22, 21, 19, 7, 55] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 23 1 [21, 31, 7] (by decide)), (m.upC 23 1 [21, 31, 55] (by decide))⟩, ⟨(m.upC 23 1 [19, 31, 7] (by decide)), ⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))⟩, ⟨(m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 25 0 [24, 17, 57] (by decide)), (m.upC 25 0 [17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)), (m.upC 25 1 [29, 17, 9] (by decide))⟩, ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))⟩, ⟨(m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)), (m.sepC 26 (by decide))⟩⟩, ⟨⟨(m.upC 26 0 [24, 18, 10] (by decide)), (m.upC 26 0 [24, 18, 58] (by decide))⟩, ⟨(m.upC 26 0 [18, 10, 58] (by decide)), ⟨(m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), ⟨(m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)), (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))⟩, ⟨(m.sepC 27 (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 27 0 [26, 31, 59] (by decide)), (m.upC 27 0 [25, 31, 19] (by decide))⟩, ⟨(m.upC 27 0 [25, 31, 59] (by decide)), ⟨(m.upC 27 0 [31, 19, 11] (by decide)), (m.upC 27 0 [31, 19, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 19] (by decide)), ⟨(m.upC 27 1 [26, 31, 11] (by decide)), (m.upC 27 1 [25, 31, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 11] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 11, 59] (by decide)), ⟨(m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [20, 12, 60] (by decide)), ⟨(m.upC 28 1 [29, 12, 60] (by decide)), (m.upC 28 1 [30, 12, 60] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.sepC 29 (by decide)), (m.upC 29 0 [31, 25, 21] (by decide))⟩, ⟨(m.upC 29 0 [31, 25, 13] (by decide)), (m.upC 29 0 [31, 25, 61] (by decide))⟩⟩, ⟨⟨(m.upC 29 0 [31, 21, 13] (by decide)), (m.upC 29 0 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 0 [31, 13, 61] (by decide)), ⟨(m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)), (m.upC 29 1 [31, 25, 21] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 61] (by decide))⟩, ⟨(m.upC 29 1 [31, 13, 61] (by decide)), ⟨(m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)), (m.sepC 30 (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 14] (by decide))⟩, ⟨(m.upC 30 1 [31, 22, 14] (by decide)), ⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.upC 30 1 [31, 14, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [30, 23] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩, ⟨(m.upC 31 0 [29, 23] (by decide)), ⟨(m.upC 31 0 [29, 15] (by decide)), (m.upC 31 0 [29, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩, ⟨(m.upC 31 0 [15, 63] (by decide)), ⟨(m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)), (m.upC 31 1 [30, 29] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 27] (by decide)), ⟨(m.upC 31 1 [29, 23] (by decide)), (m.upC 31 1 [29, 63] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩, ⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩⟩, ⟨⟨(m.upC 31 1 [23, 63] (by decide)), (m.upC 31 1 [15, 63] (by decide))⟩, ⟨(m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)), ⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 32 0 [34, 48, 0] (by decide)), (m.upC 32 0 [36, 48, 0] (by decide))⟩, ⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 33 (by decide)), (m.upC 33 0 [35, 37, 41] (by decide))⟩, ⟨(m.upC 33 0 [35, 37, 49] (by decide)), ⟨(m.upC 33 0 [35, 37, 1] (by decide)), (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 33 1 [35, 41, 49] (by decide)), (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))⟩, ⟨(m.upC 34 0 [35, 38, 42] (by decide)), ⟨(m.upC 34 0 [35, 38, 50] (by decide)), (m.upC 34 0 [35, 38, 2] (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.upC 34 0 [38, 42, 50] (by decide)), (m.upC 34 0 [38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 0 [32, 38, 42, 50, 2] (by decide)), (m.upC 34 1 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 1 [38, 42, 50] (by decide)), ⟨(m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)), (m.sepC 35 (by decide))⟩⟩⟩, ⟨⟨(m.upC 35 0 [34, 33, 3] (by decide)), (m.upC 35 0 [34, 51, 3] (by decide))⟩, ⟨(m.upC 35 0 [33, 39, 51] (by decide)), ⟨(m.upC 35 0 [33, 43, 3] (by decide)), (m.upC 35 0 [33, 51, 3] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))⟩, ⟨(m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)), (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))⟩⟩, ⟨⟨(m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)), (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))⟩, ⟨(m.upC 35 1 [34, 33, 3] (by decide)), ⟨(m.upC 35 1 [34, 43, 3] (by decide)), (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)), (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [36, 39, 33] (by decide))⟩, ⟨(m.upC 37 0 [36, 33, 53] (by decide)), ⟨(m.upC 37 0 [39, 33, 45] (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 37 0 [39, 33, 5] (by decide)), (m.upC 37 0 [39, 45, 5] (by decide))⟩, ⟨(m.upC 37 0 [33, 53, 5] (by decide)), ⟨(m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.sepC 38 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 38 0 [36, 34, 54] (by decide)), (m.upC 38 0 [36, 34, 6] (by decide))⟩, ⟨(m.upC 38 0 [34, 54, 6] (by decide)), ⟨(m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)), (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)), (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))⟩, ⟨(m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)), ⟨(m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.upC 39 0 [38, 37, 35] (by decide)), (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))⟩⟩, ⟨⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩, ⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [35, 47, 55] (by decide)), (m.upC 39 1 [35, 47, 7] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 39 1 [35, 55, 7] (by decide)), (m.upC 39 1 [47, 55, 7] (by decide))⟩, ⟨(m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)), ⟨(m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)), (m.sepC 41 (by decide))⟩⟩⟩, ⟨⟨(m.upC 41 0 [45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)), (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 41 1 [40, 45, 57] (by decide)), (m.upC 41 1 [40, 45, 9] (by decide))⟩, ⟨(m.upC 41 1 [40, 33, 9] (by decide)), ⟨(m.upC 41 1 [40, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)), ⟨(m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)), (m.sepC 42 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)), (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))⟩, ⟨(m.upC 42 1 [40, 46, 58] (by decide)), ⟨(m.upC 42 1 [40, 46, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), (m.upC 43 0 [35, 59, 11] (by decide))⟩⟩, ⟨⟨(m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)), (m.upC 43 1 [42, 41, 47] (by decide))⟩, ⟨(m.upC 43 1 [42, 41, 35] (by decide)), ⟨(m.upC 43 1 [42, 41, 11] (by decide)), (m.upC 43 1 [42, 47, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 1 [42, 47, 11] (by decide)), (m.upC 43 1 [42, 35, 11] (by decide))⟩, ⟨(m.upC 43 1 [41, 47, 35] (by decide)), ⟨(m.upC 43 1 [41, 47, 11] (by decide)), (m.upC 43 1 [47, 35, 11] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [46, 60, 12] (by decide)), ⟨(m.upC 44 0 [36, 60, 12] (by decide)), (m.upC 44 1 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 44 1 [46, 60, 12] (by decide)), (m.upC 44 1 [40, 60, 12] (by decide))⟩, ⟨(m.sepC 45 (by decide)), ⟨(m.upC 45 0 [41, 37, 61] (by decide)), (m.upC 45 0 [41, 37, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 41, 61] (by decide)), ⟨(m.upC 45 1 [47, 41, 13] (by decide)), (m.upC 45 1 [41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 45 1 [44, 47, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 38, 62] (by decide)), ⟨(m.upC 46 0 [38, 62, 14] (by decide)), (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 46 1 [47, 42, 38] (by decide)), (m.upC 46 1 [47, 42, 62] (by decide))⟩, ⟨(m.upC 46 1 [47, 42, 14] (by decide)), ⟨(m.upC 46 1 [47, 38, 62] (by decide)), (m.upC 46 1 [47, 38, 14] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 46 1 [47, 62, 14] (by decide)), (m.upC 46 1 [42, 62, 14] (by decide))⟩, ⟨(m.upC 47 1 [46, 45, 39] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), (m.upC 48 0 [50, 32] (by decide))⟩, ⟨(m.upC 48 0 [50, 16] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 52] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 32] (by decide))⟩, ⟨(m.upC 48 1 [50, 16] (by decide)), ⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [56, 32] (by decide)), (m.upC 48 1 [56, 16] (by decide))⟩, ⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), ⟨(m.sepC 49 (by decide)), (m.upC 49 0 [48, 51, 17] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 49 1 [48, 51, 53] (by decide)), (m.upC 49 1 [48, 51, 57] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 33] (by decide)), ⟨(m.upC 49 1 [48, 51, 17] (by decide)), (m.upC 49 1 [48, 53, 57] (by decide))⟩⟩⟩, ⟨⟨(m.upC 49 1 [48, 53, 33] (by decide)), (m.upC 49 1 [48, 53, 17] (by decide))⟩, ⟨(m.sepC 50 (by decide)), ⟨(m.upC 50 0 [48, 54, 58] (by decide)), (m.upC 50 0 [48, 54, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 0 [48, 54, 18] (by decide)), (m.upC 50 0 [48, 58, 34] (by decide))⟩, ⟨(m.upC 50 0 [48, 58, 18] (by decide)), ⟨(m.upC 50 0 [48, 34, 18] (by decide)), (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 54] (by decide)), (m.upC 50 1 [51, 48, 58] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 34] (by decide)), ⟨(m.upC 50 1 [51, 48, 18] (by decide)), (m.upC 50 1 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 50 1 [48, 54, 34] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 58, 34] (by decide)), ⟨(m.upC 50 1 [48, 58, 18] (by decide)), (m.upC 50 1 [48, 34, 18] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 51 (by decide)), (m.upC 51 0 [50, 59, 35] (by decide))⟩, ⟨(m.upC 51 0 [50, 59, 19] (by decide)), ⟨(m.upC 51 0 [50, 35, 19] (by decide)), (m.upC 51 0 [49, 59, 35] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 51 0 [49, 59, 19] (by decide)), (m.upC 51 0 [49, 35, 19] (by decide))⟩, ⟨(m.upC 51 0 [59, 35, 19] (by decide)), ⟨(m.upC 51 1 [50, 55, 35] (by decide)), (m.upC 51 1 [50, 55, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [50, 35, 19] (by decide)), (m.upC 51 1 [49, 55, 35] (by decide))⟩, ⟨(m.upC 51 1 [49, 55, 19] (by decide)), ⟨(m.upC 51 1 [49, 59, 19] (by decide)), (m.upC 51 1 [49, 35, 19] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 51 1 [55, 35, 19] (by decide)), (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))⟩, ⟨(m.upC 52 0 [53, 48, 60] (by decide)), (m.upC 52 0 [54, 48, 60] (by decide))⟩⟩, ⟨⟨(m.upC 52 0 [48, 60, 36] (by decide)), (m.upC 52 0 [48, 60, 20] (by decide))⟩, ⟨(m.upC 52 1 [53, 48, 60] (by decide)), ⟨(m.upC 52 1 [54, 48, 60] (by decide)), (m.sepC 53 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 53 0 [49, 61, 37] (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩, ⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)), (m.upC 53 1 [55, 49, 61] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 1 [55, 49, 21] (by decide)), (m.upC 53 1 [55, 61, 21] (by decide))⟩, ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), ⟨(m.sepC 54 (by decide)), (m.upC 54 0 [50, 62, 38] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 54 0 [50, 38, 22] (by decide)), (m.upC 54 0 [62, 38, 22] (by decide))⟩, ⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), ⟨(m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 50, 38] (by decide)), (m.upC 54 1 [55, 50, 22] (by decide))⟩, ⟨(m.upC 54 1 [55, 62, 38] (by decide)), ⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), (m.upC 55 1 [54, 53, 51] (by decide))⟩, ⟨(m.upC 55 1 [54, 53, 39] (by decide)), ⟨(m.upC 55 1 [54, 51, 39] (by decide)), (m.upC 55 1 [54, 39, 23] (by decide))⟩⟩⟩, ⟨⟨(m.upC 55 1 [53, 51, 39] (by decide)), (m.upC 55 1 [51, 63, 39] (by decide))⟩, ⟨(m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)), ⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), (m.sepC 56 (by decide))⟩, ⟨(m.upC 56 0 [57, 60, 48] (by decide)), (m.upC 56 0 [58, 60, 48] (by decide))⟩⟩, ⟨⟨(m.upC 56 0 [60, 48, 40] (by decide)), (m.upC 56 0 [60, 48, 24] (by decide))⟩, ⟨(m.upC 56 1 [58, 60, 48] (by decide)), ⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.sepC 57 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 61, 25] (by decide)), ⟨(m.upC 57 0 [59, 49, 41] (by decide)), (m.upC 57 0 [59, 49, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩, ⟨(m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)), ⟨(m.upC 57 1 [61, 49, 41] (by decide)), (m.upC 57 1 [61, 41, 25] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 57 1 [49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 50] (by decide)), ⟨(m.upC 58 0 [59, 62, 42] (by decide)), (m.upC 58 0 [59, 62, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩, ⟨(m.upC 58 0 [59, 42, 26] (by decide)), ⟨(m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)), (m.upC 58 1 [62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 58 1 [62, 42, 26] (by decide)), (m.upC 58 1 [50, 42, 26] (by decide))⟩, ⟨(m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)), ⟨(m.sepC 59 (by decide)), (m.upC 59 0 [58, 57, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 59 0 [58, 51, 43] (by decide)), (m.upC 59 0 [57, 51, 43] (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 51, 27] (by decide)), (m.pinC 60 0 (by decide))⟩⟩, ⟨⟨(m.pinC 60 1 (by decide)), (m.upC 60 0 [61, 62] (by decide))⟩, ⟨(m.upC 60 0 [61, 56] (by decide)), ⟨(m.upC 60 0 [61, 52] (by decide)), (m.upC 60 0 [61, 44] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [62, 56] (by decide)), (m.upC 60 0 [62, 44] (by decide))⟩, ⟨(m.upC 60 0 [56, 52] (by decide)), ⟨(m.upC 60 0 [56, 44] (by decide)), (m.upC 60 0 [56, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [52, 44] (by decide)), (m.upC 60 0 [52, 28] (by decide))⟩, ⟨(m.upC 60 0 [44, 28] (by decide)), ⟨(m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)), (m.upC 60 1 [61, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)), (m.sepC 61 (by decide))⟩, ⟨(m.upC 61 0 [60, 63, 45] (by decide)), ⟨(m.upC 61 0 [60, 57, 53] (by decide)), (m.upC 61 0 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 0 [60, 57, 29] (by decide)), (m.upC 61 0 [60, 53, 45] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 61 1 [60, 53, 29] (by decide)), (m.upC 61 1 [60, 45, 29] (by decide))⟩, ⟨(m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)), ⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 0 [63, 60, 54] (by decide)), (m.upC 62 0 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 0 [60, 58, 30] (by decide)), ⟨(m.upC 62 0 [60, 54, 46] (by decide)), (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 54, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 54, 30] (by decide)), (m.upC 62 1 [60, 46, 30] (by decide))⟩⟩, ⟨⟨(m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)), (m.upC 63 0 [62, 59, 31] (by decide))⟩, ⟨(m.upC 63 0 [61, 59, 31] (by decide)), ⟨(m.upC 63 1 [62, 55, 31] (by decide)), (m.upC 63 1 [62, 47, 31] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 1 0 0 (by decide)), (m.bitC 1 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 1 0 3 (by decide)), (m.bitC 2 0 0 (by decide))⟩, ⟨(m.bitC 5 0 0 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 9 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 9 0 1 (by decide)), (m.bitC 10 0 0 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 0 3 (by decide)), (m.bitC 11 0 4 (by decide))⟩, ⟨(m.bitC 12 0 0 (by decide)), ⟨(m.bitC 12 0 1 (by decide)), (m.bitC 12 0 2 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 12 0 4 (by decide)), (m.bitC 13 0 0 (by decide))⟩, ⟨(m.bitC 13 0 1 (by decide)), (m.bitC 14 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 17 0 0 (by decide)), (m.bitC 17 0 1 (by decide))⟩, ⟨(m.bitC 17 0 4 (by decide)), ⟨(m.bitC 18 0 0 (by decide)), (m.bitC 18 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 0 4 (by decide)), (m.bitC 19 0 0 (by decide))⟩, ⟨(m.bitC 19 0 1 (by decide)), ⟨(m.bitC 19 0 2 (by decide)), (m.bitC 19 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 19 0 4 (by decide)), (m.bitC 20 0 0 (by decide))⟩, ⟨(m.bitC 20 0 1 (by decide)), ⟨(m.bitC 20 0 2 (by decide)), (m.bitC 21 0 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 21 0 1 (by decide)), (m.bitC 21 0 3 (by decide))⟩, ⟨(m.bitC 21 0 4 (by decide)), ⟨(m.bitC 22 0 0 (by decide)), (m.bitC 22 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 2 (by decide)), (m.bitC 23 0 0 (by decide))⟩, ⟨(m.bitC 24 0 0 (by decide)), ⟨(m.bitC 24 0 3 (by decide)), (m.bitC 25 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 1 (by decide)), (m.bitC 25 0 3 (by decide))⟩, ⟨(m.bitC 26 0 0 (by decide)), ⟨(m.bitC 26 0 1 (by decide)), (m.bitC 26 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 0 0 (by decide)), (m.bitC 31 0 0 (by decide))⟩, ⟨(m.bitC 31 0 2 (by decide)), ⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 34 0 1 (by decide)), (m.bitC 34 0 4 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), (m.bitC 35 0 1 (by decide))⟩⟩, ⟨⟨(m.bitC 35 0 2 (by decide)), (m.bitC 35 0 3 (by decide))⟩, ⟨(m.bitC 35 0 4 (by decide)), ⟨(m.bitC 36 0 0 (by decide)), (m.bitC 37 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 37 0 1 (by decide)), (m.bitC 37 0 4 (by decide))⟩, ⟨(m.bitC 38 0 0 (by decide)), ⟨(m.bitC 38 0 1 (by decide)), (m.bitC 39 0 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 0 0 (by decide)), (m.bitC 40 0 2 (by decide))⟩, ⟨(m.bitC 40 0 3 (by decide)), ⟨(m.bitC 41 0 0 (by decide)), (m.bitC 41 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 42 0 0 (by decide)), (m.bitC 42 0 1 (by decide))⟩, ⟨(m.bitC 43 0 0 (by decide)), ⟨(m.bitC 45 0 0 (by decide)), (m.bitC 45 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 45 0 3 (by decide)), (m.bitC 46 0 0 (by decide))⟩, ⟨(m.bitC 46 0 1 (by decide)), ⟨(m.bitC 48 0 0 (by decide)), (m.bitC 48 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩, ⟨(m.bitC 48 0 4 (by decide)), ⟨(m.bitC 49 0 0 (by decide)), (m.bitC 49 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 49 0 2 (by decide)), (m.bitC 49 0 3 (by decide))⟩, ⟨(m.bitC 50 0 0 (by decide)), ⟨(m.bitC 53 0 0 (by decide)), (m.bitC 53 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 54 0 0 (by decide)), (m.bitC 57 0 0 (by decide))⟩, ⟨(m.bitC 57 0 1 (by decide)), (m.bitC 58 0 0 (by decide))⟩⟩, ⟨⟨(m.bitC 58 0 1 (by decide)), (m.bitC 59 0 0 (by decide))⟩, ⟨(m.bitC 59 0 1 (by decide)), ⟨(m.bitC 59 0 3 (by decide)), (m.bitC 59 0 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 60 0 0 (by decide)), (m.bitC 60 0 1 (by decide))⟩, ⟨(m.bitC 60 0 2 (by decide)), ⟨(m.bitC 60 0 4 (by decide)), (m.bitC 61 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 61 0 1 (by decide)), (m.bitC 61 0 2 (by decide))⟩, ⟨(m.bitC 62 0 0 (by decide)), ⟨(m.bitC 0 1 0 (by decide)), (m.conC 6 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 0 1 1 (by decide)), (m.conC 7 (by decide))⟩, ⟨(m.bitC 0 1 2 (by decide)), ⟨(m.conC 8 (by decide)), (m.bitC 0 1 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 9 (by decide)), (m.bitC 0 1 4 (by decide))⟩, ⟨(m.conC 10 (by decide)), ⟨(m.bitC 3 1 0 (by decide)), (m.bitC 3 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 1 3 (by decide)), (m.bitC 5 1 0 (by decide))⟩, ⟨(m.bitC 5 1 1 (by decide)), ⟨(m.bitC 6 1 0 (by decide)), (m.bitC 6 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 7 1 0 (by decide)), (m.bitC 7 1 1 (by decide))⟩, ⟨(m.bitC 7 1 2 (by decide)), ⟨(m.bitC 7 1 3 (by decide)), (m.bitC 7 1 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 9 1 0 (by decide)), (m.bitC 9 1 1 (by decide))⟩, ⟨(m.bitC 11 1 0 (by decide)), ⟨(m.bitC 11 1 1 (by decide)), (m.bitC 11 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 11 1 3 (by decide)), (m.bitC 13 1 1 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 2 (by decide)), ⟨(m.bitC 19 1 3 (by decide)), (m.bitC 19 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 2 (by decide))⟩, ⟨(m.bitC 20 1 3 (by decide)), ⟨(m.bitC 21 1 0 (by decide)), (m.bitC 21 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 22 1 0 (by decide)), (m.bitC 24 1 0 (by decide))⟩, ⟨(m.bitC 24 1 2 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 26 1 0 (by decide))⟩, ⟨(m.bitC 26 1 1 (by decide)), ⟨(m.bitC 26 1 2 (by decide)), (m.bitC 27 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 29 1 0 (by decide)), (m.bitC 29 1 1 (by decide))⟩, ⟨(m.bitC 31 1 0 (by decide)), ⟨(m.bitC 31 1 1 (by decide)), (m.bitC 31 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 31 1 4 (by decide)), (m.bitC 33 1 0 (by decide))⟩, ⟨(m.bitC 33 1 1 (by decide)), ⟨(m.bitC 34 1 0 (by decide)), (m.bitC 34 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 35 1 0 (by decide)), (m.bitC 35 1 1 (by decide))⟩, ⟨(m.bitC 35 1 2 (by decide)), (m.bitC 35 1 4 (by decide))⟩⟩, ⟨⟨(m.bitC 36 1 0 (by decide)), (m.bitC 38 1 0 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 42 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 42 1 1 (by decide)), (m.bitC 45 1 0 (by decide))⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 48 1 4 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 54 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 1 (by decide)), (m.bitC 55 1 0 (by decide))⟩, ⟨(m.bitC 55 1 1 (by decide)), ⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 55 1 4 (by decide)), (m.bitC 58 1 1 (by decide))⟩, ⟨(m.bitC 60 1 0 (by decide)), ⟨(m.bitC 60 1 1 (by decide)), (m.bitC 60 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 3 (by decide)), (m.bitC 61 1 1 (by decide))⟩, ⟨(m.bitC 62 1 0 (by decide)), ⟨(m.bitC 62 1 1 (by decide)), (m.pairC 4 0 7 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩, ⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩⟩, ⟨⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩, ⟨(m.pairC 4 1 16 1 (by decide)), ⟨(m.pairC 4 0 19 0 (by decide)), (m.pairC 4 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 1 21 0 (by decide))⟩, ⟨(m.pairC 4 0 25 0 (by decide)), ⟨(m.pairC 4 1 25 0 (by decide)), (m.pairC 4 1 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 28 0 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩, ⟨(m.pairC 4 0 32 0 (by decide)), ⟨(m.pairC 4 0 32 1 (by decide)), (m.pairC 4 1 32 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩, ⟨(m.pairC 4 1 38 0 (by decide)), ⟨(m.pairC 4 1 44 0 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 1 52 0 (by decide)), ⟨(m.pairC 4 1 52 1 (by decide)), (m.pairC 4 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), (m.pairC 7 0 25 0 (by decide))⟩⟩, ⟨⟨(m.pairC 7 0 26 0 (by decide)), (m.pairC 7 0 28 0 (by decide))⟩, ⟨(m.pairC 7 0 28 1 (by decide)), ⟨(m.pairC 7 0 32 0 (by decide)), (m.pairC 7 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 35 0 (by decide)), (m.pairC 7 0 38 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 1 (by decide)), ⟨(m.pairC 8 1 16 0 (by decide)), (m.pairC 8 1 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 19 0 (by decide)), (m.pairC 8 1 19 0 (by decide))⟩, ⟨(m.pairC 8 0 21 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 26 0 (by decide)), (m.pairC 8 0 28 0 (by decide))⟩, ⟨(m.pairC 8 1 28 0 (by decide)), ⟨(m.pairC 8 1 28 1 (by decide)), (m.pairC 8 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩, ⟨(m.pairC 8 1 32 1 (by decide)), ⟨(m.pairC 8 0 35 0 (by decide)), (m.pairC 8 1 35 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 1 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 52 1 (by decide)), (m.pairC 8 0 55 0 (by decide))⟩, ⟨(m.pairC 8 1 55 0 (by decide)), ⟨(m.pairC 8 0 56 0 (by decide)), (m.pairC 8 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 56 0 (by decide)), (m.pairC 8 1 56 1 (by decide))⟩, ⟨(m.pairC 11 0 16 0 (by decide)), ⟨(m.pairC 11 0 16 1 (by decide)), (m.pairC 11 0 19 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 11 0 21 0 (by decide)), (m.pairC 11 0 22 0 (by decide))⟩, ⟨(m.pairC 11 0 25 0 (by decide)), ⟨(m.pairC 11 0 26 0 (by decide)), (m.pairC 11 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 55 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 56 0 (by decide)), (m.pairC 11 0 56 1 (by decide))⟩, ⟨(m.pairC 16 0 19 0 (by decide)), ⟨(m.pairC 16 1 19 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 1 25 0 (by decide))⟩, ⟨(m.pairC 16 1 26 0 (by decide)), (m.pairC 16 0 28 0 (by decide))⟩⟩, ⟨⟨(m.pairC 16 1 28 0 (by decide)), (m.pairC 16 1 28 1 (by decide))⟩, ⟨(m.pairC 16 0 32 1 (by decide)), ⟨(m.pairC 16 1 32 0 (by decide)), (m.pairC 16 0 35 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 35 0 (by decide)), (m.pairC 16 0 38 0 (by decide))⟩, ⟨(m.pairC 16 1 38 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 52 1 (by decide)), (m.pairC 16 0 55 0 (by decide))⟩, ⟨(m.pairC 16 1 55 0 (by decide)), ⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 1 56 1 (by decide)), (m.pairC 19 0 21 0 (by decide))⟩, ⟨(m.pairC 19 0 22 0 (by decide)), ⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 28 0 (by decide)), (m.pairC 19 0 28 1 (by decide))⟩, ⟨(m.pairC 19 0 32 0 (by decide)), ⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 38 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩, ⟨(m.pairC 19 0 44 1 (by decide)), ⟨(m.pairC 19 0 47 0 (by decide)), (m.pairC 19 0 52 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩, ⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩⟩, ⟨⟨(m.pairC 21 0 26 0 (by decide)), (m.pairC 21 0 28 0 (by decide))⟩, ⟨(m.pairC 21 0 32 1 (by decide)), ⟨(m.pairC 21 0 38 0 (by decide)), (m.pairC 21 0 44 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩, ⟨(m.pairC 21 0 55 0 (by decide)), ⟨(m.pairC 21 0 56 0 (by decide)), (m.pairC 22 0 28 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 32 1 (by decide)), (m.pairC 22 0 44 1 (by decide))⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 55 0 (by decide)), (m.pairC 22 0 56 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 25 0 26 0 (by decide)), (m.pairC 25 0 28 0 (by decide))⟩, ⟨(m.pairC 25 0 28 1 (by decide)), ⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 38 0 (by decide)), (m.pairC 25 0 44 0 (by decide))⟩, ⟨(m.pairC 25 0 44 1 (by decide)), ⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 52 1 (by decide)), (m.pairC 25 0 55 0 (by decide))⟩, ⟨(m.pairC 25 0 56 0 (by decide)), ⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 32 1 (by decide)), (m.pairC 26 0 35 0 (by decide))⟩, ⟨(m.pairC 26 0 38 0 (by decide)), ⟨(m.pairC 26 0 44 1 (by decide)), (m.pairC 26 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), (m.pairC 28 0 32 0 (by decide))⟩⟩, ⟨⟨(m.pairC 28 0 32 1 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 0 38 0 (by decide)), (m.pairC 28 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩, ⟨(m.pairC 28 1 47 0 (by decide)), ⟨(m.pairC 28 0 52 0 (by decide)), (m.pairC 28 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 52 1 (by decide)), (m.pairC 28 0 55 0 (by decide))⟩, ⟨(m.pairC 28 1 55 0 (by decide)), ⟨(m.pairC 28 0 56 0 (by decide)), (m.pairC 28 0 56 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 28 1 56 0 (by decide)), (m.pairC 28 1 56 1 (by decide))⟩, ⟨(m.pairC 32 0 35 0 (by decide)), ⟨(m.pairC 32 1 35 0 (by decide)), (m.pairC 32 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 38 0 (by decide)), (m.pairC 32 0 44 0 (by decide))⟩, ⟨(m.pairC 32 0 44 1 (by decide)), ⟨(m.pairC 32 1 44 0 (by decide)), (m.pairC 32 1 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 0 47 0 (by decide)), (m.pairC 32 1 47 0 (by decide))⟩, ⟨(m.pairC 32 0 52 0 (by decide)), ⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 55 0 (by decide)), (m.pairC 32 1 55 0 (by decide))⟩, ⟨(m.pairC 32 0 56 0 (by decide)), ⟨(m.pairC 32 0 56 1 (by decide)), (m.pairC 32 1 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 32 1 56 1 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩, ⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩, ⟨(m.pairC 35 0 56 1 (by decide)), ⟨(m.pairC 38 0 44 0 (by decide)), (m.pairC 38 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 38 0 47 0 (by decide)), (m.pairC 38 0 52 0 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), (m.pairC 55 0 56 0 (by decide))⟩, ⟨(m.pairC 55 0 56 1 (by decide)), ⟨extraU0, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107)) (b1 : f 1 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b48 : f 48 = false) (b60 : f 60 = true) (b65 : f 65 = true) (b66 : f 66 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b79 : f 79 = true) (b96 : f 96 = true) (b106 : f 106 = true) (b107 : f 107 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [3, 65, 77, 96, 121, 131, 132, 143, 155, 159, 193, 213, 215] := by
    by_contra hno
    have : (neg 1 ||| neg 32 ||| neg 38 ||| pos 48 ||| neg 60 ||| neg 65 ||| pos 66 ||| neg 71 ||| neg 77 ||| neg 79 ||| neg 96 ||| neg 106 ||| neg 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 3/2=1 by decide, show 3%2=1 by decide] at ek; simp [b1] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 96/2=48 by decide, show 96%2=0 by decide] at ek; simp [b48] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 132/2=66 by decide, show 132%2=0 by decide] at ek; simp [b66] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 159/2=79 by decide, show 159%2=1 by decide] at ek; simp [b79] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 213/2=106 by decide, show 213%2=1 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b65 : assign p 65 = true := by
    rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b66 : assign p 66 = false := by
    rw [show (66 : Nat) = CertH5.slot 1 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, false, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b79 : assign p 79 = true := by
    rw [show (79 : Nat) = CertH5.slot 14 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (14, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 14 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : assign p 106 = true := by
    rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : assign p 107 = true := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (assign p) result b1 b32 b38 b48 b60 b65 b66 b71 b77 b79 b96 b106 b107
