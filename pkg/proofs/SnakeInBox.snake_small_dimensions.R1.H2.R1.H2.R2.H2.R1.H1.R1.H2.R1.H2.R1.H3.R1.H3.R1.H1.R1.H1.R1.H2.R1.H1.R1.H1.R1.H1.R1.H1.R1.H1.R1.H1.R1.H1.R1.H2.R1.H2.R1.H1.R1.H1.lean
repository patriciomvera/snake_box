import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (.fork (leaf 2348900355) (leaf 4496384003))) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9866092675))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))) (.fork (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 13745036271623))) (.fork (leaf 40133315338247) (.fork (leaf 22541666164743) (leaf 40133852209159)))))) (.fork (.fork (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157)))) (.fork (.fork (leaf 40134925950981) (.fork (leaf 40133852274697) (leaf 40134926016521))) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760605864921497911300))))) (.fork (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))) (.fork (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))) (.fork (leaf 1155085) (.fork (leaf 24740152582149) (leaf 42332338626565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 24740957921293) (leaf 42333143965709)) (.fork (leaf 42334217707533) (.fork (leaf 42334217674757) (leaf 42334217805837)))) (.fork (.fork (leaf 80999653353768227677749252) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (.fork (leaf 95118293049477) (leaf 119691183188135269071143044))) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 81604190059559036492267526) (leaf 81605370651179753903570950))) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044522893318) (leaf 87420906365063)))))) (.fork (.fork (.fork (.fork (leaf 96216999387271) (leaf 113809185431687)) (.fork (leaf 96217938927759) (.fork (leaf 113810124972175) (leaf 113811198713999)))) (.fork (.fork (leaf 113811198697607) (.fork (leaf 1187857) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)))) (.fork (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 116008879808643) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 29138736029701))) (.fork (leaf 83418980732527781374738436) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661))) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 122108149311589196837830788) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 47830836387863)))))) (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 47830433718279)) (.fork (leaf 47832447000599) (.fork (leaf 47832447049751) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 100615985488007) (leaf 118208171532423))) (.fork (leaf 118209782210711) (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)))) (.fork (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 18143619768329) (.fork (leaf 48929945346057) (leaf 18143619751945)))) (.fork (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772))) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 119307280507029) (.fork (leaf 119309428007063) (leaf 119309428007061))) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26))) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))))) (.fork (.fork (.fork (.fork (leaf 1946378251) (leaf 6107144219)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 14698127515))) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 33537051025421) (leaf 51129237069837)))) (.fork (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 121506840682651))) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805))))) (.fork (.fork (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843))) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))) (.fork (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915351))) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (.fork (leaf 1318945) (leaf 35736342749209))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817))))) (.fork (.fork (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))) (.fork (.fork (leaf 123708011454621) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 88255274414894044227608610) (.fork (leaf 88255274378863047984037892) (leaf 88255274414891845003001860))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (.fork (leaf 99517413531813) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (.fork (leaf 125905692565637) (leaf 125906229436549))) (.fork (leaf 126945623585576176900653188) (.fork (leaf 1368103) (leaf 30239724216359)))))) (.fork (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319))) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005338427527))) (.fork (leaf 127005875298439) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 128104447402149) (leaf 128105521160359)))) (.fork (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010))) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100))) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 103915460010125)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (.fork (leaf 61026049810447) (leaf 91276186993368266130636814))) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 131403384971431))) (.fork (leaf 105015105904783) (.fork (leaf 105015105872015) (leaf 129966536164050399005032590)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)))) (.fork (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957))) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783081) (.fork (leaf 106114751783057) (leaf 106114751766697))) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018))) (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827)))))) (.fork (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412501)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025198314593222676) (leaf 103915996995749))))) (.fork (.fork (.fork (leaf 99517816152213) (.fork (leaf 134702859460773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)))) (.fork (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 30239992635415) (.fork (leaf 65424633258007) (leaf 34638307581975))))))) (.fork (.fork (.fork (.fork (.fork (leaf 65425170161703) (leaf 65424633159703)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 135802505322675) (.fork (leaf 100617327796375) (leaf 135801968418983))))) (.fork (.fork (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)))) (.fork (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 106115288703145) (.fork (leaf 106115288703129) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963))) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))) (.fork (leaf 4362575921) (.fork (leaf 4362575905) (leaf 4362543153))))) (.fork (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559201))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55530505183301) (leaf 42336097181701))) (.fork (leaf 55530236715013) (.fork (leaf 97926681115941660810297348) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173))) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 136617030250594996665729156) (.fork (leaf 1630279) (leaf 47834058006599))) (.fork (leaf 56630151028807) (.fork (leaf 43435608825863) (leaf 56630687899719))))) (.fork (.fork (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 98531217785703672605851654))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 98531217821735768159698950) (leaf 118211393167559)))) (.fork (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679))) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))) (.fork (leaf 128106595147973) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928551710789)))) (.fork (.fork (leaf 59929625469003) (.fork (leaf 59929625468997) (leaf 51132458639373))) (.fork (leaf 59928551661581) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))))) (.fork (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 121509793800333)))) (.fork (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177109791426989293708) (leaf 1695823))) (.fork (leaf 52232238784583) (.fork (leaf 52232238784527) (leaf 52232104534087))))) (.fork (.fork (.fork (leaf 61028197556295) (.fork (leaf 43435743043599) (leaf 52232104534031))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)))) (.fork (.fork (leaf 122609439694991) (.fork (leaf 122609439662223) (leaf 139639713815582235803861190))) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513)))) (.fork (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))) (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 134705007239381))))) (.fork (.fork (.fork (leaf 134704738771141) (.fork (leaf 119311307415701) (leaf 134704738771093))) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)))) (.fork (.fork (leaf 122609976533143) (.fork (leaf 135804116066455) (leaf 142057860602721072089546950))) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426767385)))) (.fork (.fork (leaf 123709622509781) (.fork (leaf 119311441764553) (leaf 136903762043093))) (.fork (leaf 119311441764505) (.fork (leaf 123709622509769) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 136903762043033)) (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337)))) (.fork (.fork (leaf 136903762026697) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))))) (.fork (.fork (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075))) (.fork (leaf 67626341195803) (.fork (leaf 67626072694811) (leaf 67626072629275)))) (.fork (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 105181121531399715726983196)))))) (.fork (.fork (.fork (.fork (leaf 123709890928845) (leaf 139103322218709)) (.fork (leaf 123709890928797) (.fork (leaf 139103322218701) (leaf 123709890863261)))) (.fork (.fork (leaf 139103322218653) (.fork (leaf 139103053652125) (leaf 1826911))) (.fork (leaf 69825364418591) (.fork (leaf 105784551419033653416149022) (leaf 123710025162959))))) (.fork (.fork (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863))) (.fork (leaf 123710025097375) (.fork (leaf 140202833862815) (leaf 122609976598687)))) (.fork (.fork (leaf 140202699514015) (.fork (leaf 144476007398866557538582686) (leaf 123710025212121))) (.fork (leaf 141302345490653) (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)) (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 226)))) (.fork (.fork (leaf 6913040483) (.fork (leaf 7181475939) (leaf 7718346851))) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))))) (.fork (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 15504007363) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731))) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101))) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 107598678076773038304034852)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123))) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))))) (.fork (.fork (.fork (.fork (leaf 1908841) (leaf 66528037642343)) (.fork (leaf 62129454243913) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))) (.fork (leaf 66528037642281) (.fork (leaf 62129453998121) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))) (.fork (.fork (leaf 147498100659037338362216648) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 62129722662989) (.fork (leaf 62129722662957) (leaf 68727060930637))) (.fork (leaf 68727060930605) (.fork (leaf 62129722466349) (leaf 139104127590605))))) (.fork (.fork (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026764) (.fork (leaf 148707174052606756505026732) (leaf 148706731317236538923385004)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767)))))) (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 140203773452495)) (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 1974385) (leaf 62129856946225))) (.fork (leaf 62129856716849) (.fork (leaf 70926084186193) (leaf 62129722499121))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136))) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061)))) (.fork (.fork (leaf 66528306044981) (.fork (leaf 112434676543674628493180980) (leaf 139104933028069))) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973))))) (.fork (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461493))) (.fork (leaf 139104664330421) (.fork (leaf 151125025727869210456785076) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))) (.fork (.fork (.fork (.fork (leaf 69826975162455) (leaf 69826975162423)) (.fork (leaf 69826975031351) (.fork (leaf 65427854778423) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562424653919393988790) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (leaf 2039929) (.fork (leaf 66528440393817) (leaf 66528440393785)))) (.fork (.fork (leaf 66528440295513) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136905775554777) (leaf 136905775456473)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 250) (leaf 8523849851))) (.fork (leaf 8389615723) (.fork (leaf 8389615707) (leaf 8523833459))))) (.fork (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 17114833147) (leaf 16980599019))) (.fork (leaf 16980598971) (.fork (leaf 17114816747) (leaf 17114816699)))))) (.fork (.fork (.fork (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707))) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829))) (.fork (leaf 68727732084797) (.fork (leaf 68727732019261) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824383) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929))))) (.fork (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))))) (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227337) (leaf 4260105)))) (.fork (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))))) (.fork (.fork (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881))) (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659)))) (.fork (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127))) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911)))))) (.fork (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4227393) (leaf 4260161))))) (.fork (.fork (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4227397))) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4211023) (.fork (leaf 4211027) (leaf 4325715)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))) (.fork (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4243813)))) (.fork (.fork (leaf 4211047) (.fork (leaf 4227441) (leaf 4260209))) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))) (.fork (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219))) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4424081) (leaf 4456849)))) (.fork (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4473237))) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239))))) (.fork (.fork (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4456863))) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873))))) (.fork (.fork (.fork (leaf 4473257) (.fork (leaf 4506025) (leaf 4555177))) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))) (.fork (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4440509) (.fork (leaf 4489661) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675)))) (.fork (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4489679))))) (.fork (.fork (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149))) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))) (.fork (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4489695))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4506089) (.fork (leaf 4424173) (leaf 4440557))))) (.fork (.fork (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4489711))) (.fork (leaf 4440565) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4456953))) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))))) (.fork (.fork (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4522491) (leaf 4555259)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4489725))) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))) (.fork (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340))) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043)))) (.fork (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560))))) (.fork (.fork (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 745483))) (.fork (leaf 1794059) (.fork (leaf 1138779) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))))) (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523)))) (.fork (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))) (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331)))))) (.fork (.fork (.fork (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 98966247473176)))) (.fork (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776))) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))) (.fork (.fork (.fork (leaf 117657945423896) (.fork (leaf 10201292824) (leaf 14698086424))) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))) (.fork (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083)))) (.fork (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))) (.fork (leaf 15033720928) (.fork (leaf 1925155) (leaf 1335403)))))) (.fork (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548))))) (.fork (.fork (.fork (leaf 109962706092076) (.fork (leaf 117659287601196) (leaf 14698250284))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109962840309806) (leaf 117659421818926)) (.fork (leaf 14698266670) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (leaf 136351119769646) (.fork (leaf 100067638165556) (leaf 12550832180))))) (.fork (.fork (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 12080537652) (leaf 16308928564))) (.fork (leaf 136351522422836) (.fork (leaf 12550848566) (leaf 12214362166)))))) (.fork (.fork (.fork (.fork (leaf 13087719478) (leaf 109963377180726)) (.fork (leaf 117659958689846) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))) (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))))) (.fork (.fork (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362828886)))) (.fork (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027))) (.fork (leaf 15033917536) (.fork (leaf 1925179) (leaf 1532011)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843)))) (.fork (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 14362001475) (leaf 14362894422))))) (.fork (.fork (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416)))) (.fork (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216))) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (leaf 136353804124246) (.fork (leaf 15033172059) (leaf 15034179680))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925211) (leaf 1794155)) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403))) (.fork (leaf 16644792440) (.fork (leaf 15033262176) (leaf 15772418144))))) (.fork (.fork (.fork (leaf 15033327712) (.fork (leaf 16309289056) (leaf 136354475212896))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 16643981419)))) (.fork (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))) (.fork (leaf 37716295688) (.fork (leaf 37850546188) (leaf 39193231434)))))) (.fork (.fork (.fork (.fork (leaf 39327498320) (.fork (leaf 40133034092) (leaf 40267268206))) (.fork (leaf 4964915) (.fork (leaf 41478251061) (leaf 5145195)))) (.fork (.fork (leaf 5227125) (.fork (leaf 5309055) (leaf 5390985))) (.fork (leaf 5472915) (.fork (leaf 5554845) (leaf 5636775))))) (.fork (.fork (.fork (leaf 5718705) (.fork (leaf 5800635) (leaf 48324190793))) (.fork (leaf 49129595467) (.fork (leaf 6079197) (leaf 6161127)))) (.fork (.fork (leaf 6243057) (.fork (leaf 6324987) (leaf 6406917))) (.fork (leaf 53290852951) (.fork (leaf 6513241) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ec9859082be26d9317c90ba449b26132a1fa30a718566c2f36168b0bc5830ac29d636310b6a4a326469216aa9864c7f4c11720a5b0b4585aaa6e931f5b0b1d49d263b2617d311c88a38266930c2b11a4c5a2c2b3626d096a4c538c70a21fd292a4c5ec42e913949860082e2468921f5b0b1d827443da20b110b288314417921d410add8b12615b61cda9a24ce124171124499100874d270931ebb0a3d82f2440930add0b28825a25f1317b90f0a4de262aaa1d691b18828ac13161f4b0bd5876445b013589991882a2a4b1315e30adb87f4c4fa20a5b0b4582a2a5d13313105844da266c6217089344c264c10153a898ad485b525513098105d885d22451315030be94f226691215a30a714d22617361d8b0f2d8f0c2511309a90b7c4c22613021fb11f84c24c42e912f0984008584c11fa0afd0b7e8244c741227d111048a824130208a10486877ac17d61d8b0bc582e6c12b63df09d04cafc415152a098400828046fe1220999f885a2c185636310b8485f2c10561d8b042582e6c2ab63df09bf8ca3c475e22df115f8c5a2c67e3159b052d8f7c652e214e296f8c7624185616eb1b1885d242b521fb10b6a823ac3b161deb16984ebc62ed209310f8485f2c3b1608eb05cd85b542fe614e29478c76242eaa33710614858a43e1209c105e58262c149533719e388538c3dc6162d18b885a2c14b6297184f985f4a62e31d89061585bac2e921fb104f985bd42fa6090d14688256a78e308010acd8766c1736168b04c58762c2d561dab05b585f2c29721e150f84873042f7123b184ca87e8c4b612db192c08764c11b125b18b7c82eac2f56168b04c58566c14b6149b0a7187f4c556308fd0ade4cac6139a094c9158c22447963163b04e84b2c63e220bc89a58c26543f4614e30b7c8566c4163168b05d54fcc610c6162d0b714dcc61856162b0b458762c2b360a5b0e4d8a7425a631d0d0486858b42de939318b7c8a4c62b7208b89898cb0c44263082b04258556c786136318ec485da43ad217489518c30ac6463168b052d8f0c6132617d29618c772c58a2082b1f688212c11fa155b0fe94ff463b120c291be8c26542da927d1840087e843cc2098099e8c2a2c3f16168b04258566c14b6169b14e8c7f4c2b7a21d1847e89b427da317cb0ec582e6c4da31fa30a714eb463b161c9a9568c78f44cc20c6318284f3463c7a1ffd1da84d34610021da106308260251a3178b05f54c34611d21d2d0ab087b8c2e12205105cd4ed46180616f295a8c75042d421ff891a8c30043cc6082d048587a842ada080c94a8c24e43ff214790e5c4f946294615990ebc4d9463c7a1f390f41824e254a308eb0ec58796a44a3089b0ade4f146397208049628c56f468a3168b044d4914629c6385191488796a50a30b930ade4c1461706090a9028c762c2f953f918474855843a5a1f5093c8c25dc3f2608f695c8c5e2c155533918b458296a47230a5b1ec8c5a2c12d52d918541856926b2315330ab18d982732308270b1e4a64615b615bb05e4486463f521cd09f48c58f42cba2f109b48c2b6c397526918a868ea4617361d8b0ef54ca464a4215bc9148c762c17353c919be082f2259230bc90f5d82eec3eb615db05e38799c147a2f118e6e879ca6e230b890a99856ec150e1fc705338b78417920a3d0f3485b743a6a31118579879ca42230b8904e8858ec2a761f5b0f6d87aec104e23e09108c2e242a66163b0a9d87d6c3db61ebb04338209c17921e730b6e828f24fc308b90b7c4ef8615b6093a95f0c2b6c3f8d33e18b6e879ca47c30bc90b34828f25bc31fc70533897864402163c9cf0c7d6c17f529e1856d8781a63c30b89049d856ec5e0216d09b70c30043c7a161904f38235c161e158f0b428bd04127238e1856d823ea51c31c950bd28789241c31d6d1fb0c2f1c3eb61ec69bb0c2e245542163305e48569c2ca21edd057882e5439d21f5b0a3d825a262c315b5042648586131617ab057c4b9863eb60bc69b30c23cc2d4526618e6e8318c10592a6184ca82be264c315bd0b7a8e88429352c6184008d0043b112461840082e84584128618a6d857ea60c31723045c48186137208b89fd0c536c2c0d2fa185e188e826f432ba1054549e86714217489dd0c30ac5743168b0acd8b48247430ba30ade4f6863b121fff0ef785f7c2e9139a18e9f873b439bd31a1856e82f2243431f5d051e4fa8615ba1e5d05e44da8617120ae904f482f2255431ebb0add87d6c15b615a70f1389286664209329c50c2da43d221f509850c22ec39761f5b056d8219c3f8e3b219100828f256431f1305be4cc863c7a0ac3046182df25a431d0b0fd185b8a4a4309230f714e4861002149b0b4d8262c1096151b0fc58e08413013a2184c587baa544309890ac487dc478430ab10ea04b08614c209809a10c5a2c123524218e608244270430801047a821b43c42150c9fe0c262c3b352fc1845c82be26f831f5b0f5d49f062b7a09810b4d8212c3f1523c18600878f42bb21e830ea085f043e7129c1849185e3263831f290b1e48706298617389f60c7d6c15b6175b0e5d875043ee209889960c248c2b7922c186008736c39761d410bb8826227183093b0add87f1c668120c19bc08fd0615b62f41849d856ec3f8e0a6711008cd0613a21ed11ea0c2e24147a163d0b34852a4179129418b458206a62830b89048a8526463020adb0add85bec3bf60a87053382ae4440209790e9a85c44172a0bc89820c7d6c2eb5204185fe824e27f03166505a1828e26f030c010e6d872ec131215890bb88f60639621d4096c0c541439f1358184ca896063f461ef89cc0c2c8c142a087898c0c30043c7a1cdb047d8301c3c0e1e27049c87ce43d060b7d0afe82714158a1cb10ec28c2063db21d409040c56ec7e031ed11780c59441791370185e487e443a813b018a4e857bc107e1e3f11004f406171215330add821ec150e0a671100874d43f2a085505e4879cc2e2208b104ae82aa2440330010a994f00629a215f904bc4d006130217490ac58762c2c5530018f858522c3ce5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb89052887654179215150e9a4ed563ca217ce95aac30043c7a15630e6d872ec11f61e070e93875042d321cb10f9c8d94412720a8904e185c942bfa1ec4912ac78746dc13c55860082e2410620c310b4485a1439760adb049d827425f2b1d890fb482da42e913b959df087b42572b1f651b704ce5611761f5b04834f6561712175b0e6d87d6c15b6163b10404c6566142098890cacca5410013e95840082eac113615bd17d087f0c652b2ec90b7c48a563b860bc30a714b25614721d8b0e554925629663be49c4ac556c1096082a984ac2e2439b63b69056d82b742b762de1158ac29741791331584fa82df2462b26910f714f456125a1ee2968ac7ce46ca216c305be4e456143a0a750f864c456172617d30fd68d08414b536158f6d8209a4c2b17870f864e8563db21e99049c4c856145a16e2910ac7d742fda1ef514d48bd02482b0c0104338299c3eb60adb0b1d8736c13a20b110ea04ef9610021d8912d2823a42aaa17550eb48de9445ca1c810e7082b843b2e26e5049e88ec24dcb2d290b458296c465132e58a6182df245cb36310615828ac2c561e2b0b458262c3b16178b0acd8296c3e9617ab0e4d826ac2fa61fd310e8820044d921dc304c987e8c5a4215bd0f808c1842df20a2d0ec84e996147a14dd05e44c9965bc229e104e24f19639ba0a3c9632c2e242a660b950bca8a19617921e731032c2eec2bb61e6697d2c7d6c10cd37a584008206418320ae70b808de246c62086310b0828aa4b4b08011752824042e02173d0e5e8a4125d4b3c251a9289c94504a0bc30fe1854f43e7a14e31cc28566c1736168b0ec585f2c2e121f09049888a124e4b08010b008740457d2290505d189144786135258400876243b8628250e7082b842c021d0115f48a41478620a5b0b45826545a513c258400854043e020b3d0a5e8f1e2504b0801189885c243e1225c504988afa4730a0ba31ac4826043e4208a104c98ff224b8b30451da28bb144d9131c5843c8538c7d8b3fc10ed54bb1610021d890b2a8cd2479123a09146485d245ed208b904d4826043d721ec112b487e8c2b7a14e31c948226a768b31a910a285dcc2b7229310b5585a2c3ad60a5b0f0a859143fa521458ec48de142d160c2b05d58226c3ab617490ade8be843d2a09a90ed487be43e06080a9822c9a144f0a37850b458a6126f0b176b1be849e162ee629850b458216c14b61fd30b228d61611fa151292c2c7484130139859f828fee2530b1d89061588a142e92093d04d488ec24d0b1d8919a485d24135234b09142c762418560bab044d85d245f421e9514444c2161002168113144fc16100217010f80822cc100215bd18988526c2e12098b0f90874842f5635809482c20043b123c79040c8306415ce25f90bc48cfe4132a20049102c281c2c0e1f5b0a6d87aec10ce1c871b5089122400b16d50bb585a2c2e960bab1d94854b47c3133f98ec48595418521f0911bc8772a4bf31d89167c87f4c14b6155b0b458212c18560bab041585d242e121e9504d4873e259f31d891bbc87c243b96168b061582eac2e921e9516bc4dde654f23e790b2a859146af223798b458f5e617562d798fd182be26af31d6b0acd878543f4631798b918538a42f316f30f394f9e6132a1fa30b6a82be44162176a953cc2dcc3c2634390b984f1e610021d89103c8720439c20ae10ecb88ec240f33db91fdcc200413020a8b19e885a2c3b860bc30acd8538a7b731d8904cf8aa6452721d331c8c85a2c3e5616ab05d5826543f4623390b6a830a43fca0c15149487c24117217d305e587f2c15f21d9304c585e2c11b2172b055582264147123398fb5823ac13161d8b062d85f2c623129398ec489f6416e61e131a1c85cc43e121dcb0be585a2c3b160c2b04758bf6268731d890f658272c2d16098b061587dac5fb317490f4a85b524fb309950fd18bd6452521f090be98772c179617cb0fe58764c2d16098b0ec585e2c3e5616ab05d582dac11d60b9b055585b5429c62931057c82364147217230522878525eb32d590b45875ac2ed6159b0b6a8538c2c8a3a9896acc762418561f2b0b5582eac2e92285913648538c44120b9b04d485ec43b1635810b7c82364395608b90f5c828e250b31d8912cc85b5411d61d8b0be5872ac3cb617090be9826a45b6216f91030828e24b331d890b228a4c42df209a90b8482f2c13160b6b1d4cc5c8c3c292a998ec487f4c14b61e5b0aad8a4a42d161d8b0425830ac2d560bab047582e6c105617091fe885d243d2a09a90b6a87e8c726214e29c8cc772c10b631198f84854c42a253e19920c8b4843b120b9b0fcd8762c109617cb0b6587c24105208d0920cc76245a42159b0fcd85a2c10960c2b0b6589e824fd308011bd08260257d3093d0a9e874f4167a173d1314852cc586233d10b8487c2471d208010ec4874045ed20c29127487f4c3cb61d8b04758ff4249d308fd13644e3a610021d891874c260439c20ae111d84bda610021d0105d88faa276d3175b0e6d87d6c15b60bc705338ec826ad309110526495a648d22fa90be987e8c29c6159b05cd85a2c3b161f2b05d5872ac14722db09e34c23441836098b0a65491a610021fd31dd48556c2d82084b19544bea63cb61d8b05cd8874277531fd30f7e8596c13161e9a9ed4c212c3f352da98be68d6a63da2374905a34e6a663420c3c94d4caf2411d931a9847e8548c61913ea98ec48dcc42e9136a984968248c75531d0d1d4887b8a6553082b0f8448aa6125a1d0d14e0857ac4953098b060d4e2a62eb61cdb0fad82b6c2f7631e104d88545415513b298e7c82be410c61d909194c7e8c786225b09694c2eac11362fa10b7c4e4a62d16159a9494c296c2ab6168b0425830ac105624289314c20043b120a810ee882f44156e15b717444d0a618e2086c9214cd8c43e113829857e853f460531fd31c2887b8a7f9317d30a418296c2d16099a9de4c536c2e752bc9856d8571a679308c504d248f2618a21d409ee4c200429ea08a10ade85c241136168b0ee5487263a6215129f64ce3841275) (ReplayFast.packedGroup 6 0x1fd292fec7374121539fd8ec582e6c63fb17a30b71487f63fa60b45177ec596c13161e6a937ec300417121ed104e88214414a23134967ec24b4111d34fd84c48562471fb0c010f6882744294215c10ea04bdf618ca1e13040a8551276fb0a2b04c585eac5af9237d915e8cef452f92d7d8fd18a9826afb09150a4c8c60272fb089104e84a5f61712307d05e487aec2b761f5b056d858ec11761cdb0600827443da20c510ea0857043c3a1588983ec2e243c3a39cd1d5a8daf43e523bbd8a9d8d8542c7933bd85c48880410ce0a670f3387d6c15b615db0b1d8736c17762ebd85e48daf618021ed104e8831442a221d40915ecc2f43c3a1651056e8d8f4756a0ab1162e4c2f61802220104338299c3eb60adb045d8736c3c3a233d84c48f4f62b1215711e104d4f6180209890ac4855c47b01313d863287f947c7b17d30ef985b526c7b0b890a99821a418aa0989045d872ec3eb60adb043387f1c3ce60c5d041e480f6659a0a5a9feec540c2b792fdd84008296c3cb6095b0b458762c2f16235c9eeec2a2c3f16168b0425827ac2b36169b0f0687b8c29fa15bc9b6ec2b642e7126dd85108750275bb1e3d0a998558c184616230ede821f42ade1cd9040282fec3eb631f49faec5b6416f92f5d847a854326ebb0b890ed887ea42a4a17990b0248d7615160c2b0e6582fac1302246117ca854342e421f509f2ec7e943f2617d29b2ec7b44140a3a5d9cf0858ea54bb3fed0e88878ec50c20b78962ec30043da2163b0fad85d6c28f61d410ab8825a25f3b0b891b8882b6c397609890634821a4147a1d351acec309c2bb61e869ccecd9443e72369d0abc486762d0e1edb0a9d4ba763f260a6c9b4ec27f416f9269d8634828f2753b1e3d0f8685a0c2919229d9ac48cf42793b1d89052d85a2c185616ab05d585d2411721e91178ec7e8c2df1371d860082e24643a1d410e4c8847417921ebb0fad822ec13f615890ae0875e2423b0b150a4887cc42ef215890afd8536c2975321d85c485d6c39b61f5b056d822ec178e15bb0ac48ab342c793fed8e88827425fdb15891b488b7824fdb15330f5d826ec3eb614db0a4382f1c110e1d35051e8782c14a931ed849c8d9442fb13eed8a6d87dea5ddb1dc1049c4dbb61712175b0e6d87d6c15b6163b0add8b3b613a2171105e4493b6171215330e6d8eda415b608dd0add8299c5bc230d505e44adb67cea080099b6c200412c227cc9eb6c2c2c3f26356d8be98296c2d16086b04b5885b63d0a16249f36c7d6c5cdb1ebb158a4d9b63b120ae5048f82c2c2da9326d853887e4c2e1238950be94d1b611761cbb0b5d87d6c15b615db05138219c3f8e1fa719264eeb610021d890545830ac7b5b368d04c04b6b62f0e0847062387d6c15b61edb05138219c3f8e17a7192649ab62f620a9505124aab61856162b0b458762c29561c9b17c6828e2715b36c905e44a2b616460bb89856c523c3d860c010f1e858643c32148f059c82c74465b177b047d853ec3eb60adb0f6d8219c3f8e2de10bd38f3325c5b09030fac4d8b63a1616d49316c7a2c745b098b04554a8b615161f8b0b458212c2b36169b0e858ca42705b08cb134685a2c124622509fe6cae4414712fcd8a96894326f9b17b5052649f3610c209809de6c200413021f6111e6c2a2c2d16164a96e6c30ac2e9135cd8ef182f8c2c4939cd85c485d6c39b61f5b056d822ec2b762de10ac48ab363e520bc89966cf6442c4922cd8b1e8f336536a0a3c9666c5214150a1d4e9266c2a2c2b16168b0ec58772c2c56368897a6c2f2411ba30d493a6c2a2c2d16159b0e8589b42469b156b05124f5361002149b054d85a6c1316178b0425855ac14d61f8b13264d936609a08009326c26043d0a087105124c9363c7a0b1d0b1e828f4536a244d8fa18730c16f9284d844982df2609b0a8b1f4a826027f1b15230ade4be362c86350c9bc6c212c4f1b169b0ade4ee365742089a95c6c74d4290e16870fad87b6c6a6a153b04e84e636155623f50b844c63629fa218d8e81856f27d1b09430521856f26d1b16910ba449a362d96084b0fcd8c432651b0c010f1e858643c3209389a46ce4a41855248d8f1e854cc2aa60b531046c79cc16fa0a671b86c2b6c3c4d270d8a9985d6c39b61f5b056d8259c14ce21789a86c550c2b79250d8b918284478d2164c9886c742c3dc5210d856d8299a7c1b08670f394b8363e3a0b1d0fbb4983614ce1e730fe38f192641b16850e9a488362b1609809e06c2eac6b012c0d986a82aa2681b168b0ead490363eb6177a9c06c73643ff1280d8b1d85dec3da21739054885e646b0127f597d2879ca77eb0bb104c04afd617122c910a9948fd62f161fca9efac5dd413012df58b4387b6c2a763a749cfac2f2453eb0a510f684c7d62ef615271f7ac270c2e712ef59aba8dbd6163e0a1d11ba4ebd66c2a153a957ac5c4429320978917ac7c4412993cf58ab185a342e461ea31e4485bcc6e623ea905098d8c43f621fd3052d85ea42d16152a91bacbd043e1a2d75856d8211a6aeb1eed183a879843f4227d11ac48fee27ceb16610bd08fee46b1209809d3ac79443da12a758a4385a1c3d0e1f5b0f6d8576c3d76153b06138cd0260eb3be50fe7481d62a661ebb05dd87d6c2bb6148705e38799c3a6a0a3d0e8a8d6d611ba1e7292dacfa44147939b58b5889ad2536b15330499878cc29e62eb58505879ca6d6b15290ba449ad63c3a3ab58ac48da445e8132b58fff8566c3b36168b04c585fac2e561dab060d82c6c391a0c4d04268c5843b6a1f9d0f8c8e602466b1e9905be4f4d62bb60926969acf6543a813535860082e242eb61ebb189ac75042a220bc89f1ac300411b616070ea0877042b821cc4991ac31443da1223585ec87fd42b412c358b4287b42686b0c0105c4827442c761e3b0a9d87d6c29b61edb0bad87aec28f608670fdd85a1c104e1d4111008fb5417920b950eb8881227dab0b890a9987cc479aa1ca904ae8cb563a6a17950f394f3562a660aa9061e87c545e2138d58ecc879d4184130d584ae879ca41ab))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x20b30fa485f244036156518754806e4a162fea9ff5c25742de52feb96958303c14ba26ab11b58fb2c48d61f15058a854cc3de61e7304338319c14ce16670fad8536c15b61edb05e385cec2ff61507060387bec2b0a1cb91fb58c3ae2c1e35d312d94fdae18021cd9055287fe4294209f104f6858f246d71d890ffb8925476fa2b631d658d8c42e92168b0b2a8772c2b360a5b0fe9859143a1209a90e7c87eac4ea62d209235c78f42a663ecb0e9a8521c390e0a870fad8536c15b60a2704338559c11f61ef30f3989c2c2d1625b30b078736467a6093916d185ce24d5715050e8287fdc17ee0b150b8887bcc6c5624ab8600874d46fa61c870b4382b6c29b61edb0e6d87eec2a760aa90a6887ac457052d2b85c285454745615050e8287fdc17ee149913a18d8ae3b2a36cb1b714e8ae65963acb0ffb876242a661ef31f65874d4290e1c870fad8536c2eb6090704338559c3ce6095d138585a2c185625b31b1885d242c1e15950e6c8f70c69153ecb9ba5876546d97168b12e98583a75973b7d1b188f9e2659717550b2a87bcc7696374b0b45875ac2b360a5b0f0a85f4c13e631789ba5cdb8c56c61ff69da5c76243c7a15330e9a8521c390e1e870fad8536c2bb6175b057d82fec120e0a2704338559c184e1e7304ae89c2c2d160c2b0a958e40c56c617490b0787fdc39b2348b0b2d8796c13161d8b05b582e6c3c2a16b90e5c87fe4100a0a9104d18538c3c4616f3061e8724c3aba0b7d0bd48260c3b6215a49a45c30042fa61e930ac985694391e16f10ea085a644e85270b8acd8296c3fa617d30509827cc2de61e230a714942e12e63dfd0607854546be60b550b2a82dcc142a1fd305fb8296c2d1625b30b078526460161d951ebc87fda60171d350a438721c150e1f5b0a6d82b6c15f60a270afd823ec4e863b629af9c76243c7a153310d98a1cc2c1e3c731f3985a2c185636310ba48d5cc2daa14950f4a874d43fee14870e6c87d6c15f60bfb05138219c3ce627430a4c87a6439720b7d0531820126ae71f6b04758262c3b161dab0f2d8d9ca7ce715ab052d8d9ce515a1fd305fb8284c293209b104e24f1ce2a660a07110287d6c2f2a3e0c9439c96cc2d1615ab052d8a2b43fa63e5d05fb8284c391e1499052e827b41362326492d9c76241856096b135685d22436715330a82874143fee0bf70b88852644e8608550f398219c3eb6177b04fd825e413f209389059cc74c2a0a1d0504aa87fdc17ee3ad30f1e888cc2d1639031b718583c3de61cd91be982b6c11f61e2716e1824e42e7233d3054c8d68a44670a5b0be987a4c3de61d930b07873643b2a37d3056d8b70c67a537d38a9982a1c14ce2c830e9a4cf4e180e1d070ac285a925ba739031ae9c5a2c4ba70a5b1ce9c764c2fa529d384c588d3263a728d3116985a2c65a616951a6949b4e3fca17489d69c8b4c2d1632d39c818d34a45a70a5b0be98764c69a715650b074934e128a15310ba44a34e66a61ff7124a8fd8c5afa1fab13a9c762c2a5a092d12214cd4e4ec6355291a9cf40c18553d538bb982dcc60513553922982f946e220adb06038741c43c6168b052d85f4c3d261d930b078765439b216a511918561248a7359312f18d8c41856168b052d85f4c3b26160f0eca8a9d43a6933938ef985fcc2fa638510b714d64e171215330f6a8dc4415b60c070e838b44c6c6229e30b4587bcc5e260c0f0e8a879cc10ce1e670fad8576c178e0bbb1f89cc68414792f138ec482e2458260c5d0b1e82f1c3eb61ebb1bf14b44e17120c2b0b458296c2fa61e930ec98564c2c1e1c8f0e6c85a942b4a15850578881d417912c138ec482e242a660c2b0f79879cc3cce15db05dd8df8e179216a90ba4854c4128a1e6b04c587dac2cb6313c92f1c878c2d1629e38bb58296c7c7921e38f798ab8c3a6a36e38a4a876547206160e9571c54cc290e1e870fad8576c10ce0c271c71c79cc51c70c5d0b1e4c38e6b3a0a3c9071c73642d493f639bb187fda5ec7176b0b6a4dd8e57422b6293b1cbe0c46c53b63855c8cd8a56c70bab16be4cd8e7f061e3c91b1c3004171225a31ffe82b6c39b608fb06038741c3c4e38630fca82f243d761f5b0b1d87b4413a208510bfc8bbb43a81386390318df0c464530639c9485b8a40c71e3d0ac2827b4391e26030b0787364127217390b528b68e17fa35a3854182df24b471ff71dbe8d8c413da1c8f13018583c514632a30e9a82f947cf132a385c48521c2d0e1f5b0f6d87aec2a763f009451c2e24292a0b9505e487aec3eb6163b0f6882a445d061cf89191c300417121e3d0e9a88814290e0a870b4387d6c15b61edb0bad87aec144e08fb0a9d82f243da209d10fc8875043b8215c11b2887ce4138a2fc38afe82df26f870be5048a82fdc2e461ee31f6282ee27b872a510b6a4b70e17121e3d0a9982454293227430fca821543b2a0bc90f5d856ec17761f5b056d8576c2ef60a0706038789c3cce36510ec2879cc16fa1c93056249d0e3c7a1d3511028521c150e1f5b056d8201c144e08fb049c8d9443e721cd905be876144c8715fd05624e90e3b120a5b149485a2c2a622dcc9621c7bcc3ce534439821878f24887094b0e55820e43ec13043847d8789c5a293f838a4c8e6725f070a1d167e4de0e18021ed11ff68ae0e10a21d4099c1c7e5414a21d3510ce87b426b07090b0f394960e3d760bbb0fad8576c178e1e6715414ba0e175636838b458296c750715930be94aa0e4b6a15329941cd5f4122a0adb1e804b20e2e2a1e729a41c5a1446f924838acd87b8a71070a67186a8b78261071c990ea04820e1712175b0e6d87d6c15b6148716f08cc0e39521d349181c7eec15513d038b458566c14b629710b714e40e12d61d930b124c40e171215330e5487c546b6a083c9301c7e4c7cba0a5b0b45825ac2d2a16249601c294412d134038f9887502480714b10ac44e00e393209389401c7fd43bb2200384a8856827ffb0b89049d856ec73e927fd852882f2277fb1d350e8a879ca67fb1d4111fec2ac42b113dfd8f098bdf45dfa) (ReplayFast.packedGroup 6 0xae10e808b4a416b1334f84008de3c3b113d4f8400876242d2a1d930be98296c3cb6168b0ec5825ac2c36091b0b8d8226c3ab608eb05cd856f416060883040585b8c5b1e16d50eb48ee3c6f1f1dd10be882512771f1fff0596828b42eba0a7105364b63e3ffe1f850f1285ec414e2318f851685d72431f1d97055b88a542aca159b05cd85e6c12de168b0ec585e2c185617cb0f2d853ac6c6217d30412830942daa16450e844ec3e2a0a0b050e6a8255416aa393704598983a4a1f0801052d8556c2d16084b0f95820ac4b6e1f589307c20043b1224f70f098584c3ae63ad7147b8bbdc2fa60a5b0b2d8556c2d16098b042582a2c1856086b04b58226c1256082b0f42856f43c4a1d590bd8826044fce1748977bc20043e060c250ade8226c2936168b04c58772c115620f6927bcf9dc5eee28f78ab282d942e5d20f78fac824842e112f778ec985f4c14b6165b0b458262c3e56086b04b58316c3d0a1e25043887d64127a15129f3bcccdc50ee1d930be98556c1096082b1a3b82f14188a1d089a3bc25143a6229b7143bc9edc2fa63f9b0f818526c745a175893dbc200414b6155b0b458212c3e56082b05ac896de12421f210b844a6de10021d890fff8764c2fa60a5b1e5d85a2c16061d59044182a2c12d60a1b0b8d8756c13021e250405873842dc21649053885d74145a0acc999bc59ac3cd6168b04c58226c2cb63f9a9c9bc20043b121dd105e885f443a120b6505e587b5c13161e6b04a2488de10021d8919eb85f442aca3c9b0aeb4a0de29560aab0b4585e2c1136095b1fcd49f5e43fa2bd69debc244c43f92bd785b287b5a67af08010ec48d79c390214e10e7085b843b2e16010e80821242c922817156b8eb5e16ca1fe6956bcff9c402e1d331c6b4f35e11c6084d0e81854342f6938d78fff8764c793616950be98296c2cb61e5b04ad8556c2d16098b0ec585e2c1096096b0b758286c2e36089b0ead879ac15d60c1b058d823ac1736154b05f5820ac2a4a0a711ecb85d5439aa1ff10ba28244c2b7a15a31fe48202c2dc60b4d0bae4f65e7c2e3317049e8aa5c2daa17850f848248c5d2d3e979d7a8da1a5d2f3ba90f71858342a5a1f60954bc7ffc16aa1745040487e74512e1d6305b183132512f1fff040585d746e2e0a2d04714dc5e3ec614fd05668743415e933178fff856f42b463fc9040585d7416ea0b4d0fce85ed43f193e178fff8244c188a1f850ade87c242daa15a30b828ff2410161f611c0bc2dd42eb928178ab28305a602f2e610f5d4805e160a08389ff3c2aac2f16095b1ce949f9e68f608009df3c27cc13262ab10a7148f9e2ae616131fee8538a6bcf156505b28a01c738e36e70b9787a146ba6086a9b73c7624778e363113b387e142f0a1fe50fe985d2414b6155b0b458212c10d6082b04c285ec43a1127678ec487bcc4c4e1d93181385a542fa6168b0b2d8796c1516096b0b8d8226c3ab6098b0ec58549412561e6b060d823ac3b6217b10438829c42daa17491d21854143a0a17c90a9885d141426091310d382cd43e1e171f0be785d3c13da3a871b434869e10021fff04c089f442b7a14c10ba08780c2b46152904058ff242f3a1d5d0bae855d4169a1f4d04268788c4e1a39270f2f830bc299e1f1f054782874750e37829c93c27b4107a0bc70fad87b1c2d4e08d304764989e3f5e09851513c21ac14d6168b0bc58296c15363f9a9213c54cc10ce0b671ac14c09e3b960a5b0fe985f4c188a17c50e844ef1e1856162b0b458762c14b60c6b0be98764c130939c7855e8770c178617c30fc78767c2a7a0b3304b787abc7e8e24c70e6a8d8c4691a14e29263cf21c3f261dc50be28dd1c3dbd3f4785aa87e145a913747840087ffc7f0e15310e98831143fa60a5b0b2d8796c2ab6168b04c58762c10960a8b05a582bac18360b1b0475820ac13021f9d0b6a85c243f421d050b8285ed46ad13f878e8485f2c3b1608eb0b6a854143a0a1e2f0b67827b47d0e37831cc3c54ec750e1edb052e8e6427d0f24ed0a6e8eda26d0f38c116248de0a750f153b110887b6c18ba39909e43c20043b1217d3052d8596c3cb6168b04c58762c15160c2b04b5824ac1736229504aa82d542a4a1db10bd8821c414e217491d21826043dbe17c90a9885d044fa2152905af85e742fda163d05e38e01e3eb634489403c90ec3a0a17050e6a8255416aa287b055e8770c2f86153d0599825bc3d5e29fb101e85f4a53f71d890fff87a4c3f261edf14bd85a2c3a961dcb0b35873ac10361d1b042d85514128a153110e487e741222337b0ba48b1841456087114e94cdee4d5a17b10ab585c2413161e8b13e88df3252f70a8b04b5896cc144a15310ed8825143cd6098b05e587c244fa2221505af4d1ee126215290ba087c2250f708010ec48f26c3f5e172f1f9d857cc13263cbb1fcd8226c29361c9b0b4d85a2c13161d8b04258772c2cd61d2b0b1587e2c128a15310e988e16c2e913cbb852d8596c2d16098b044d879ac2b7a09130aa24fcee10021d890be98296c2cb6155b0b458262c10960a8b06158226c13361e6b041585514128a09130a98874c42b7a174904c08568c176214830a9085c2248771d89164d8f26c3f5e172f1dcd85a2c15160c2b0a958226c13361d5b1b188fe6c2cb61e5b0aad8262c3b16084b0f35823ac1736082b1f2d8d36c128a16d50a98856542e9134db8ec4859543fca174915ad887f43a1209130ed4856f42b46080a95adc20043a62098105d885c242a4216210bd482fcc29c6148319604f96e10021d890ef9857cc132616d50ade87f941226174910fe874c470b7098105d885c242c4217a89fcdc7f4c2fa6091304c9856f277371dcb0bb58296c3fa617d3048987a4c2b261df304c9829bc2b7a1c9b0b4d8762c1096162b0fc58d8c45a3616d49e4dc5a545ba52c9b914a825bc3d5e159b0ecd85a2c131625b30f3587f942a6209449d8dc7c3c141e1e0f048985e4c2b792d1b8b22874243e121db113e88885418dd211b840082e242fd20819060c8286415ce0b570b87824042e02)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x27d1124a5f58617121e1d1d5a8bd0429620adb0e5d826243ae2616105e488194440171618f948eef413a1616185c4852c417921ebb0fad8afd4ecc30bc714715598618021f390b9c8770461015a6184e88d0d42c761771062887d6c2fb62234be30c78f42ac64060b630c78f42ac6089b04cd856f45f421e030fba8520c2f3209390b9c82ff480c30b7d04e18289c3eb61526a7d0c300416221f11169a59e8618ca17d2a3d0cce4411357ba18fd187be42f56098b0a4d8214c2b7963a185c485dec11f61f5b056d85d6c3d76093b175e59686171215330f3985e5439ba090b121385d9c3eb614db0b1d8236c13762ebca750c3004756a2f41056d88b042b0215c11a1a5aa861712086705338799c3eb60adb0aed858ec39b60bbb3a50c7b446d7a2f00b250c79442a665b210f6887d742c76153b0fad87b6c168e086705b38209c105a22010f39828f43cda0855048556c862a661e510f68858ec3eb616a7043382d9c29a622010f39821544bf95521a890879c2ca431d952290c794439b2160505fd87d6c2c761ed0a890c76243d523a88a090c2cb414d97e21848a852644e856e218f498564c13e615373ae0940848b820c010f1e87cac113608d90ade82d842efa1e3704f68bd047d0e0adb04238789c16fa1df51c8a875042de22214a810c7ffcf382168b0ba582eac11361ef90ade8764443a20afd0ecd82e6c13161d8b060d82c6c3bd624430fce858b43c1a14cd14e05d70615ae1d9524e0917062d1679c18acd8216c6b0a14e2a4e0c5aac113614b90ade823f429c61d9b04c5876ac177214d716e1824542e220a5d12555ab063b9617cb041585a2c3b16084b044d82e6c2ab63be70be95d306100209d50bea888dcef020917041b8267c2a021f01059e852f4fa8215550baa8735411d21d691b18830ac1456168b04c58296c115617d30ec988b9429b17d41baa0855943f5d6d419cc38da1a9a830827051e5d506bf0252410fe98296c3cb6095b0b458762c2f161f2b047582e6c2a961fd90fac82d94392a3c79045785b543fca17e51e4e8b484125a1f60a920c7f6416ca08af27c0872543b2617d3052d8796c2d161d8b04b585c6c3ab608eb05cd85b543f462d2116c78202abf031505058293e064a1e39d2bbc0ceafc3fa60a5b0b2d8796c12b6155b0b458262c3b16178b042582a2c2e960c2b0f9585aac10d60a1b0b0d8246c2e36089b0ead824ac3b561e6b0f4d823ac1736154b04159ca043b2e0ab70f9e88a546c62150505828943ae5035b012f8094204130a6c81140b9d202d9031505058289edae903080138408a3dc4f6e21fd0e988a09412420980b840cd37c67bd50818400876243ba20bd10e8457c062eaa670119a78575c12ca1ed6b380c26146c6215451baf56c0610021d891f5f8a5fc16060a590f818220c12b21d5915ff85b8cc40217551b188538415c216e70a8b8eb5c17ce1db90ba28579c3c621ff10596829b4112e09ed1f438de0c3c763a870a6d829742e222302b100c20043ffe580104c0893fc3e821d090fe285ec414e2318f04055600610021d890fff858042c9216950405854b4125a0a2d0fb08c9b42eb92bff8e8285c1439aa095505aa88bfc2dce15171d6b8579c17ce154505e282cb414da089704f687d74453d22ff84008260449fe20ff0405493fe3b1229290b84824c44a9120ff8400876243ffe1f410e8485ec414e217490ac885d744fce0a2d0471826341599297f8ade8d9fc2a0a0b050e6a8943a6cff08010fec8b6fc6c62250f0f2c8fee4392a28250a60831842daa1f410f7e8742452620c250bd888ec43f462d210ec885d3410152dbf84008762439c20ae10e8088ec43eb121bf8a9185ee27d7f08010ec4877442fa227d69d5fc20043b123b0f11d78e8fc3ba20bd10be882adc6a7e1ed704b28575c467e1d090aaa8d74c12d61d930f1248cfe1056084b0aad8e74a6a7f333704a285d543a121dcb041585a2c1096089b0aad8fe6a747f08011d8f890fc452a386f05cd824845929243f84008ed7c6ebe34df19ef8d8c42c562aad0ec5824842cc2220c99efc20044bbe09210f908e634147125df84008eb7c2d1614ab1fc08598456da098113168536275bf0801054587cac130214d90b308ba9269bf08010f818d6242cb217d304c08256c2cc23fcc9bafc305c12ca1fe69dafc20043c7a0913141b8ccdc7f0209210b3082d84544e09851b8f8f27c3c060b030f818220c6b1208590be98260417ce0a5b0f2d85b9c2a2e17170b458762c143a161b048d8756c11d638c1059682b6c108e1e2705be871d43e1a369f0ff987eb43dea08969b4fc5b54101617e50eae8579c453f3e97051e4f27e10021d890ade8526c2d36098b0425822ac3f1630e90a6c4dc7e2eaa1e0904a24ec7e18b21f99052c8e1bc4a3e0913199b8f53a4a3f08010ec48a3bc2aaa17550bb4875a4503e168b0a558fe042cc22c610a7082b842dce151715f782f9a503f086b04b587a143b2617d30f128256c14123fcc95f7c2e242a6614ab0ad58296c7f021db91f2e82d842bce08970b8b85fb46d0e163b0a9d87d6c3db61ebb04338209c147a163d0a6e8bd3251df08010ec4899bc29c20ae104248e74c14b6165b0f2d85a2c13161d8b044d876ac16d608eb0ade874cc2d2a16d5047e8be224cdf08010ec985f4c14b6095b0b4585e2c15160aab15d74e1be10021d97114a8566c1736168b0ec582a2c39562baf84c0859847f0123af9c578eb5c51ee2bd718d78d8c4535f35d306154c6be3b2617d30b2d8796c13161d8b062d823ac173616950b6a82dcc5eee21d10a894e2be10021d8904898863c666e3d4f12e789f3c16061f031a448a8c4426216e30be98296c3cb6095b13db85a2c3b16178b0aac8756c11d6154b04ca85b5410161fe50b2287c243a12152d049682f443b521f610b0085d224f9f08010ade8526c131608ab0bac8236412423f0492e7c20042aaa175519a78a33c2d160a5b0be987c0c2b7a149b0e4d8262c3b1608ab0b15823643a0236309467c20043b120c2b0f958d8c439c2) (ReplayFast.packedGroup 6 0x1e730505858cad9937f490e45888043bee08670533878743eb60adb1d5a858ec11761cdb2064ce3f413117f49a5a4877dc3b9e1e1d17a08ead415b670490e6d872ecd3126388a5a4c58745e820adb0e6d872ec11f64549053b8ead4131214b11d438e3f28a930c012f2482c5483121ed104e88ffb43cf21d410e50824e2bc937a490b889c124ec9309d10f1d8536c14ba2302bd24c2e242c3a3a87153a8da1c3da21d35053482f243d7627ed0fad9d98458c954498600878f43c3222550e3b561263f520bc8b424c7fd42cc617ccb824c2e2416527160b024c7b4413a23fed0b888dc02df131d890f06827ac2d160c2b048d85d242ce20a530b3652e2618021ed11ff688f22c7130b8917a08ead45f3a0adb05e48dbb439761ebb04c49e6263eb6163b1c7e5a62617123ab504c485ca471fa41898a99854ec44221edb05798e642ed13175b0f5d8dc02cd130c010f1e858ec12761f5b056d85d6c144e08fb0b9c87ce415321c9905be857643a8154898e6d823ec2e721f39056c8c20ad1131f391f6482742e1131eed0e76823dac11317350f9a87832fe132c510acd57c269aa216e2b784c20043b12087905dc853842971470999c1874d4571a1687042887b6ce1c1530985e38c10489e143098a6d8236afa130b890a99879cc10aa08dd0e9a828f4162a0bc7110887d6c3da21ebb13fe5442610ce1e670fad8576c2c760bc705dd8cd02ec130a1d0fbb5582614e21524b304c75142d821718bd04c28743a3d5a09ba0487f4c2fa60913142854826143a1e5eb104c764c2f620bd30e84831143c494c099fcd9d0263c860c430ade590262dce17170af394024143a220136a05c026a1021556a804c219c14ce1e670fad82b6c2bb6163b0e6d82eec4df967f18ec485b542d2a159504c28934a97e316e70b8b9aa84f1c20a1d12f05f7c63eb6177b19465b7c6e0a26af0a6f8c30043c7a15330f2887b442c76153b0fad87b6c17f6164705a38219c16ce1687041388804e76176f18600878f4396a0ab51b7a5ebc611221f11044a5abc6544e333720785cbc67f361df30e4d85b543b16162b1b185b3c6100229290b848e90c3a623bf4a278c2f1c104e1f5b0f6d87aec2a7626fca878c2f1c2c7960f191588753a81e31d890a99991c42cee0be7056b87f3c101e6aa13c70888043de61e7326388296c3cb6168b0ec5830ac2c36091b044d823ac6c626671373885b543fca174928f0875743eba0c2f0ac987ec4cd616e718ec4859542d2a159524c8599c612260b2d0ade9bd8418ba09930617830f42c7a1d5d050e87eb43eea082ea638c5f4c2b266f610617591c618021e3d0a99879443da2163b0f1d854ec3eb614db0f6d87aec17f6164705a38219c16ce15670b438209c440243b139d8c79cc8d6216b53d1850ec610020b8927189e2c4187a08810a738757415ba1f5d05e48225c3e2a1d350eca8305c14e23e5d0fc98296c2d16161b048d99ac6165a0c6ca358c2e242a661e730e6e821543cc67a31061e8909c3a6a1605156897d44c9420a8d0e52872a4729178b184008762417124e31061e8757415ba1f5d05e485f243e2a1d350a4a8765486620bd10be88575c2a6e3e5d0fc98296c7b221e24a198d6d44d26209130fe98296c2d161d5b3c98960c4101579318ac98764c14dd6931a6a8928c42d16159b052d8538c3fa61e2305099a8c29c630b890a998257415e6338305e45e8c639ba1e630fe65a8c63e2a3feaa518c76242a660c2b044d8756c2e9215bd0aca87bcc1326080b0f398757412ba0c3cac18c30043b121e3d04d1935442efa09130fe98296c3cb6168b0ec582a2c1856152b04758d8c43de60bf30bf985b542fca1fe50ba485aa48ba20ab50b5a87f3c3ca22da8a2e8c5a3410020c010a9997d44d54278e11100879ccd5a20a910f28831442f521d4f05d88dbb413020b410ea05ab4618020b890f1e87b442c761e3b0fad8536c2eb61ebb0b2382d1c144e1fbb05e482a3416fa095d0be687fd43a8235353fa8c7ac479a95f518600878f43c3209190407879443da23a5d060256d462eee1c770b3b98d4486221f76b1a8d15449aa26d510b459d382daa3159b2270535462b4609f30ade91e842fa545518600878f42efa09130fe98796c3b160b9b3b708268ca1c21e510f68858ec3eb6175b0bed82cec15f60bfb05a38289c16fa3651329085b64180a16050b9c872e43f2a16830e4c820b43a821f5d2428c57c42b417051847c8c4c4453a0c010f1e87f64f7221cb5055a8545c186e2ef50bbb5ee4610021d8939488220439c20ae10b008740429ce24953cc885a2c2c96159b0fb087e8c89c1799185d587e8c132a16f8a4c8c26142e9215310ea25864615320b7ca0c8d87843f467a910be99e4442d16159b0a7185c8cde217a918f2d964443b160b9b190a5ca4610021d890ea698844c3c21fa32c8885f4cf222168b05958566c29c6172321889bc443ba20bd10be8878042e32353eaf88cf0c42b796f1184ca8fe6c13261d930a4d8726c6e62098b0ec58d8c42f561eab13e78bf02862315330e3b9aa84f1c20a1d3a88c8804aa23163d051e9144618ba2f10bc88c226c7f3559118ec48296c3cb6168b0ec585d2c2d560bab044d8756c173615bd0a7182654132617230405822e45a52219505d487642c42308010ec49df843ba20bd10be885d5c3c6e1557184287424d54250e13c7085d54440233371b8f875142dfa736137b0854daefc347e10e3b90d84291d47e1b55088804f1c256e130f087e8c9bc2168b052d85f4cdec26de18ac98797a9bc31533044d8756c2b7a1ef304ca8264c3ce6080b0eae9478618ba0c3cb0f0c244c3fa61e5b0ec582e6c3f4676e184918538aadc3436129708244c3fa61e5b0ec582e6c125a2d20a970c7e8ce9c2168b052d85f4cdec21593047b5d386113615bd1a4491386125a16e2bc70c209ceec21edb06289c3862a761ed0a870c23ecc7420adb0b28824ec3da16f618fae827b41479776185e38209c3eb61edb0a9d87b4413a216511a9a5cd862b2617d319c89b18286c3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6d0ba28f5b4aa416af984658732c2d161d8b0b75877ac3cb646e90f065b3e6db5215d30fe9823542ea208cb0bd1857cc2d160a1b0b665c3e6124615bd044d85a2c2c96159b0b71935443cca16650bb059de6c1721d9f05cf8317c2cbe0b0b2c3c9a9e4b4f24c7938bc89f442eee09230ade8226c2d16159b0b71925e43f4a4d50a4bcdf58410dd7179840082a2c3d161f8b1eee85a2c1316084b0a908296c3dd6169b2374856f2b4f36439271c5a9e6127a5279359c938e2a4f36f390a57971e4f8f315a3329c571e64fa239b50bbb531e6da7227d10bbb9d164736a0c650a57561e6ef721da305ba94b64ca7216e30a868566c2d160a1b04cd9c362ef735cb93adc9f6e43dc6159b05cd85a2c3b16089b0ef5856f42b6a1e0cbedcc5e8ca5b240b90f4687832eb730801050685dd42f4665390b71826042b361d9b0ba0823042d16098b0bf58226c3ab60c1b0f4d856f412467ab98f7e9d1643da61e552df48202aa5731ee30ecd8262c1836084cae5cc5e8c100252d9329c85b8c3a1a150d0acd85dd42d160981044d82ed42b7960b98459914e2817308010f0685304b6d16f3986329d1629e731d890fff8220c3eea3c0d05d485d72b67378e10b1e5ace62b4652d90b71854343b360b9b0b8199b62ba737ba90b715b4e61516168b0acd8c432aa7378e1051e594e6e7b20a8aa29cc5544e9b24c39271c978e43a161ee3118a8566ce5b22c50af1cc742cdc7315b51d54538e616161ee3118a8eaa42b361d9b05cd85a2c13161d8b044d8316c3cb662690b8199e8497d14c39b8ec91f6416166439a41c910e629fa08fd0e8693ba4a5b148398ade8226c2d16159b042d8296c2dc61d2327ecd354413e60c650a898574a8fb3154f0491856f4c7b2089b39ecc5a2c2b367cd8b1ecc56f411360a9b0b4585e2c13d61e1b0e8682cb417e678e137b082f7c3b6a3920b8ecc24f42b4652d90a8685c0ce5b20b0b0b718766c173666d984c58762c18b61e5b0ae999e84cdd172d98aa797362a5b31deb0ec582e6cf9b31d0b0b71573663eea6cd985ef93366f1c26f60ba6cdf464e8b2154f04df876fc3a165759232c87b8ae1b3080105ba87834298209810b10824843d9a15f30a4155d66e6b215a30b718566c2d160a8b13e89eda2e6b309230b91856f42d36084b0fc589f44ca514d598f0e877daeab30b8904e8858ec3c76153b0fad8536c3db61ebb043387eec3a8e08270aa6830f42c7a0add0a568f354179146598acd85a2c151627d10efb9c9663c3a52599c608ead415b614b10e6d872ec750e40c8ba2cc2c2cf0b26459849e9116669125f08bc2cc74cc67262353202c9c1662b7a4d5118318226a80b308011c149d26411fa15230e7e87f4c14b6165b0f2d8256cdb52168b04c58762c2f160a8b0ae587cac10d616eb0b0d8246c3cd60b6b047582e6c17d627d119b682cb42dc62d210f0682fcc13e6152104c085bd43eb21f4106369ca64aa4217451ab65ca663b127c991ab6859c44da57c998ec4826143ce20b45238c5d26610021ee31d048766c1736179b04c58762c2f160c1b058d877ac29d61e0d0a90826042e824b193d8c859328e3317890f0a5ec663b121fff049487e7296331d890fff85b542c9a1fc90fce5f46629aa1e550eaa953a4e5d20c650fd285994b2317919862e8bfb2b233080121f487b8c2b361d9b05cd85a2c13161d8b0f9585aac2dd617eb0b0d8246c11361d5b0ed58306c3d360c5b0ef58796c165a5f69050085d04298208c1043c8783411724be90ade823643dfa2b630f69981a43c3a5be9040585e8c2dea0c6d0ed891fa67182369104c456fa6109a1f4d0e4652fa6127a17030ae9874cc2a2543e984918748ce3d215a30b718766c1736098b0ec58316c3cb6151324f4c264c2ba571e98ade8226c2d16159b042d8296c90d216e2a774c2fac2f16095b383459ba62ae61512a374c24f411fa16f50ac98574a95d33af50f685cba62a9e09bf0edf877dc3c3a4ea11cda85dbc174a0baeaa74c79942f4a27d10bb782a2c6f42168b05978566c3b2a16e304d191482bed351690aa7826fc3b7e1df70f0e975a4f6d317232e1456da6100216e30acd85a2c15160a1b04c08588415995d698400830043dc6159b0b4582a2c13020a211d5a8c25478414969a6f89e38451c551698400831942cca42690b4582a2c1136099b04c08548412421e0d2934856d42b7a09930a41549a62b4662698ada856f284d308010b258566c10b60a5b0bb087b8c2dc615210f06853f43a4648698a899c1a613e615d2a834c7654fc4160698efb859dc2bee1ef70e3b829dcfb520c650eca9f8843ced7ba98e868c6342a196ba98b658f6a42dc573a98465827ac11a20b8d0e865f6a63cca1fa504bb5b6a673fa1e5aa6d4c78f42a660c230b11830128b531e3d0a9985f8c102615aca4d4c54cc39e615150b49586a62b7a41a98ad185b8afd5316a10ea057aa6171240a9335482f22ed53161b048d90482cd531ebb05dd87d6c2bb60bc70f33858f4147a62c90a9950aa618ba1e72be54c2b6c11f6328cb654c7a842f994ca98f1e9bca42a6554a985c48569cee523c90bc54c78f42a6609330b1982a0c3fc60a0b0e69502a618021cdb0e5d88cf2de5317e30ff1858caee530b8905d387e9c15b615db0fe385aec147a0c6904c454ca666421f38b194c734c2c65432998e085622fa530b890594852a42b12163d15f0872eaca535c290b1a85f54e25209bf0a7287bdae25308e50aa7877dc3b9e165f0edf938a2dc5337491a24538a63c3a38c1056d8736cb4523a8725c4568a62e2214b13b24528a62c76153b0fad87b6c3d7608271f89570a63c7a15333014957242fc61fe30afb876fc39161f1d2414ce3042c660adb05d3580a617121e3d0b3e879f4137e1ef70e4587c7471820adb0e6d872ec131215891c7e9c1242c76153b0fad87b6c3d760827134e82f22ab930b890a9995124d99217770b2f8722c2c3a2f4128848ead415b614b10e5d82e9c750e09890f6887ea417921ebb0fad82f1c2c7a0a3d3164c31742d5a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ec70fae85db2f3ab0c0105c48569c3f4e1f5b0aed85d6c3d7616bb0ac4826248a2a1ddf0b2997e5416dd46d58a4c8245415895ad58b8e87c74fd2a08deb96adfd54c1aa5cd50fff878742fbd5cd58fff96354a9aa74d58e8e872faa9ab1fff300a82e4cf1ab0bed0b6f563562e3a081d0f8e90154fd2a6de0b06ac7ffc3c3a1fdebfaac2e242a661fff3caa826742b3a158f0fef820f43f8e0adb0e5d82e9c131265550b37823c415be1593059f980543c067e64b2aad5e54b52a0b3ebcaac30043c7a58550f0c85464b8aa1e0f3b2a8262415761edb0a7d8ca32ecab601505c48594c151e0b71194685dec29f61f5b0f6d87aec1576240305e45715688aa08f105478214cc02954558f399f7c410cd445584c48ce54134958558fff99254c0aa70558e5f9415613266014b02ad9e54c02940558e9f9fa5429bd5f958eb885dc4d2294f95848a85264398957958fd297f92cf2b1e03062996e52f72b09990ea056e56bd2a7e9504c98537c2ede6d9504c4823c410a60bdeb6cac30043c7a08bb055d87d6c3db6175b0513853ec16fa16c30f9c85ce413323080bf4ac30349e895e958e9f82e4c9d4a1cdebb4accc842e7156958b1d99a243eb60a27199056a56e52a7e64b54ac56248a2a0988b94ac230c3c655295860082e2417920bf10f9885cec86121d40ba4ac55c4a92b14b105e459256c02a1e033f3282b6c127615bb218a9ec542b12098906008cff418020b890a50855c417920b290a685ec563c7a08bb0b5d87d6c2bb60a270fd393992862b1e3d0bad8276c3eb615db0ad38249c9cc965158eb8988528a2b0c0105c487dc4e4296915b10a87502922b0c53300a5c456174e7e650fa1878ca822b0c0105c48219c14ce1e670fad82b6c2bb608bb0e6d82eec2b120989390ac750416e262158f9882f22842b0a0305be5f056180215a70bd387e9c3eb61edb0aed85d6c144e14fb0b5d87504a65217c10ac4580562b7a089b04f98c18abfcb1793382c5bf961712175b0e6d87d6c15b608bb0add96f962b1209890a5882dc4179153e58400876243ffe0bd10be887f442eae17370a5b85adc3b6e1e010580909943c6e0a1d3f729d49411ca1fb6bf72d9b94bdcb6aa111005bb963f4a0c650aeb8de043dad66e5a33285b8c2b360b9b0b458762c12d6091b044d85f2c3cb615bd0f019cd94a4b215572552923942a6e0c6d0eae954e291cb4f650f1285f4c2bae1fb70ba99f994decb0adb1c6053d963c7a1e650bd2821943f6e15d70f6b85d4ca6c94b65856d8dc42e6cb1e9322b254d963d861e330ad385e9c3eb61edb0513853ec16fa1e992994515962a661ef304c987edcfcca0adb05338b78461aa3710bf32c78f43c4e0ba72732c2df43c6615fd0b19599963eb60a26a332c27ccb4c97a658afa87502b4cb4a6531325a996151a1dcca532c526c1316151b2832589962b4615bca132d3c943f6e1c8b2b52856f41136149b0b458262c2b36151b0b718587413e6506585f9831b4dd4940658f1e823ec3c4e0ba730d28cc8416fa67a585a9878ca8f4b14930b58858cc2b121fa70aed85aeaa74b1575044185c0c3eea15370fae916942bae1d250f2a824928b4b17530478823b4131249a58f639c6963eb608baa8d2c594c14d961a58f1e94ca466420a0304995ba962a6e4ea58fae954e2ed4b17a5051255a962b4616e30acd85a2c123652a537a252a963caa1555380454a963eea0853053650a963c7a1483053685e642a6e1753047882624117616bb0fad8576c100e0907051387e9c134a0b7d0b198224c2b094f25b292920e488b20c6525928796c3b160b9b20d452c9693d215730ad185b8c3b36098b062d8544ada4b1fff0fba8e05aea4b1da52a92d1164e0b165258f718566c3b360b9b0b458262c3b16089b0b95876ac129615bd0f01958943b4a4458ab12c78f4e84a083511008299c15b61e2705be9f0942aae1e65222c5f09688b20c650f6b87a6463017425b22c875543cca1fa50b32831942aae15d70f8c87b5caf8a1761118a87dd42a6e081d10605df163ae6178cabe2c7874878a37810bca82b6c150e1d35048a8535c14220878a1e2c54cc3c3a52c4aee2d91643de61d3319c99c16470526cc50be987f4c2b261d933560823f4122616fd0a9b8575c75521ed704f69ab14b58a50810baa9b882b58b39b50aab5ab162a6615610aab94b162d623781056d8299cf2321e72b662c296c3cb6095b36d485a2c3b16178b0b758246c17360beb0b718783417e609f3063685bd2de8b4cd90a9b53d1617121533322287b9413ca15e5050b82c3c39de1fef040f8787c2a3e1d3505858521c150e1f5b056d8241c144e08fb20a29c514127a4a44b8a2dc16412467459271c505163c7a1e650fd283194848a1d770bd787cbc16fa2b5504ec85dc415494a458f1e8780c16fa44592122c79943f4a0c650ebb85ebc3e5e3a1515aa5911610021d8933bc8538439c20ae10b7085b9c2a2e1d9705cb8315c2c021d0104248795c16167f05049e966143dc6159b0ecd85a2c13161dab222c879543aaa1fa506328b4a43f720c172c8287f9ab30b5a8528c28568cd7520b50a8c2c758488b208d50f2a875543f4a0c650ba88305c3fce08cb32428532ab50b6b39222c879543aaa1e650fd28599418ca1761060b87f9c2c961e4b3242c5a2c13162d290b95876ac17ce1f190eca876e4fc4215e6bf82dc414920a15bd044d8526c2d16098b0595856ac2b3608ab0bd585b8c9aa21e550eaa87e942cca0c65060b823643fce1f190e7c876e4b20b0be728348579a920b4439371c5c416c80a268d0f718566c1736168b0ec585bac1436089b04a5877ac3cb615bd2102823543cca16650ba885d82840b38290be98783413e615930af985b342de96405b87c875842ac26ff90ade8226c2d1608cb0acd85d442dc608d526a85bfe629fa1cfd047e9b3e4d5f217510aaa85d5411aa1fd311d88296c2cb61e5b04ad85a2c13161d8b0bc58572c3e5616eb0b0d8246c13961e6b047582e6c17d61f590b718783413e60bf30b7a82cb41662) (ReplayFast.packedGroup 6 0x4cedbe3682512e9db0b890eb88a64480c944edaa36824142a0a1d0505828735415aa095505aa87d5415ae14d733b694964a0122200b3b6c555ce0121dcb05e585f2c1056168b04c58762c10961f2b04b585cac3cd60b9b0aad959b42e3209450f6b852649cda15d70eca87364fc42093911008be942ef54e6d8f128bbdced49566d849e87d64144a15d70eca971b43f6e1c8b3f1087b5c669e7c6d8b7e87512b8db17d30fe9823f413e608e2aa36c78f4855a15570e8598ab417aa09350e4588804a7ca1fb704338319c14ce1667049e85df43cca1f5b0a6d82b6c3db638290e998ce4c2ef617fb0f1387bec16fa1fd90f1e8d9443a323bd70f6b85264909a14d70e5c8720c29861e830a91820143c6e30d10f718eaa477520ad70acd89d243f46168b0f9582364a04162ada516974b2855b1e3d29968542c126a1c8b110094f943f6e0867053392434127a177d0fad82b6c2a6e08bb0bbd8736c3c4e6ee50ac482df42b26382911e085f4c2e726cc50a61878daa65b4a2d369687edc16165d2d8b4294f92da5b6a2d389682214390a0ad70a6b8ee342b7a2fa10f01944b2e25b1d0b29f2544b62e461ce30acd99b342d161e9304b58246c133653a50a4190a9412b215d6b516d03343c6d4a2d8bbe917343c7a64cd056d872ec11f61e2705d395f3416fa1e370e859c0b42d0a72f52ee287edae05b4fcd0aab879942f4a1fb70aeb8cc84cf494fcdb7729d3343f6d57cd8600878f439b608fb04238789c16fa3a9d0a61822342fea1f830ea08208416714dcd856d99332eb9b1509046a82c22cb9b092d0f1b51736125a1e370600878f49d9a0adb0e6d8211c3c4e0b7d0a619733475394ecd8b428bd02ed9b0b8924a6854cacd9b4315060082e24fcca7b15056d826242b1215bb25da50b3617927ccd8ab887502b99b0a750446933362fea1d40ba66c562429625ea8b266c2e242a6615bb0fe38299c5bc20a3d062e82974a29940cd85c48d1b45b5a534d0ac48262415b615bb0fe38b784147a1f29063482f22e69b0adb29a6c789c174e664ca1a6c2df4fa9b0b890a998289c3c4e1f5b056d82f1c2b760a6716f0828f4929b1e5d0b2e9453667c20bc8b0a6c2df42cea7a64bf26c7acc13661d97055b88a54691a3630b326c78f4c49a7115049982234291a0b83060182df2c49b244d0f1e50936100217a10b3082602d89b0b7d0e89879cae89b08e91a6885c22c89b0c010f1e827643db2684dbdca82df2909b1e3d0b4c87a648fea0b7ca026c7e2c69a17f8d8ec48566c3b36168b04c5830ac125636b4a3c6ca88418017b8d840085cd43e6a1d1f0f0694b6417d6178b04ad8a5c2bb1b5a8d04005b6362a421f4104c05d63678020938aac6c75d410020a5b04ad85a2c2f16089b0aa582fac3c1a150d0eda856d42ec215bd049082e4c3b463fc8a346c788412421524ad46d98242a896a8d8f1e823ec3c4e34432f0698642851b3711056d8736c397608470ac4912341311648d8eac8520a891b0c0105c482ac481521d4105e487a843d761f0d0fad82ab4a1e16f0d8ec98774a9e1b168b04cd8520aae1b0b890fa49b3d28e1b1e3d04fe8200c3e716b0d97ae82602961b15890a5d872ec29b60adb0fdd87f1c62060aa8a686c77f41265750d86329c5d2aa1b1e510a685943639761588a286c7bd43ad9790d8ec489fa413221748a486c219c822a1f5b0fb8822ec13117e0d8e3a82df2bc1b16d910e05b8363bea0b7ca706c578c3bc61dd2ab06c3004290e3ec105435e836144e1e27049387d6c15b615db045d856ec13b66a94ae06c30043a827c1532fa5d0361456098b0fa5590363c7a0b530f1987a0c1349680d8bad8276c3eb615db0bbd8569c93e97ff58f3985c4c2d896ff58f069be2417e652d8abfacde343f1567f58ffa8800a8feb0c010b6d853ec3a8215d90b9c5cfd63eb608bb120158fd611f61e273f7a5f7d63a6a5df58a4382a1c3eb60adb0513907d2cbeb175b04ed87d6c2bb6177b24fac249ce5e971f58a998782c2c16082ca0fac23ecfdeb0ba7397a57bd62f466538b77ac528429a14ef5845d82aec2d761f5b0f6d8576c144e14fb0fd39cbd63c7a332130d2878cc2e72178305be5b3d629621589045d872ec3eb60adb049d905d2b1eb17230f71955d4189970f58b888579aa1eb1fff052d8596c3cb6168b04c58762c2fd60c1b058d82e6ca6ea08e30bd1872343f3a0c4ca9bac248c3ac67974a1bad74e43dc57d758a99854143a0a0b2f32ba8773aaaeb24a90ecd595d610aa171116065e5d611361d5b1344856f292eb09132a925c5d63fa617d304899ded282eb09d10f68831446a696e758fff854144dfa162eab3ac548413016675856d969d28ceb158d0f715e9d61316172aad3ac24ec3bf60a870a68825e417f21d34a13ac54cc3d760bbb0fad8576c178e1e67051e858f439ba3110ac3ad14442c7968758b618cb9290eb0c010bb885a84180a0a54a03ac30042d420bf0afdac5b8c1016340d0acd5ded62a661fff0f4987d94db6a0a7329da87cfa976b0ab13a4a87502a76b43b531dac2b4cc05143b5a82a826fafb6b1ed90b4c87502db6b7fd505ea9f0d4171215330fff91ad42b3a1d9d0fef9835439160b3f2bca859bcc02a0b93056f823c4ad6b098924d285db28d6b0c010f1e87ffcc96a1e190a8c82e3c391622010aa78319caf2a14db0f078541c2d4964b5ad1a90cd43916220104338299c3cce1f5b056d8576c11761cdb05dd8562413124515319a92cd4922a176ead9acd4f411620bc8a59ad5e54c02a0b93053758cd68c6a0b88a19ac7ffce0aa0b890a9987ffc1116170b0f398219c14ce1e670fad82b6c2bb608bb0e6d82eec2b120989228a85b7cc02a16530f37918d6ca2a22c0bd1adfaa42e715a358fff9c8d43c3a74d4b91ad805417261e1d0fff9e352f86b1e3d0a9987ffc182614bf0e45876fcaf2a0b6f0f0e9805417261ddf047882624672a1ea4bfeac78f42a661fff396a855f4102614730f1f852fcb5aa60153cea932a43b7e579505c982dbc3bbe08f104c4822ec3eb6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1df6bd21dde0ce886524328c19c10c3b7d524385c4854cc133a159d05ce830f4a5061dccba21c78f42a660a2304ef824bc3eba6f610f289160ae0871e3d0a9987f8c10261ddf0fae87fb441c26f60bbc1c2e242a661ee504f287bbc2a3e1d350fae87fb461c55383860082e2413c21de104ab8525c3916161d0fae828f48b07528306165e60ea30622010e458597c2a9e6aa0a8c1d5a0cc5061fcf0f8f879443eba082d29419bd82ad07080f0aa782a3c3ca2161d0fae820b4147a5283973082d1ac50740550b0e94172f9070c0105c4830c42c621d37043b82fa42c3a1f5d0e459bd847ec20b6cb841c20042e0a65fd12308742cf3fa56030e86854343b6a67038b90826028e071d8904918a70462c21e2904885cc0e3a1a62fd0ada9700a860708010fff876d439820931042687e343a461f9ca281c300417127dfd29ee5a40ec73a62fca481c5d6c39b609db0fad82b6c2bb615a705338249c8bf97603b2fe89182ac077c0317ca830ac2c56168b0ec5827ac2b361c9b21ba5880e2b4e092730de5f00eaeba1f50ae01c2a2c3f16168b04258296c2d365f10a201c27b489d978038f0e913b2b0075ef519b69cff2900717a3296c5c00e9ffa168b0acd8296c3fa608fd0bd18238a9ffb0a8b13e89cff43bd60beb0ec585e2c1736095b2e365cff610021d0d0a8682ed47be97dfd8f8e93bd2bbfb08010e86854342b6a1db5327e597f6f8f22a2ca2fec5874eeb979fd84f5877aca5b2168b0ec58226c173641fd8f718248cc4c95efd840089f44d6194efd84f5877ac17d6168b0ec585e2c11360b9b04ad85f4c132654fcb17ec20044fa21d0d0a86856d43b6a3dc904c0553f6b8da15bcb27ec5dd4f1f944fd91fe97032f1fb0b7513e0563f6dafa56953b3e829443f2a14d13bbe82b6c11f66f7d8f13909f4c2f9777d853d87fec150e0a672e3e874d42eb609db0f3c94df63eb615db0bbd8249ca6515d7dbe3e89f42dafb0b892b4a9d9f417920b150b888534410a2617d056d9d6742c3a680cb0bec300439b608fb0f138750439325328bb3ec78f43d7615bb0fad82b6c2ef61e27253eccc84a6521739054c8fd7284fb33211b6e5f1f652820a8aae3ec30041712613d042a874d4162a0bc9052882b7412d214d1358e859e456a1607d8400876243ffe08810a408720411c214e10e7082b842dc215490fb385b9c142e1517054b8265c172e0c570b00958f4120a15050e8282c1415aa09550faa82f9c2bce0be920de586f666427a5ca0ded64f43cae5cbd0b1a87d942aca14e7060b990243dda74c10ec985f4c2cb6098b0b958306c973a1718ae5ed32f4bdca58bca65ec5c5cd51a0adb049d8fff4e1ea09d0ac5ed4c24ca7a1e5126f887b442e2a163b238487d6c3b2a1ebb060b938c4187a1d5d0fae8225c7cba1f93052d8596c2d16098b0ead8306c10161d632a9e5d4f61036553d98b093542ca7b14ed0f769496429cd593d847295a546f061ed105288dbb2c27b0b890a99879cc6fa617150fca9d6741791563d85f48742cf7ba603d0a7690d74847a5ee50b0e9fa52c47b56951cbe508f63b4a16350fb28239475ae14e70f2b9d30492ea1fd30f2d8762c17361ee30e7e95492c07b65dd2bee87d9411ca14e70f2b87bb4e9b957ddbeee8539cdfda5258bdeec2214edda0be6b5eeda034abda4ef529eed5c3413123d3d05e45f7762d0a5ee52aee8795c3dda6444aaeec5a14a0b965ddbcee85c5a8bbb56dd0f1e5e7763c7a5f5d0f2b9eb742c6a093511008219c14ce1f5b056d85e1c688656ddabe685b0c2c06148cbd6ec55442d0a2f41056d94374e9ba655d1a2195f342fe21e650f4c9d572e9bb1da51d6b925d43fa61e5b0ec582e6c3dc609232a9254376feba1f652aae8539afebb555d32ae57d76391608e50b4296572eebb3321352e55d7611961ccb0b6589a342d161d8b04258226c3bd61f9b2e9c50d76143a1716beaec7994c4ca08fd04f98774aeabb6df10ff3555762dda455cb2aede57429cd455da66c8225af2bb570d2146565765b5a734d1c60525763a221d40b8aeddb341479515d8b2382d1c151a1fccbf2ec7b8c2dc6152317d05397617120a3d0e6e82b74833a0bc8bd2ec78cce4ba0932b52ec78ccf8ba0932b92ec78f42a6609530ea99b132f8bb1e3d0a9987c4c16260b7d0f29879cac8bb1e3d0f1382e9c3c6609330ea98ac82e0bb3f4131fa54176deca63f4b02ec762411361c9b0b458762c2ed6162b1b188bf62cf3b09090a92824845c595b9d85a982692d73b644d0b9c52e7612463160b9cec212ca73b1f8b13e858e7639aa36310b15910743b161c9b1f465d676180217112d3a8534439322b82accec5e8c17e60b910bd45c67615b216d93426586762f621708a0cece20c2a657e9d8bc287a12bd3b15050e828203c2fee328d058a85c44ccea08faad4ec2e242a660bc905dd8576c3cce1e730589831743d596c9d8ab1823ec3a4e3ef4aa4ec2e242b761ffb05e487e5414a20a04a44ec569c3f4e1f5b0aed85d6c3d7616bb354a5bc76921a2200a78ec276c7a6a0b7cab8ec78f411f61e2730c8824e2b63b08710fac5ac76ad2a1d110a685cc76180e1e070ec282b12863b56950a685f4766fa61f9505e45b4762a661fff0b6f9e834921a4ef51990879cc13121f71208e9f0543a260932a08ec78f4f41a481d0ea982df29c3b1fff169087e8c2b36179b2fda85a2c2f1616ab0435825ac2e3614eb0bae9cfb42da96c1d8400859c42a4a17a9059082e42883b0c2b257685a2c12462482a40ede8343ee233213e0a878ca803b2d211c9499bb2bfdb49ed0ac45bfb64402086705338799c3eb60adb0aed822ec17764bedb8f685622e7db1d892fda82ea43b5276ed2e76822e42fca1e84baf6c5284d95155ed8f5d856ec3eb60adb0bbd8569cc3d949edad9a82e22e3db0b89205495252c3db1e27397a507b62d96382d04258568c3f3616e2bb76cb48472527990b376c200410320c1915b156bb69dea74ed04c452bb61856162b0b458762c2b361c9b30d4573b62d2a1e24b676c76541549) (ReplayFast.packedGroup 6 0x176f0538821b2a9e71c8b11009eaccd54178f38f329d74ab1e70ad9042895c742e721c830b02583ce11727990a079c78f42a6617f10f0e969cc2cfa1e7d04118308c2c461dbd043e98ed41802156304df979cce8b20c650fd2826bc2ade16b10ac4822ec15761f5b0f6d85d6c29f60b2704e187ce4fb6a1738af39c54143a0a51b3049787b3c156256c31b4885622b4e70c0105c4878f48f661c8b11009eaccb226086706338299c3cce08f90fad8536c15b615db045d875ec1776158904c4852c4e3da0bc9042085ef428fa1d710bec9b2728f673ab538248ea1c3da2165130b05cece2b361c8d0b4585faa87670b8911008219c3cce1f5b0aed858ec11760bbb04c482dc459d969b3848a8cd8a93671c990e8887de2a3670c010a8287414125e1ecf2b6182b6c39b672d3364e59acef3fa1f55277e5eace18020b890f1e858643c3209190ac78213c3c9e1fbd0e3e9b27415b615bb0ffd8299c44024f450a8297a74101e0bc90fca829443ff17f338e4587c74abda680d2ce19140aae670c0105c4829043dc209e10fcb8595c12ae1c8b0f8e92b0a866735a905e65f4ce9d4a1ddeae99d33b42e316d338f06875d43eea1c8d2381856f28a670c0138ce878f2b2670b890a9987b9413ca15e50ef28785c3fae0b0f0e778207c3c3e0ac905f485a14a4661c8b0472874d42c3a5df4a919c78f42a3e0b0b2969876943cca0c650fd2875dc3e5e17af0f0e85ac42b1208bb0a5d82aec3eb614db0f6d8241c144e16070e6285b141406484d0b1c9f184d7a70a830b5252f4e3c7a15630a4c855e4154667530bfe87dec7f4246d4bae9c9f44e9a61d0532fe5174e10a20ad90fb887fe4131271a505fd5474e1002176111e682602fda70c010f2887b442c761e3b0fad8536c2eb60bfb0afd87fe4f6a672d3856c87502a5a774590a8287414179e74d30ebb87d94bea574d393e8879841516158b2e0185a2c3b1615b538018752c10361feb0e4691c0abea71e1d35a95bd4e16fa16d90b9c8720c100967538ab191c3415457b538e4c8744412f16b538f2887b442c76093b0fad82b6c2eb60b3b05fd872ec3ff2478d04c48736480e9795384009830c120a15050e828735415aa1f5505f49604c17aa08350b1a87c2c3916148b2fc98785c3fae0b0f0e7782f3c2a3e4013277e874342a1a15b50eda87944b80609810f688787411ea163b049d87bbcc0a71f5b056d85d6cf2255f93be0993e4adf271e1d25f653e4e18020b890a999f64c10620c3104e4826dc2f6e1d570f398219ce34a0a88bec9c2e242a667e9304ce85674173a0a2f059f873dc9dfa1e1d0a86855d43ca20bcd294187f72fd270c0105c49284c3c3a72930f70827843f2e16570a688880495272fa50b1d5ca4e3c7a15333b899644c2cfa1e7d04118308c2c461dbd043e824bc3d9e3add2b618571415b61cdb0f9d872ec81526c9d04c491e3480e977138400878f412fa157d0e97876fc2b9e4efd0e86854342b6a1db52e0182604b45208f51eca8fff43bbe0adb3c89c72ec8f19591385c48880410ce0a670f3387d6c15b615db0b1d822ec2ef60bbb0ac48ca34296271ed05e48a7d43f9d4a138e73857dc2eee1c770f7b97b92f82717f13a5195f8c137e1dbf04ab82cfc2cbe154f2f725604ef3c61f65047285594afc65fe32009c547ce9461d76aff1d3f8c39ee47e2a7f1dd28c167e53e2abf1c21dce9461d56a3f1c2004a7c61df70e7385ddc38ee7162a9f1dd28c12ae165f0aa785dbcebc60a71366c5d78e2e1224cd0fe58a344c5f979e3860082e243c7a54a326b19d28c137e1dbf04ab82cfc2a3e165f0aa782cbc3b9e08770f28925a4eec64b893550937c42c761e3b0b8a87d6c29b63383238487aec2c8e0b47051387eec2ace0bc905469f5d43d621cad0ea09a8c4d09208a305be5dd8e1712175b046d8736c3eb614db056d858ec2e8e15bb0f2385b44151a17113d189f4729ac708012b318755c3bee1ce70e7b85ddc38ee1d7738b1d3bf43a1a150d0ada876d4b8060981047a9336411ed56638f0e9698c179e2df52ae15698e18020b8936319618c106216d70ac487944772a1cbab631c2e242a66099d0ace828bc107a1e5125745618e18020b890a999ce8c3dc209e10ef087e5c2cae17e70a68858ec2a761f5b0f6d82d1c10ce082725d1de8c471c573a38f1e854ccc346167d0f3e8208c184616230ede821f4125e1ecf2a9c95b0c15ba0adb1b8e82b64d93961a3ab518317c3f9e1e511d5a87b44e0923a86ab51c20043c7a4ca30abe876fc99b24efd0eef874342a1a08f50ada876d4b8060980a651d8f0ca4b174a3a77e9cc0aa947161d060082e242a6651230f20825042d921ec904e4826dc2f6e16d70f2892c8c15b61e470fa38299c5bc20a8d3d1890aa296471e3d0f1382e9c664245fd0f19824cc18ce16670f898536c3db60b7d0ba38251c17061663054685f32a2470c0105c49670cf8460a410b2087b8413c215c90fcb8595c2da2163b049d87d6c15b60a27043382e9c8bf97c238a999508c38e64c23a6549d08edeca0ba6aa11d208c39de0b9f0fe787944730e1ed0a411c2e243c7a15332de1879f42ce6092f0f67954e4f1c236870b1e82b747cda163aade1dcf0c161e5df52ae15cf0ec786505ca9e1c7f1c9cb963c38600878f42c32328d2f4e92d9411f575c38fae82db2ab870b890a9987b9413ca1d34ace1c2e242a66099d0ace8563c153e0a3f0a9f820f43f8e0adb31fa5db0e570614d0ab61c77eca93a0b150b8882de2b5871709216187c22958714d13961cef84c7e952c38e6c9b3b2c58752590efb50b0e10021d890a98874c455114cc3862e82c4c2f5954c38f138cc84c8b944c3a77a87a22f1870953046e875b2d18708010ec4831c4611150c39f8482602c18765fd0e859bd0afe8715bd0a7a82602de8708013cfe874342a1a15b50eda855d4130208f50a7a856f41136168b0acd8216c14b61ee30b7185c8c3a4609a30fd193f64599a7c833b2182fa4a7067a430e45826fc3b7e0b3f0a8f9e60aec871da50fb282394d206)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1d2304d182b3c3f464fd90f79858bc397e76430f28877b4c2fa0adb0add8791c3e8e0a670eb382a343ce60c2d044585c5416261edd361d85bcc3a520bc8b61dc7ffc9fb617c9368e82bdcd20617a50432879bc2d5e17530a498dd82c0771d0b3cfe9ff6e3a1a150d0eda9466a9fb708010fff827ac2b361d0d0a86876d4130214f50b908228411ea15bd0b6f8526c39361ded04c58762c3a56162b1ed08742c2dc61ef30bf982fcc2f523631368e82bdabdb71fff048282a14290a0acf0b1785c8c771a2fa1296c8738c3a1a150d0acd876d4fab57cdb8ec487524c0f96cdb8ec49fa6c293a1c9d054e85a743d3a1697059b87cdc131e15ef0e4f820fc3c7e0c492dad8542c16161d3f33adc23942d0a0be93df956d6e17d25d5ab5adc5d6c39b61f5b056d82f1c2b764e5cbeadc5a2ca3355d5b8b4291c6c29ee5b9b2c2d97b94e2b61da5047294e6cfcb61d3eb8addefcc3a7e1e6529cd9f96e84b608010e86857ac17d66b1b04c585e2c3a0a1cd505a58306c3f961f8d121087c2284b71db5222d827ac2d16089b28cd856f4622a7b9aa22dc5434f6367b9aac2dc9f4415161f8b0b458212c14b6169b0ade9aa847602579b2255874faaf371e650be982e4cf7374cd90e6f56e6e124615b51154975f42f19539b8b82823a49535439b84008248c2b6a09130f068eea42a4208c128e95166e3a9a1c8cbccdc314cc919599b8405876a4da49499b85ba9fc2463f9519b840082a2c11367f42bf4dc7f643966511ab74dc7aec2b760bbb0fad82b6c2bb615a70f138799c8bf94a9b84009a26c13d61deb05f585a2c3b16178b05458732c3f963f91046885c243fc22584b44dc74342a1a5dfd317e876d47b920a8b3d8d8c9842d161d030acd9cea439c5471b8fb288df2f6371f752bfa97bf2d63709eb0ef582fac2d161d8b0bc58226c1736095b0ade88a242dc5551b8ada8daa2ca373eed0b035146e3c3a5913292c5646e3916691b8472963f292371fff0fce5c46e391658fca88dc20043b1251eb0ae88774417a217d10fe88239c2eae0bd7061b85cdc2d6e1db70f0082c043f120a4934f585fc43a160be90b4299fac2a0a1d050e6a8255416aa1f55056b8535c3a120bcb04c585cac3cd6676d15eb974cc726d67eba9f28248c3dc6159b05cd85a2c3b16089b0f2d917ac3f6e1e650be98564c9812153715eb9100a8bd71c8b047285874c55969eb8aab877a43eca7802a8f5dc20cf2a659330b4298daabdd779fd0f718566c3b36168b04c582eac2fd61dab060d82c6cc5d60995347558bae10021e0d37b585484391a08cd28e985d041182164d1cc09ec64638968eb8400856d43b6a364d17d09474c2ab216210f7c5bdae10021e0d30d594ae2aed7220104338299c3cce1f5b056d8576c11760bbb37c958dae18020b890f1e82fa487561e4104a0820c4186216c904e4826dc2f6e1d810464971ac4fa265fd0a828741415aa1f550b6b8735ce9a608770f28823943da2163b049d87d6c15b60a27047d929f2b8d71d570fb282a24117614bb0e5d82aec3eb614db056d87b6c15f60a270433830ec2bf6093b0a7d88804fbfa08770f68827443ca21c910b6b82ae42a0a69b3379c8275a875778ab0a8582c2c15aa65fd13e89f2ac3eca7eab058b82a7c173e0c5f0b2f87c748f6561ab8ba085484a3a57eabab9999aac2b1e0a3f0a9f9fccc167d66abb22287c74c0521e3d23d9855f499524f4b2a549f4a413a17cab8efb85ddc38ee1ef70afb8739c39ee44ab84729efcaf15776cb0ed2858d43eca08e50ab29dcacde56672b23c582cfade5717773ae98597aee571ce73ae98255ace5743cb04f6918ac3bee176f05ef89f443cc20a71054587a2c2b160b8b0fc5997f42d16098b0ec585e2c10961d050ea5827ac1036151b0ff58786c2d366d330596856d4141a51a50ade518ae3b120b890a999e3cce8b21c770f7b857dc12ee08f713c88541439aa09551d41859dc14b6558d0b4585d2c1856152b04b59aa84f1c21e510f68858ec3eb61ebb0b2382d1c151a7a310f3983174187a1d5d056e9b074715943cba8e59e3cce8b21c770f7b857dc2a0a1d050b3b829dcb39778e10b1e8da1c14ba3a86a8e5c54cc3b7e154f04df97b2ed5426ecbbc70961d4aa7176cb8f1e854ccb696097d0abe85f8c3fc614730b2b9732c3b7e1c8b0b0e920a2b99778f30afb878749e9609d10f688794418a216510e978d4d42a0a1f5b3a2c822ec18ca15890b58876ba9e97163b049d87d6c15b61ebb0e5d92fb2b6970c0105c4878f4b0960a410b2087b8413c215e10ee487e5c29a2163b0f1d824ec3eb614db056d82fec144e08670afd872ec11f60ba71100917f412ae78f30e73878742b1216b1040b83194e8b215050e8285f9c3bce5c4bb22582df42db20c052a25c720c2e71644b854c91c343af1784ba5d1854cab0970b890a9994a2c133a159d0ece8563c153e0a3f0e649362c39160b3f3dc591e2ef1e61cf6bdc5c78743fba0bc70fe38209ca7171f5b056d87b6c2eb61cbb0a9d8d3f29b170c010f1e830f4178e17c70fe38209c3eb614db056d87b6c2eb60a27061d82b1c11f6153b25c48274439221dc10ae082f046ca21f3917e182eb2a5170c010f1e854cc81e64b0b0e5a82ad42d6a0b9f0bbb89f44cbfa15050faa87f3ceba61e510b2f87b4486661c8b0b0e878ec39ba51091d438536c3ce6704905639330a96170b890f1e9782c3cfa1ef713e89e384cbfa15050faa824bceba61e5104df87b443916161d0b1d954e42c7a1f5b056e8b9b2bc17080105c4953ccb7e61c773c709bd8411ee7bf3305c877dc2a0a1d0504aa859dc9be20a770f28825cc2e2a0c5d0f688ce0c8e120c3d0b1d876543aba1f5b04bb87aec7cba0bc90b2d85f24131650f505a585d0412217bf38b0e9c172b7e727d10f3082a2c3d16158b05c587e2ccbfa168b04c58762c2f16084b0a82874143eaa1d4b04f58206c2a361feb0f0d85a6ceba60b2d3b7985874b78576f3bd5982cbc3b9e78e126f89bd842e2a0c5d05ef91c24187a6d330eca87574141a) (ReplayFast.packedGroup 6 0xa8b061585cac1736082b1b188538cd9e21cfd046085c8c2e3147178a9987ffc166a1d17051b87c3c29de149f0b4f8567c3f3e092d3d049aa84f1c27510b28bc786457294517b0f087e8cb22159178b1a88804756a09893cc48219ac22f0b890a99856ec3f8e36a104ce856742fb956178f288d972cc2f0a5b0f2d85a2c3b16089b05cd907f42dc552178ae68724417821f0cbe0bd3d2c71f95c17855087502d82f168b05458d342e82f1535051a91f9c2fb94417b40b828d4dbce36a0b40bc78f4ebce5be70b1a8530c2d86434cbff3c77a43eca0988b7f3dd7b418014fe785c4828f418d2321cb3f3c7d748a1947e7bdd387f1af7cf4f1d0ea056f9ef6ce596711008219c14ce1f5b056d85e1c3c4e5666b6f3c7aec81ce15babaf3d659c93cd55e78b159fb9c774145e78a9982c3c2b1e1e4f2a2a5279e91ce7c673ea682b6c108e4e66bf73ceb44e8115ee797d0853e43efa21bebb73cfa84147956e78602857543c0946e7856d8211c3d86170cb573c5b8c3dc615a31fc654b9e11361c9b0b4d85a2c3b16084b0ee5858ac3f165ac2b273c23443ea208110bf08eeb2d1cf16352473c24d44402086705339039e3eb60adb0bc39ae9adecf1e3d0a9987c4c1626208cb3b3c211ca699476796ba87f1af6cf7d4d3e339659c15b608472b3354d9e2a6609330f1982c4c5d695d67842e87ed43d594d678a998222c2e161e72b2b3c2b6c14ce220132665659e39b63b69056d856ec14ce76cd16f05059e17361d8b0f2d9bc32dccf17652ff65399e3c7a68752b33c30043c7a148d0446821d428ea4a67a66682df2e4cf148d0446871d4dc19426785a98a132f8cf15bb0fe38299ce2ba2de0ba33c5a1488ce725905bb5119ebf4e1d1f0e859019ca0ce7bf3052f5419e3cca1d433dc65019e15da4cd90b8f57e9e181a153335509e384f4125510b3d3c787416ed47a786069e822f74f0adb2dd3c211cd74f45dd1a2152e9e15b6645cb9d3c98342a6553a7a0ce8dc42c74f0bc70fe387d6c15b61ebb26d3c72ecdf2575a78400876243ea208d10ff0830447b5969a78add94f0a934f424d061c828e4100217090f8487c842d820980a753c7ffc3fb21f6504729bc9cd54e17df21935aa9e3b1271272c5385274393a0a9d0b4e87a742d2e0b370f9b85a3c131e089f06249756ab14f08013f939b36c3fd21ee70fab87a3cac4d7f278e8b8527cf64d6f278ec487ffc1692090f0fb79fa6c3bdd7b27a1939c49cca4e15610ae887d5c146e636aa193c7ffc296e1d8f0b4f82bdc397e70833ae95949ee24e4e2730939446c3a0a7b8d052f5c49e16ee1477366d5849e10021e6127139446c2e6a6626a713c20043fd25627908d8253acc4f0801288d87cd4167a0a5f0f069d3042bd67a750b8c5089e10021fff2ca382cd42e6a1f35045a852d4137a1d17041b828dc3e1e1f6f0a778227c293e169f0acf87e7c2a021f01059e8743413d615eb0ef582fac2d16098b0ec585e2c2b96091b05a585cac18360b1b05cd87f2c12b61d0b2463824142a0a1d05058285c1439aa1f550be785d3c2e320be92563858d43eca08e505bb9d30414bd4ac7b88d8762414be17d30fe99a31c2e1258c70ac98764c12e2178904889246c3f1958c78e919df12d18f451b05bb5231e462a52d90b918268c2e9e2d2105f9827cc2f9e1fad0f8285c7c3eba0be91daa945743eb6163b05e385b4417c21f8d0bce830f43fba1c8b040e8297c16ee1e653dc65651e10021fff3ec385fa43fd21ee70fab8243c2a1e170f0b4787a3c3b1e178f052785a14888d5a478ec48596c5252098b061482dac3c2942478f1e852646ca21f39049c82df439b215fd398e5111e17d240470ed2858d411ca094f058587d94d70d4047a7c38542c16167bf304a753e1e870e094f2f7299e1eb70e1e6511be851dab70f348335c3c846c28ed4b878600878f4936658f30ea050e1e39167bf2bec3c7ffcd9b61f3f0a5f8565c296e1cb705c7877bc17de1e9f0bef87f7c890e09230ada8743413d615eb0b458262c2fd60c1b0e859546ccd6609050a828741439aa1f550e5f858bc159e74bb04729166c62c21e5131dd5121e17121fff2f6d8742cf20e1cbf3b03823943dd21ce90af482f2415ee1ebb0add876ec3eb60adb0f6d85dec39b61e27199094ca42e72484d229985abc2c5e08650a82997f4f3fa6902bc83d9accc1f61d0d3fed9edec3b1a158d0b45938e42b361f553a9e8238aec0f1fff047298becf6f677fb057b9f01cc07679fd0b45874342b364674be03c2e242a661fff0a82874142c5e0acf3b3e87944863a171105e487e543de61d1d205482b6c14ce37d30445879caeff708012cfd874342a1a5dfd3fed876d43b1a158d3d8d85a2c3b961ceb040d8566c79ae1ee31930873543eaa08a10b84567ee3b1209eb0af582facf3fa168b04c585e2c39aa1f550545830ac13960c1b058d87f2c2e121f09218190b0c14521730b17ddb3ec13d6168b0bf59166ad9f71d0d0a86977f4ffb61e8d0e4685a2c3fd6159b0ec58238c3936218cb07dc2c2ccd661d0d3fed87a342d164e390acd87d549aa208e2bdbdc200418021fff305d854143a0a1cd5056a825543eaa162f05679d2ecf4f61cbf3a5193bf4b8060af70e86854343eca1db504c087944144208f50b6f82fb49e966fe524ae85342f4f715330472931ec2e16088b0f398219c14ce1f5b056d85decdef94c7b840087ffcab76168b05458226c133615bd3fed857ac13160c1b0f2898eec189a1f8d0eb1876d4a33609810f7982884f336617d0f3782b6c3b2a37d2b1ddc2f84863943bb8400876d413021d1d051093bd489f955bb860082e243ffe09eb0e8685434bbfa1db50f289eaec15ee1d1d2b869d9f49dea680d358e82f24f99a0988bd5dc7624ebc662fd1ee49ec6c3d16326104c58740c2e061f1b05ad9666ae9770b890fff828d43dd21ce90af482f2415ee74a33b3e872fac177080105c4854cc3ffe65fd301d85a2c13d6159b042d8296c3a1a150d0eda855d413020a21047a85b7c3a161ee30b718788c2e46))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1533062887b442c761f5b0b2382d1ca2ba0a8d05e687a8418ba0a5d0f398582c68916faf85c485d6c7b2a1f5b0a548f2c28f5f1533061e8737415ba1e7335579d6bcd51e082f15b690644395e0b6534975d6be18020b890f1e879443da2163b0f1d87d6c29b6175b0f5d8591c168e0a270ab38750417920a8d342485f2416fa177d34985aabe18020b890ac082d04b15e1e510f68858ec3c761f5b0a6d87aec6a6a1fbb3fa882f22b15f08013547820bc453a2b6d20c882604395e1621049082d942d3215330ea69e384a1c26aa1061e87ce46ca21f5d0e6e82b74f8c21e5f0f3985df43a2a1fa315c696444292a7ba10be95a4be2a66156304f68797cf1c250e13550830f43aba1cdd056e879cc15261d15221787b442c761e3b0fad8536c15f60a270afd87c9c2ace0ab934d985bcc8e1a1ea2a217c300415220c510ea08ae342eb63d951b7689c34292a1f5b0be48233c8e1a172704b38f3d28f9f1ed104e882c443e224bcf86009da24171153cfa76782cdc113e17330e9f82c2cfe1e27d1054587e2c2d16084b0acd8216c14b6169b0fe9827b439be5a090a89823f47a294ecfa3078297c1616092d283351b3e13da085d060082e243c7a153332479e384a1c26aa13487830f42c761e3b056e873743eb614db0f3985f6c16761ebb051387eec3cf61d470ab382f243e2a1f111e6a9d564e49e1eb104d88728c16fa1d4105cc87fd46ca215d906288559490a14d4f8b6a8305411722f1cb2a7c2e242eb609db1eca87d6c2bb6163b0a438569c124e09d13127822a43a694e4f8eca9513aec9f1cd92b27c76542d49664f84729da528c9f0b7d04ec96e72b49f1e99044987b12949f14db0ed35c93e79a21f230aa65893e3c7a33213b4a94ca4114a09d9210a828caa89f0b890a999e384d5421ed12384858ec3eb61ebb0b2382d1c151a7a310f3987c5415e639a8abc7c2e243cba17291e6a5ee3e2d0a08e5282e5ae3e3ff239e13ec75ce3e126a2201254985b42871f09a104465f63e1712163b0a4382f1c2da21d350b1e828f42952427518d05a63e144e0b7ca4c7c79443da2163b0a9d87d6c3db6164705a38219c104e0a8d3c2559a3e145a6da91d415ea3e11ca7df4ad47c239461596a8f9df2820ba951f089b0e4d85a2c3b161dcb0b15890a2b91f1fd30be988b9413262f090ade5923e2eb61cdb0fad82b6c2c7617bb0aa382f1c2b760a6725075fc3e2d1a5f0f84969089ade1f0b890b1e8960cedcd570f8f68827443f222cb0bd87c75046082163ab587c736c11f61e2729948cc848a661738be87c79742cba0bc90f3987e5455a223511a245143e10ce50090fad983c2d21f09d10f689c43e18a24fa0a887c7fb44341610fad3a82b6c11f65e0f8f139091adc1f158304065383e13da15debb07da30c2e11560faa0794b9c7f35460f8b469e83e125a7cdb3f4d5a83e92ea1fd2a507c30f417120add05e487c442da23cd504e6852b445e9740f8b429403aa81f0a5b0aad8e90c2d16084b0eb482a2c10566cf0a807c2e243ffe56f705f487754146a1ee90e74857a43e7e14bf04cb8565c296e1cb705c782fbc2d3e1e9f0fef82f2415ee092d04dd856ec3b764191373b8757c29b60adb0f6d858bc3cde17fb0f7d87944d51a1cd93b7bc72e43ff156f78fff91c5cf9ee0b170b1b873bc153e1e9f05cf8317c125a76f0be7bc2e243ffe78770f9f852fc132e15970a5b872dc171e0bef0fef824b43abe5b770a8e87d949e965ba70f6882b6c2ca215bb20ba9cfd417915b778fff82bdc8322162f0f2887b442c76093b0fad82b6c100e09070b53823ec2b0a6e770f3785594ca421d952dd3978343cc620e30af687d4adcef39d30ec48296c3cb6155b0b458762c10960c2b0435825ac11d6082b1b1885a543b2616d50ff285d242f621d093f4e87892f0ef1e3d0a999b6dc3cfa0c230b11829cc2ce60b970fcb85adc136e092d0baf82874bb6e1ef720c8824bc3ca256170f6882f54876f163b1be09e65abb6f593705c45b6de171215333feb9f0dc816e673704f287794142e1fd705878787c15921fb30f0e824b4145a1f650b7796e9cd6a60adb05e78791c3e8e1ca70546972dc3eba1eef228b8ea0ab96f1e3d0ab19145c75061eef0f7a8773412c61d830e41822342e7250b785238576c39f540b785c4854cc133a159d045b8563cae6f1f653dc559cde3c3a0c0105c4954dc10620c310bdb9ff9c3eca1cbb18508bfb415b60bdd3a9bc3174e74d553785c4878f4cc6e157d2c9bc7d949e9609d10f688594418a235350fad822ecffce15891c7e82ca47b29663797a082b6c39b61cbb291b9645ce46f5109211b548de180265170f1e508dedd961532be1bc3004171215330f70827842b921dc90b2b873443c3a163b0a9d87d6c3db6086704139d442ffaf0c0105c49675c11c21ee104f0877842b921dc904738595c39ce1cd10496858ec2a7641910f8b87d6c3db617e7050e82d1c10ce08272e6b5675e17126cd70ae887b2413921f670bdb8755c125a093720c8828742dae1e510f68858ec2a761f5b0f6d8591c168e0867041382a34b9af22013c255b35e2a6640d70b738285c152e0c5736f8824b42c6a1717050e9aa84b52e4bf0a06bc2e242a666357392b826742b3a17370e7b824b48322155f0517828743ca24ae90fee58d5e17121e3d0a99827943bca0bd705878787c3aee092d20c885bbc179e0a1d0f289585c3da216630b1d824ec3eb60adb05fd8289c108e5ba70ffc82df43c721c750a465c95e10021e3d0a999c65c2afa1fe304098304c3b6e15f704969064411be1d2f050e879443da2163b0fad87aec120e1ec733f38777c75060a5b0aad85a2c10960a8b0615820ac6c626cf13ccb82f542c6a20e305b787e4c14e21d093b54874c4ace9799785c496ce4aa724997852e8c682e32f6df10b1a93a5ccb9a092d0fbb9aa5ce9814e978a9990c44e9826a970bab82874bd955a97a288954e2d52f41912c189325c3fa617d33c88829142d16176b39785325e10020a5b0b2d8796c2ab6168b04c58762c1096) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9981a6b3874d3d3031fff0482854143a0a0b050e6a82b5412aa1f550b1782b3d44029e80ff40c2e243dd21ce905e467a0617121e3d4140877543faa1ee90e7482f243d7609bb0add9d9f43eb614db056d85dec13f617fb0e6d8789c970e44bf04fe9f1843d061c831b28829e410098281f60082245a1020bd5041a9ecfc2ac61e510a6890c742c761e3b049d99a243eb614db056d82fec144e15fb047d8749cbabe4b8723868270c14f23650e840ed805ba021e510600878f43ffe14d1218e858ec3c76093b0a9d99a24397e1f5b0a6d82b6c3db60afb05fd8289c3bb615fb047d85a1cbabe1d35048a851e452a216af1b2882b6416fa1d410efe83084c2be683f055882bdbba030b890a9987ffc3daa1f95042a93efc15b608fb0f139091c897e16af1990872fcc2be683f057bab80429a2163b0f1d87d6c29b61ebb043387eec2ace0bc90f399b3d43946155d0b79872b41551ae018600821442ff238030ea06d806171215330bad8736c3eb60adb0b1d827ec290e15bb05338534414a20bc9058a874d410aa0bf90f398728c16f1a2018fff823943eca0b650e5f82bdca27e16aef600d7c3c125a1e515a00858d49d4db40185c4878f43ffe69ff05ea820d4a67e175b046d8736c13b61f5b0a6d82b6c2bb6163b0bbd827ec38f617fb0add8299c124e14d126b385c44397e0bc93cff873642db21e6f05be85df41532470d0abc877e49aa21d930be98296c2d16096b3cba8dd743aba0968bcffc7fe438f20938b4ffc300417127cff217f90c9cd63a431d2b4a9d9f43a821711056c82f243f2a72ff056d823ec3c4e664eb97fc7fec14ce5d7f309e50bfe2fe27f7ebe7fc2e242eb608db0e6d87d6c29b60adb0b1d8521c2ff615bb0a6885c4417921f9529df8df4afeff0c0105c487ffc9afe1cbf358e90c74ecfa1d410b8882b6417921f9536bf82b6c3ff637d32ebfc798c2c096d7f8fed91afa9aff0c010fff99acccf7e1f950eca821543cde4fbf056d87f6c11f6357d0b5790e6c98fe1ebb04dd87d6c29b6163b0bfd8221c29a21d110ea082b64ae3a093933fa8598c38f24874a63fc762417120bc90be4935443b2617d3052d85a2c18561f2b04b59e5d47b425c3f0ed4854929f7f093b0add8299cc27967bfbedf82b6c12761ffb05438df4c29a253bf8e9a8798c2cf20a04bedfc300417b61fdb047d8789c897e56bf0f5d826ec3b761f5b0a6d87b6c2c7614870bfd87bec29a21d350e889cb4c52a156bfa35f9f2fc29a146bf860082e243a2217110ea082f2415b2157133fa95c72f97f163b0a9d87d6c3db60afb05fd85a1cb17d44bf8b9c914cc3e7158bf860082e243c7a1d35058a82f2414a22951229982b642db21d4105be874443bfa7c5ebd9fc2e2439b636ed056d87d247ff9533f8a998de0c2c761e3b049d87d6c29b60adb05fd857ec3e4e08fb25c387dcccea5493f8b46920fcf41d513fb0af9a0fac27f55110a99504fe171208670f3387d6c2bb60bc705dd828f4932e163cbd1fc736c11f61e273b4a99134a651523f85c4824ec2b7674a0be1fc765470195c3f8bcc8300439b608fb2b8e824e43c061c99136e87d62d07f27d12b07520fe392e092d366d540fe3e3a44c2b01fc78f416fa0a270b1387d6c29b60a070a839af7c3d4a1d350e8a89232d7bf15330f6a85e54ffe953df8a998276416a608c304d28241c3eb6177b0ad3854e4146617130a628cb52d3bf1e3d0f038741c3c4e5a4f23275077e3c7a175b046d8276c3eb614db0aed85dec140e1507049398b7c16fa09d935e985ce2c5bf625f0f1e50b7e38ee1e650aa75737e18020b890520859043dc209e104ab99d7c2da158df8600852843da148df8b0e8553ae1bf09a50552820cc18661ed50a9c9946c15894f5f8b0e8255aeebf16853df955d7e29ca1e88b3afc58ec1276153b0fad82b6c3db60a27043382e9c104e332111665757e3c7a795f05be85b643ff256e704ea9512af2bf14a3054c875e2d2bf450f11009bc3cc73e46ceb0afc2a2c3f16168b04258296c2d364c08bb2fd497c973d565f85c48219c3cce24150fad8576c2c760bbb2b875497e2c5a7458b12fc7a644c861f38be2fc2ac418415c5f8b5085f62d8bf336d2c0187e2cca72084b0ed189e32f0bf4ca90edf5617e2d0a7a8eb42fc548c4d91485f85e38209c3eb61edb0a9d91f3aff3f55c30a4382a1ca7161686bbcfc2e24b672690f2a9c879742c760add1e4852e7e2c5a761f2e5c54e7e125a607cb1cfc300417121e3d0a999a43cf1c26aa10b1d878ec2a761f5b0a6d87b6c2eb617db0f5d82bec3e0e1d8705a38289c16ce1ddb0fdd857ec160e1d470ab385a1cc03e609f061e9547c39ba0add05be879cc17921f150f889747c11121c890f98969843a6a1d41140182952c13f0b890f1e854cc3bba165d0f2e9207c3ce60bc9055c8315468922ad1162e8522411120b7d05889347c3a695d1f8f2e95e3c15514d1f9f288e3541129551f85c4854cc187a1cdd056e879cc17921f112bc79c93ac23f5c03054585a2c14b61fd3047e8e822ec3f093d05ba9ac6c2a19461f911a82df2f43f741f0fab8543c2d1e1e8f0bc78313c149e16850b0e9b07e129e0b0b27135d07e1166541f8ec49afbc3a920857303e824b42e2d481f85c4854cc3bba7d0eb00fc30041712165106289c43c17921d410f2e95e3c15521fc11958830f2d7df41ef0f5e82acc2b6e1f5f2ef79f7be2c3a15beaef7c2c2c9c1a2589052d8556c5252168b042582a2c1856082b1b1885c24d1864e0ea0f7c5874a79e1d1f04af878dc2dde155f0baf8237c291e0937058f8537c1616168523678300417121e3d3c7094384d54247af0eee9bebcd8de1d4105a0999bc3eb6163b0503827443da23fed1b5e82f843b8215c10b2887944119e0bc93547820bc2e4609bb15b69064429b61caf0ebd82d9412721f391b2885f64f8c215fd0bbe87b14138a1f2505f287454cb4209a318e28538c3e327a750ecd599be3d761d870b2382d1c151a09ed05c4909bc2ca22b14a137c78f4a2ba6e0f05e65b1be1802) (ReplayFast.packedGroup 6 0xab56108c2c7c2d0a2374fe08c7d9411ca1df6ee08c3004171215332d9c954e415ba1cdd0f398257417921ebb0fad820ec2c7609d10f6892e24a42d98118a4682235e02208210b019299be0230c017ff0874e413421d40f008c30052fc21e3ce008c200411823bccfff0c78f51fc2148d0446874e42ceacfe18fc182df31fc368750f1e7df862c7ab7e1851eb5f8618ba35b4cbf0c27d4c299e7e18422874234fc3089b0a4d85a2c131630270ab59da9337c3150520c87af8611ca1f650ab282d9429be1f770637872bcac1e1cd5373b70f865b8609150a4c85c44c21ddde18b429c8db3bc3413f309f8c05cdf25cde18e6d82b6ca74e3711042a8820b2bc316853dd38bd034bc31fff0606a1d8413c615e30ef182f8c156616b3042b8295c2b6e0bb70b278587c10be093f0b5f874f4117a08bf05f485a15ddc3c2e10ed2adb85d9c21e653ef76db878dc2a6e10f32941742b7da6e1a92c827db8dc322010e458219c14ce1e670adf87d6c15b615db0f328319411761cdb05dd827dcdcce15aee170ed384bdcaace10adf9c8dcbbdeece18f0e827db59c308e53f99827dcf43e705cda70c54143a0a0b05056a8255416aa152f04e7ba3849c1a591b0adf7a38610020a5b0b2d85a2c13161f2b04b585cac3cd65d8d0ad782d94293209156bb0888044e861d950eb78d7343c4a1f210fac75d8610ce0a670fad82b6c2ef65e0ec3b0c22cd36c1fb61a9849a57b76c308e53baf76d86432a08d8cdb0c7ffc927e1f3f0a5f8265c2b2e14b70e5b82e3c3bde0bef0f4f85f7c3fbee9810b4287ffdcc421cbf0585b4485aac215e94b50755863ffefa6105f2a5a843ffe17f174b085abc125a66173a867a5863ffe0b85048a82b3cfe1e1d4d040087f64125a79fd0b919d1643dc696c10f2a8566c3b3614c10ada85a2c131616ab05d58226cd1d6172b0ed587c64de11fa61f35082f55ad4217f10fec9fc3c3a9a1fff04969e7f4cc2e74593a8687e942d5e1e6f705082b6c127616fb0efd87fedb0c2c461055c872e439b21e510a4c9e7fceb19c4618fffab6842c5e1e513e1f7618618021e3d0bbd87dec29f61f5b0a6d87b6c2eb617db05138776c2c0e0abb5bd087a642d32644d05be875043fea17710628856836f43080141d0a6e841442177106289474c2b4214c10aba878333743080106008750416821cb128e982a242a421d710f068d4d4136a0c20c1d0c30043db21d410e58873142e4a0a88d6d0c7ffd834217990f6c82765a3421f393e3085df48e1a77b50abc82b3c2e463b8d0f71a5b042b7a2fa10acd828349e19d1a18600878f43d3216993df3706863c7a1fff0b9c824e417fa7c610a4c8780c159e17231dc6989a52d81d6a18fffa5a874d420af6f350fea854d431e65308f89f44fe1dfaa18fff82bdcfe1eef2105c487ffc3fb2092d3cfe9985ccbfa750d0b579d1643f4a1e6f669087654172a162f2af3b828415b615bb0b7d877ec17920ab90be4a128455ea0acec250c20042e463b8d4b6087b8c298215b50acd82604f21a15bd0b45855647819e0a18fed8789c3c7a318115aa87a642ee20c51230f7bc8610021fff0b169200cecbe6c5f0f2a87e9418ca1e6f0b57b34843b2a162f1f988218c2b361d9b0b458262c175617eb044d8756c18361e9b3475878342a42499b28e98248c118217413d5c734863c7a15630e9a8521c150e16870fad82b6c3db6175b04838289c3a4e318115aa921343d32644d0bb88b6441385d1218fff87694c23e81210fb282bdb02431fff13e8a880416ca15550baa875a46c6216af0b159503c3b161c9b2e4779887268208e50fff87f65a04215690af4bfa0415ee1ebb0add876ec3eb60adb0f6d85dec3c4e7a3f358794ca4664276950f37858bc909aaf410e4a85e942d5e0acf0bf2b60844fa20a8b1bd089d342d16176317b1760866c5a176b047585a2c3b160a8b061585f2cb585d021860082e242ac6c5c12b2f988f49ace690f0b1d878ec1276a5810fad8536c15b6175b0abd87c1c168e0a270a538751c3e4e08fb05d39e8fcd61e63f519909da54a652bdc1062885764134271f504b1829543cd2082cdee0c30043c7a15330ea085f649f42082104cc85e0c1466f5811ac8853cc2a99c5c18fff97c3c125a65fd13e882bdc3a9acf4121ddbc304292adac10567a9b042c5e1d0b3cfea5b043c1a09233bda87e8cbf6a2d210acd85a2c2e36089b279c856f32d836f6b39d987b8b4d836b0f0f2882154f9fe0adb27df76b0610020b890fff85c8d8a82162f35878794410aa1f950eca82b6c3cde093b0add8791c3e8e1dc70a6882f24151a0be10be495c34183a16df0aee9bfd42aea152106169474c134608c10e718742c656a17e518e27c3063ffe1d350a4382a1c3eb60adb0513823ecd61e664f2994858bdca82af41e5a0878f39e831e3d0fff8542c9ace0867053387d6c15b6177b0f139ac3ccc9e53290b17acd04159ecb41b0be82a642bb20b7cd9a0c5c8c771a5eeac9a0c7ffc2faa1fd5041a87b5584825f0f0496997f44fa2336d057b90eec3ffeee410b17be505ca830acf0b91b1506771a1d0b2f757e506162ae941056d87474c7e9e941860082e242b760a7b1be982f2413ba165104b490c74d63a15710f3c875042eb6537d04ed7b90617126b0f0f2882b6c1476093b0b7d853441152ba410b3c8df4c3cc6549cdd20c200439221cb905a095274a3a609a30a9094b643c19d241856da490639b6e241847d8789c897dc241f3c09a43c2c761e3b049d87d6c29b60adb0bad87aec2af60b4705138529c2d4e0b070ea3823ecc7ea0c33060082e243c7a15330ab1988f4f47e53293327912fc2f060b7d0bec91c343d3216030628826852f0215b30f8a8258c39a60bc90f6e820b32f03ad8105c479e078f0272c3348771e06c47a690f0f1e854cc2c761e3b049d87d6c29b60adb051382c1c3a8e1f27047d82e9c6642532905198531414061cf33d78bd6035b0308953d78872a42a99f5818ab185a8c115a1f2d0aa6796063dba0968d2c0c58ec2a761f5b0f6d8219c2d0e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1635049ab21c43e921fa9595887b453e62a6b13d87721c760e217877fe88211b60e30c014f98a9ac43a82175b6a188dbb43eb6167b0bbd8281dcd621f38d7d8c30041712e3b10fa4a4ec4111a1ea16dd887d6c2c760bc70b1e852a5a761dbb1859d8d4d413e2096d051e8209c3db6153b69d8c5a1413a193b1c5e88211bc763c3b10b42acac387630c0105c485234111a1ea172d887d6c178e0a3d0634825b4179209f11de4826ebcb630c0105c485d6c3d761d4105e4a8cc417822190f4d8c5a159361a9b18f268724393630b897f5885d6c3eb6163b0e63827447b2a14a90594856b3fd630c014d988542c17aa16350e45876fc3ccaccb16d5887504dc523234f358c5b141731a6b186008210c291a0bc104109a223b5636e29060082744178215c10ed68e01c398db2b1860085e1c3f0e08470fad8536c15b60ac7049d87b4413a24bcf05e0b48c39963b4b14658c211de9630adb291f6d2c61802d7310ea0a7cc46d7a163b0f1d87d6c29b609070f6382b1c3d4a0b6f4118878c413621daf0afa87db43bbe16ed053888cfcdcee1cd50e8467cc618020843044682a8413421ed11f6485ce3ae63151104e8878ec29b60ac75d9861cc6291a08210f9c6ecc614ea0a5d0f5666cc671820adb047d8741c108e16c70ae3a44c586627049411868cc694520b88e198c3004bace43b70f68827455a620a7569186b4c618020b890ea092f3c39421f91042887d6c134a093905e489fb410761e790e48664c6180208435498c5234111a17390f9c8268410421d40c898c769413aa92310f5d87d6c2c761ed104e8a7f44108608e50edf82c2c3fb2156505b282dbc3b5e9a314df09b9dc3a5e1d051b438573b34630c010b768777c3eda0bf5058687505a46315c10ed6648c778621f5b7e188d12504630a5d22d47f0c6e0923448de18c58ec178e3340ce18c7d951fa209355018a60c42b127c176a18c2e242eb61cdb0fad82b6c2c7615bb0f68b3d4413a1983185c4822ec39761f5b056d824ec3da209d12c6f87ea46a69a03184c4822ec3976ffd18fad82b6c2eb6523ecfe8c3004291a088d05e09705b1fa3b7d10b4291fa36fa3a3d165e88562567a215890b4282e2471fa70490a9d82f243db60c6926a072f4639768bd1856d85a147181b3d18f5d87d6c2c7616851c7e68f462eb62e6127f360f4617120ba70fd3952a415b615db0fe385aec86518dd1860082e242eb61ebb2166657463c3a7608f2e8c7ffc3abe15ed0b6f617462abe47e75ce8c2e242a661fff04ce856743fba1fdec4e8d2e1c39b23c50d8e8dd80d38a1d1d1ea68b778323a3162b17cab414343a37237061ab7b44d34dfed185979de7c931dded1856d872ed3bc1eed1c76887bb415da0bdec768c537c2dda1e5edb68c52ac3956168b0ec58226c173622950ade7eb46392a1524dd68cbd0415b61cdb4a687ab46136a148cd568c58d44402210d35467cb46caceb2d18600878f439b608470f13a3f84111a148d0e3a829d494cd9cd18b9185f944d91acd1b5ce87ce399a308fb0f138d10d1fc26b9cea68c24d4bdc994d1842394425b821a4d18b1a9bc7389a316352bb561347aa22150b0b1a824d444021c8b0f858522c10ce0a670f3387d6c15b615db045d85dec2f0e1cdb0f1382eed1ea2152d6aa8a65439ea30b292c2463d463e6608010ec4bcd443ba20bd10be887f443c9209490bab830dc156e1e01058087e24149244ecf9a8e4d44131e1c9f355064d477aa21f8f0ecf855454bc295e105af6f547caa215050b82b55456aa2460f04178523ca011b55199469239baaa30c017ca8878f3caa30c010f1eba54532a2f9518e5a82ad54bc2c210cca8d179cd541e951d0a88743c11de091f37c9855dc11d21e657028bd64342a3fa514e28705463cca611f5788b81457622744d2b07aee443e12168b684885b8c3dc6089b28909ab9cfaba3d532d237e946e10665fd330b8d3448bcedd1179289239c3eedf251860085624131249ed7e288d10d1fc217c13d1a7f14629be750d0e5777146f952d990ce28c742daf22441d17ca73146119609eb0e86a21442a19d4518bb5853ac2d16178b044d85e6cfcb9f851854587e2c2d16084b0acd85a6cd5cdc8518a5892c3310a308010468a06443ea1d0518e65858aceb4de0518bb59b05d4721c0518b4a85b5300a3468d04007fe4610021d89119f87c242e1208710bd882604126229af0ba475e46cbfa87910b458232c883a75a6c3c8c30adf621fb9184b482f2377230b9b0fcd8762c109617cb0b65b3643172315a70bd387d6c3db60a270a7d912fb4723176b0475853ac2d161d8b0bc582a2c2f960acb66c8c5c25ab221f08fac8c76242dca366ceac8c200411a21f510e60896138b2314f339d3616463ccaaf110e846e646f74ed991854387f1c5bc20a3d05c4854cca74e37110f058cc0b232309330f198224c2e26248cc0c8c2b04ce05fe9197ca9d69b7d230c010e6d823ec108e1e2722ee875051fc2438f059c75a4610021d8905858ef955e22560f0f8485c242d821cc10498b62442d160c2b0b558226c2e9214b904d48754429961ccb056585b2c13161d8b0bc58212c3b560b6b062d8796c29d61f9b0fe985f4ca24223e70f0a886fc4391d8918ec48232d76221d510f16826a42f22740d0ba4742463b120c2b0ba4830a52e221ccb05658762c2f161e5b0a758f8f35e23082b04258556cd5821fd2db88c789c174e24a0cb88c20043b1208290498896143aa1fb11a0f69d69b762308010ec48232c3b9608d10fa887c242e1208290e608748413522c60d188c566c3f36168b042585b2cc9cddd118600878f4396a0ab50f8682c7b1a2308850fe77d446291ae0110446754462aa2a5e1590885d5c3a1e098f0fc78593d522252372d4790b7b52231fd94488724463ca26b8ec488c2004b51e154f0b4282c2c5e820adb047d8ca343eca156505b2871dc3c1e0a0f3a609b9dc39aa09552b07b004412421e2153f0b68443fa63b1b0be97684614b6155b0b458212c12d6082b73f09da9364230c010f1eb7784396a) (ReplayFast.packedGroup 6 0x84b29ce92a3b04530c0105c4820c42b121d56ce14d917525120b7d0ea9a592318531685397a7d0a6150a1f78da14c2e2410ce1e670fad8576c178e0bbb1d327e0a63a5aa488dc14c3004171215330418830c4126e158917f68c654927e08bb0e7687d6c3a6e08676bf07ff263ffe149d0e4b85a5c3e6e098f0af78227c393e17df041f858fc3c7ee3c945e48257b0f930adb308b9a69b77931535051a878d4f74e6116d5e4c2fa52bc1cbc985388ba7317930a1d79e4c2fa5e5a1b3c9840085484685193c98e6db3343c7930c0d62e4853dc3bd2adc8fee4c78751491bdc98bad8276c3eb615db31016b7262aa2d5c94ac48722d49a2fe88eae4c53b43e3aa5e10ea1874fb8b93155105f4b672533921d3eece4c750d0fe199c98e45aed83d393089b0b4d85a2c10961f8b66286c72746226ae6e8e4c78f42a6617e30ff1871cd919215cf65a48742d69929ac91a6882a2c3f16f8510b458212c1196159b0b4d9d0243b7e8cc90442bd5243a5d9ac9c564876fd5593bf493a04a032315931c8b265482e9c2f4e0adb0f6d87f1cc22e0c470b1e85e75491280c917e68237c1086ead0c664f5d25491208deda64c53b42c3a1dbf0f32ba324e812089b0b4d85a2c1096404d5d887a326c23e34d160a87232749121d0b046fafd25019274090edf82c74390ad748c064d97f469a2d790dfa4c226c3936169b0b458762c109608cb0b1587e2d5691d74986008722c2c661ec30ad385e9c3eb61edb0bad853ec188ea930d5a4cd344eb4dcb498ad5876ac2d16098b05458532c69a264e6d1a4c722d07a21632c1a4e992411bdfd49aa44830037a93175b04ed87d6c2bb6177b0493b85231a9348e75cc87d5262e460a11057197b9c2ea1e54985c4853a42dd20bc8c2a4c5f946fa1f9498fff85ce43e72acd10bcc921343cde16af0e4a85b542fca1fa317e0785263c7a5e0d30c887ce302930c2b0b1585a2c3b16159b0e4d9d024d5cdce49ea2885b531c930c0173249da5447825c5ecb24c5a0c3ed9e64984429ac3b4c9309e3055fa92230c931fff0b9f822fd4911da49f5249e8346641ea49a4869e834913a7a5cc524e0924142e0b977bf88750c3caefc110e45a762304930b890a99bf62439ca1ee504f2877942a1e15ef0ff78207c2c3e0ac951c48547c16161d430fb2ae1272092168d366d873b43dde320d4424c2a1cac1a0adb05589943320930935249f873b43ddec3890ea687d74d6a61fdd05e785e745a42159b0b4585aac2fd61c8d55c485d6c3eb6163b04e887b4417c20a912c7a983cb5713478d0e5d82b6c127609d125c482f84b1ea0b4ed1c4c722cb0bdc38985e39814c3f8dfd89e144af62789a29588eec4c2a2d23a19d89a4819ba6c9b4e0adb0533b26248f1a168d52c4656263eca1685292c6962618024903374d9369c15b60a6748c4b7a24467ac989845d85aec3eb615db0513a062323130add0e6eb3a255d121588c0c4c7e9c8bf9fe898e9f8e685a511de8985c4856ec3f8ec7f0d744d37343975ce8985c4878f429620ab105e487aec2b760bbb0fad82b6c2bb609870e638569c118e1e6729b385cb4b53a1dfd04ba74a263a8684d0c944c78f43e264d0d0ed670a263c7a15330ae185e3c107e16bf0ede821f43b6617b3448482b4c391614e55484bc2234913b1d11f468226c3936169b0b458762c109608cb0b1587e2d9211f089a7a598e9d2111d0898b42980a321130b890b1e829755a12cb090fad87aec2d4e4da705e482b6c2e0e0a874b84980a42baa3448cb84c2e251ba21d71043487ea439a647a50b42853443a6a1d11044a72c2618020b89045d8569c13121589055885ab43a8216330bb8855c439a60bc973f887a9b5a130b890bad8236c39b61f5b0a6d82b6c117615a70f53856ec1312158905e485ab43ae26328d484f2f452de1c9099230bfa43121309bf0ea1b6024fd361ced04ef82e242ac61f6537f2a5bc4117614bb0e5d82aec3eb614db056d87b6c3d761f070fdd879ec158e0aa7054387f1c29f60b2704e1b882414ba0bc905b885374147a0bd51a247882784120935291f708261712083d0b42853743e72173905e4852c5c8121d3505548d4d4acc20ad9052a7902618020b150a8a926a4173208210bd67602610bae0090fae87f74178e1fc70fad82b6c3d761f6526d3780271fe209ded004c2cd42a2e170f0e7782a7c173e1f1f0b2f8750c39da84d0c7f8c73b4927df7f18ec4875243b2e0857303e79fc629b609bad3f8d6f941711c7f1958a820f30fe31eed43b07efc63c7a153304f185f8c3fc6081306098315c3b6e0a4f050f87e7c3c7e0abf05deb1bc411be81f15af885a15cde21dbf0ea1a978439da7d32daf8c30042c6a09350e45876fc3a86a5e10f76873b42bee1ddf04c495ad49e9608bb0a6e87b4413a21f5b0f638d4d415421f6cc0f8c5a153062e6f10edf8750d4bc21eed0e76857dc3bbe4ea50b1aa5bc6dfca478cf378c722c11ca4c22e378c2e25386215f774d8876c5e8e294f10bc38211c3eb60adb059d87aec3d8e093b0fe3b73c565620bc9049a89a73b9e30c0105c487d2552e214a12c6f87344126a14a90b1e653c796e2d8f10b428e304e0920adb0b63a08c3b1e30b89687887ea418d20a3d041387b6c2a762c34e878c300417120bc90f5d826ec2b761f5b0a6d82b6c1076163b05e385cec39b60a3d0b1eb6dc42b021ea10a509637c3e1a1cd10542aa6c3b6e30c0104f88750412da3914e5b8c2e242a160bd5041a858d4126a1c8b0edf879950ae21f5b0b1d8731c3da209d12c6f87ea54ae20bc904dd8536c2e7609c754b8695c617120b294118615c62eb60b3b048387b1da2e2c97154b8d9f9c13e1c971860085a842d4a67e70af8745c610021d8905c485aa43f520c690f68878ec127614db056d8581c11f6f2710510873c429e21ddf05b785bb47cba233f052d85a2c15160c2b04c08d8c42e9209310e847c9c618021d410feca31c48a1a1ddf0ef885bb4ec9e16a50e97858e42a0a41910562876bb18e3873106007d1c618020b890421abec4106a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc5904be855f42cae17b70afb924fc29da9c30c52cc78f42a66167d0f3e8208c184616230fcb826dc3b7a087d0f7b924fc29da1f652f397316618021e3d0a99a3664396a1eb5058b858dc2f7a147d0bbba97843f9e1f4f0a7687d95401243b37d0cb68658732a059062e8b10b40b30b890a998558c107a08dd0a6e879cc2e2a1d350eca821bd47320bc90f5d87d6c1176177b0e638549c2b121ead04e1878c42d620a130f9c852bc3a3217450b3585a2c12d68e18d1ccc5c4590a1c39984338799c3eb615db045da18633b330b890a998317414ba2864c6cce4ba50b32c59952ccaf62429cef998d2ccc2385f331c5998b73be6630b33cc990eab7e66618021e3d60cc8786413ce1fbd0e3e871dd09a21f650e768ca34d93ade1905477066618020b890f1eaaa643dc209e10af08739c2fce1de70fb2853442c761e3b049d87d6c29b60adb05fd8289c2bf608fb2e257aa67d1323686d54cf5344e46dca99de4c857dc39ce1ef70e3b8755c2eee092d0aa885a15a9a289e8de4ce3265213209b70bdb8787599331f655c146326618020b890f70827843f2e16570f0e924fc39da149739c785a15313316d1744cc54cc2c76153b0fad87b6c10ce08277bf064267e232539f7f8c830dc11def718ff8ce7c643a1e092d7ee467c67ee32175732e6af864927d8f19e268a8743ee330c010f1ea14643afa0b9f0bc0821042f7a147d7c14a978429daa0090fb28558c2d0ada197d0c8e6d45e820adb0e5d825ec16f608fb0e939b2754fe2098904e182eec11e21f390aed85f6417321e6721d98a38cfa1185198496924fc29da0c010f1e87d9514921e1904278db83e2331e3d04be855f418ae1db7050f824b43c3a83497df86f86629da8a48ef0cc53ec15b61edb0add82aed4fe18e1984c4a9fc43b6215bb056d9b2742f321d930a92618661776a7f0fd0cc521dd4320a86ed0cc2f1c3f8eea198fad82b6c3d761cbb53f87c8662e2e1f770baf824dc291e0b1f046f85bbc3e2e1de90b42b53443ecaf8197154730676fd215d3052d8796c5fba168b0ec582985bb11c4198aa8822cd7031f8198a769496370330801600c87fa4189e088f0ea1a40642fe21e650f769b07b20331477292c853b4cf0dc019f5f48750dcfd21ebd0af18778c17c615b70e9e822f5ddc2b7e98a7687bb5149209f6f3f4f2fa537d20b77292cacba429da82a90ba766fa63dda5066f5f4c7d7c3a3ecbe9c4f4b8fa317d315bb0b7d87fec150e20d53b7b78fa76bd2082f76f48210ce812149b04c585ead75d1ede9b92c87ddc3cca72370a769507b6bd31e3d0e6c876548e1215151ffe82b6c11f61d074920a58a412720a830fa29d93b13d31d436ce4924fc29da8a49266c9c22343d308431f468526c131617ab6b74aeba4165e1d954920874d415b615151ffe75ba6290e0a870fad82b6c2eb60a27047dab34375d31e3d28708a0343e7217390fad87a6413b2698ed974cca0c6281d2e9b161a4ba629da493ef174d9994140da2e9850eaaf2385d315a70bd387d6c3db60a270a7dbb3a6909a5328d674c28142c0a09690a3c82b643e721df10bbd87d6c1675c4e986068742dd1d1f8e98add82a1c14cee5494cc07a3a62aa2a5e10a76bbda311d3086705338599c3cce1f5b056d87b6c2bb608bb0bbd8736c3c4e0bbb6cb47bda6125a441d0472a25a4126a153526b38219c14ce16670f3387d6c15b61edb0aed822ec2ef61cdb0f1382eedb2d24bed0fff82bdc6c62ed68d1b4c300417121d110b888750417921cf172c07b5a63ffe7695199094ca5cc927a3f57a0921342c5e1e6f056785abc392a17e56724765a63ffeb9a9057b85e9410cada28c4b4c7ffdfcd2f6690b6f82bb415ee0c0105c485a14d7b9fe69cf34bfa05745215bacf34c5a15dcd355ed31fa9a03477c2a268fb34c7ffc3abe16df0496a19242bd2a5e1057682bdbf4d3da6956d4b41a3b4d3ac695534aef25e5a1aa698fff85b7d28d2ada90b42bd2c4b74d92698a96823a50191a269860082e243da209d10b288314462699c69856d856edfd01ac698bad8276c3eb615db0bc38249d50d194698fff823943eca156505b2872fc15ee1e6f0b5785bb4dceda8698f1ea3f84111a148d04fa9f833a0d31ef547d485a155f52175b04ed87d6c2bb617870493a3f841119afa9fbd49ee9c12758fa9861aaeea3ef530c010f68827442ca20c511a9a875043eb60bc1130a6eea618020b89596882b6c127615bb0f68827442ca20c5105e48d4d42a221f5b0ea085e1c13b6088d4ed4c576c124e8fe0d6d4c28d43c6a6de77f407d6a6131215890e58822c5a862798946e8716a66c6216ed1b41830ab73530c0105c487ffdca926e6704c4856242d5e0ba52fca879bb23531f932b04786a684ce1e32d0d4c5d6ce34a09890ac4a8f44126ad430cf54c7f742a6a17dcd754feaa4d02dcea9840085bb55e22611f3a268d3454551e6a98fae87bd43fba47670f867eaa63c6a4416dd54cdc351fc1daa98f1e8211c3c4e344347f082a64662a088cd954c58d4e981d2a9853382b6d2791e2a9cae8a134345530c716b4882603055308010fff83035f65217e90ff48206418320a190b8787a3c3b1e178f0496878f4803a1ff74394851dc3cca211b1e4d8fb2c106a16350a45888055a52160f04338319c14ce16670e6c87d6c29b60adb0f6da58a42ef609fb0b9385fec39b692410f7d99d4c390689d0c394c7d946905fb29e994824b532527b8d296c87e9413461fa30fd7994842f9dd3298fff924fc132e14b752f0874b50292f85117ca89185d392b1c8d694d597d4a5222010b0787e94b70e1f652713851db4a53565f1100b64a428ee1e652713764a63aca237ccc94d82241001e9298f1e8736c397608fb0e838789c56aade29566885dc43db20a831b288cf241511de298f1e8736c11f61e2715aaab34416fa1ed91020758a6124208d8cb14c78f411f6924110209b2730c530adb049d8e9d374530adb2a61768a62d0a53291990ab344909a172ec514c78cc12661d5304a99bd9b245317055244788a62d36) (ReplayFast.packedGroup 6 0xbe91b7062416799a2de0f882ed9e5beb1b10585f485a14b9be9ff8f082c300417120831061895d7c3aadbe05a9ef8769cc07e14db0b039693b9c0b0c0105c4ae8142d0a08310618940fc3aada6058b42a7fe38c0b15d1047382fa5740b08e50b42b75e3340b0adb3a9b8b783540b09d10f6895984a16e9fd0d902ed9e5f4d1d205845d872ec3eb60adb043382a1d3301fc0585dd957b42bb61e6726b37b01613a21ed16a02856241312d4311c7e7501611760abb0fad87b6c2eb60a270623a3f853fa1d8058fffad9e43abee8e97802720176cf2363172bc7c0163ffe1d5f5d3c872fb200b0b8906338799c29b615db0e3d82eedf721dff9a82ea15e33ff3afd9497c82cd43e1ee7f90a82874142f9e591b0ba779fe6b2ba1d1f04969d19b0ff3168d6dfc96a3cf71ddbf98606b17e597f2080f3df972fe618021e3d49bc858643c3209190a8c82e043f021fbd0e3ea97e42fe2b9f96cc882b6c3a761e070ac382e1c2d8e097543bc820334bf396790e3b717e76cf216e7733c82f9b73f30c010f1eb664415b61d3b047d8781c2b0e08c70b638789c174e8c290b0c878641232151905c087ef4101e09757b7ca1de42e59f6f9ecc882b6c11f616c70ae38789c174e0c010f1e854cd185216190f0c854e4108684d10576a31e4151dd2f98576a8de325f30c010f1ebf5e52ef21cb5055a87ad42a2e0c370ecfa13e509a2cf79527c9a69c15b616c70ae3bb1e349f30b1f2373b664309f308436cc882b6c108e16c70ae382e9c2e1a0933058f8fa3411361c9b0b4d85a2c3b16084b0ee5858ac3f1614930a57a3de59ef347b30bbb63de76cf2ec7913e88d8c5767197798600878f4f71e1e191b7061de62a66413f6488879443daa08554c4c879cc16264cc30562ae1e3a6f308b916be64de76cf208f9465c68de76cf2760f254760de6174e8c28febcc743c11dedd79b74d9e65b3af30b2f76bced9e43fb29878e6bcc20043902ba790b8b6d5e6100216815d3c878dbcaf3b6790b769d83c3e118579ee28bf9e532f27236ecbcd9a2474e99979859a82c7d74f2165ee4bcc28ac3c56098b0bc585eac135627e0f0bcc30053cf21e3ce0bcdd02468a2176aff3cc30043c7a8d494f3cc72d4156a2374d73ced9e42e0a152d0474aab236cf3168f7fe4759e774f2afd8cb3cf19e48f65e6798fecad2e34cf3ba794bdc719e63c7a097d0abea70c374f30c0d75ec769e6b4eaf429056d857ec11f614db049c878ec390e14d10bfc874d344f31d0b220e709e610021d89711485c242f62087128617b1e62a660aed0f8fa31e6f186a4790b1e87ab4178e0b1313fa691e62a660c5d052ead0a43ce5b87985c482ca42b6198798fffa5ee43b4a0a350b1a8239416cafc110fdb8795c2b7e1ebf0e5f82ebc2aa2efb96bdca26e3df7336310b158762c39363e8d52f0b5ee629dafed0cbdcc7ffd19721fb70f2b856fc3d7e1cbf6fac82fa523721d050e6a87d543b9ed4d161f082ebdd3721df769748210d24826689056d856ec14f60a875adc82154f67e4fbedadcc2e243a6a0b1505e482945607214d10e88879e51ba2240d0f9c7a6e7137214ed754cbbb431373a5e11f4685a6ce73a52e6c8dcffae5a9a2d2e90421a18a52481feb9f15ca978410863e8d044d8726c2d36168b0ec58212c3b96162b0fc58d8c44fa2bb3905d7b4ae543d2176f0bd2b88a42e1268c305ef827b50571d2b99100b490414cde2b98a76bbb45a9a282b9e6f0ba2643da244f10528828f42c7a08dd4ecc632e769729c6973246d2e63ffe1551732482b6c127615bb053d85bec3ff60a8705339359ddfb2173f045f8265c296eb639057b87ffd0a721ed56d9c853b54bc23e8d044d8726c2d36168b0ec58212c3b96162b0fc58d8c44fa23ffd0a8a85abd767308652d6176ce617121fff3406a94e417920a510a68af4e41086a5e1627482bb43a0a16df51b482b3b7a73153345c8824cc3c661cf30f398554c12a60c0b05059527559d21cb8d29cc2e241152550cc29cc2e243ffe1d350eca87e543cde0bc90bd285f25227214ed340689bf32273a5e11f468226c3936169b0b458762c10961dcb0b1587e2c7b42363113e8986736c730b890fffa90e43a6a14950eca87e543cde0bc90be4ab0e429da0c1d52f085b7c7d1a149b0e4d8262c3b161f4b0e95822ac2ad6151b05ad858ada0723da0d61cc300417124ef56d24856241312529505949bbd348730c0105c4874749dea158904c485ca417920a510ab885345e07315c12e066c0e615ba2c02e81cc742c2ce20a5305ae8202c2cda08f517169667411aa1524f7ecc5874d34dafd98fff85fa43dce1f570a8785c3c3d1e1d8f0bc78293c129efbd98e4599d6b77b30c012d7685dc46805ebd98fff82b4c16161d4372ec85fa43dce1f5704878543c2e1e168f0f478763c2f1e0c4f052782fa50e5214770f3287bb42d0ad4d12713797663ffeffc9476c8278c2bc61de30b598215c14ae15b705db8593c2c3e085f049f85afc117e9ed904fb877a595b217050e96b30633db31e650f76977bc17d284d0c76cc7ffde5b215c30bcb87adc3f1e1fef0ecf830fc157e173f756cb9d642dedead98ef48554595b3a5e10a76af623e5b30b890fffb9d656eb2cf594facaf3641392a7590e5b6f366171215330fffa9364133a159d0f4b8563c153e1fdf0ef485a14ae6da4d98fffa9d64132e159705c782fbc3d3edf5952f0857a429da1ced0b6f85a143eca6fe527a5a5bc411761f5b0f5da89a3beb317057c1467d663ffe0af70e7ba9d639eb31fff04f7a9d643bddb7598fff85cdd4eb214b6f3acc5545b391a759f90c82fa417121533572c873943dca09e50ef28285c3c2e1fd70587873bc103e1e1f0564875dc3c3a9d590482824b514919d59a49f873b43dde1e3d4f2c858d4125ab8490a8287414179e0b4f22e9b05642eb608db04ed87d6c29b615db0bbd827ec2ff6092737a9b85661532470d0abc705661802478d0ea0852ec50c27b52cf2cc7d95109255c2d72cc78f5953209050a82874142e0a095505aa87d5514b2)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbb655de4a35242c6a9184e3b2c736d26c9876597a0aeaa5ed09bb6585eb8543c29de8564f5b2c7ffc3ece0a1704cb85a35779268e75d6864d96108e1e2758b268d9618020b150b88926cced85bd6584eda76a57a919d658add876ec15b61edb0f138d10d1fc2484ceab2c736c16f608fb0f13a39238acbac3905e46159702ca155f75e282f1c3f8e1f5b056d85d6c144e084758b2e3f859d0a148d061aafa442cea57ccc0b2c2e242a66d1850f7287794299216ef0feca1994179e08856632875dc3bd21f65431496e9b0ccb08f94c32875dc3bd2168d0600875dc3eca16852dd382b6c1476093b0efd827443da2d4050ac485705a14a1c90ce32c2fa4b0bdec658421be71358cb1fd96632ec09411f29864fa32c30043c7a1fff0e5a82ad439de0a9f0f4fbe19617d2c210dc32e4b15b0cb1c8b49426619617121533541285545c84aafa56fd287b9413ca0be951c48547c2d1afa250585b3e93bf4b1d0b5754be8959f49afa58ff7bcf239f4b95255bd2a6095e5a1b7a5860082e242a661ee504f2857943bca14c905d982fa42d0aa3892dd38547c15b61e65051d824ec3bf608a70f688274415220be15952828b418a2d0a505a7872442e460b4105e0877042b82e6a50bd787255634a1f2f1f1a8731429b60a070fbd87e1c3eb60a277ff06c6976cf217e5561285b542dda176b0fb587bbc2d16098b735485fac11360aeb060d85e74391a7409342f8df33cd4bb6794b92a62943e5e084347f090644144e16ed0fad87bbc2f0e1ef51c8a6ca9618021d895b3c9579c18a2d0a505a7872441782c8a50b2a872543d2a17af0ba4a5c943e5e15314c528210c5a4241913fc685bb42f3ae6a90f7766296291aaa05182085e1b914beb257b9285ebd2e4a1f2ee852c78f49712175b04ed87d6c2bb6177b0bc38249dc2b28fe15792c2df42e721f8304467dc962fca16d560bcb39232e4b0c0125e99077c3922aa050ee0857051fc2e2e90e627ac96180215c5419287cbc97a63e350e488536c3b821d7b0fbd8c7b3064bac255e8285bb4108674090f77b0f1411364b890b4582d3c2ed68548ca92c2e242a66b6790ab4855542eaa08d51b1885da41856605d0b458566d424a88250f7282795c24ba3890a8f684976cf2740962d4bcb443dde16852dd387bd43eba0adb049d8791c3e8e1ed1054682a443b9a09a318bcb25e3f44bb6790ed2828d42c6a08e505b285595e5a21fef0a8f87cbc2f5e0b0b0e4abb0942eaa1769302e9d0258b52f424f612e3095584bb6797422a6f83184b16ed7a12ecb443dde0adb0fe39bd83c84b0b890a99826742b3a0be95ae2aef143fb998258f1a9ee9de789a8258b0f824fde7918825c962bc0963916b104d812f7f1439de0a9f4688b85e46d421ebb0fad85e1dba21dfc5d9e2bdf133f8b15bb056dabf1639b61e2747f0b8903ef8b0b890a99bcf24133a159d4de29d05d73a2b5c55de2c2f1db78b666547f066f16110a0a2ef5e2c2e242a66099d0acea7aa3e78b1535308b6cf16179e088505f4b3713c78b37831df0b3a13878b1e3d0bad8276c3eb615db0bc38249ce4cdadc58b4aba1139b8b86295968637163c4a5b1d0b126d7162d0a9ea905e387f1c3eb60adb0badb3a13f38b1d895b3caf91429da92c505a19d024188609d3044d8526c39360a9b0b458262c3b16178b0ee585dac1156156b0b15829ac6c62b2c55d62821c42f622e2d0ba4b01442caa1fe510b66eb161002c0510b2a878942a4a7e9d0fac824841211b2c58e4a85a15858992c58edf8597c137ed184e162c20043b121e3d0a9987ffd6cf274090f2185bb413a6089b0a4d8726c1536169b0b458262c3b16178b04258312c1656176b040d85eac2ad61f1b05ad858ac3d560a6b0fc585b5417ca8d450f428589451c21e590ed8858242f620c0904c085d24182a162904949353c16321fa304e08202c136a175d0ba6873355cf20c4d0f1182fa5da8a16230f6785d7c135e14990a46855e450c21f86f6a2e4915f28ae1797968635163b12b6790ff285f943f461749045c8202c175216f8fca2c76256cf21db10bd885d242f924d4f0ff287e8c15221caf040582d943aba857905eaa40144401be4585f4876256cf2af853a048790c11361c9b0b4d85a2c3b16084b0ee585dac10b60a5b0b1587e2c6c62cc450bd885d242d2a16d5742285855b70992458f1e854cd6cf2097d0bf187f8c10260c130eef8237c13dae9b0e622c20042e121d090fa082604124298450b2ab0143888b1e3d0a998308c2c4656170497661167a9ae8458ec4ad9e4e812089b0a4d8726c2d16098b0ec58772c2ed60a5b0ab5858ac2daa1fe5310485d235f0b1dbf0b2f826fc29be0a1d796875e16e812149b054d8262c2f16156b053587a15d709db858a898764c17a5eb85853887e4c51c1cb85c0288b8b4ac11f3858a6f82fa5a70bf10543b08210c7d1a1685044d8526c3936169b0b458262c3b16084b0ee585eac2c561f8b42c2a75e3cb0bb6791b1889f45e3098585a6acad9e46c6227d15d9c82ebc16caf1855d7485dbbe30bb6790bd2b09e3a30b0be968e864616d6b669a7056d8211c3c4e8fe17a886fa176cf209050a8282c1530f20b2ee742c30054d0a1e3cfb42c30043c7a2f41056d8736d4d0b08fb04238789d3021fa85860087b0c71829a85856d8736c11f60847549862a1610ba485f0b1e6ca1617d22ccd4ffc64a1611ca9084f142c30043c7a1fff0aa0858643c3209e7046b82c3c2b1e0b8f04278793c3f021c7d70428210db10ac4858569a1216391608e50b0ea4213b10b154f5d3c8523c143ac905061a828d45e8238e10e9c6421617d2a604f042e14152a0a154f5d3c8523d6a0a17f10b4682fa42d0a2f416482a134415b616350ab285bb43e7615c704d394424151ee8990f68854ccc27e16510fae87bd4178e1ef1047687d6c11a6164705a38302cd4c9bd0596908566c2f36168b0bc585aac29d6854930796d41638ee1f65648265416391608e505f485a1525f185058a76ba4142a9eba79050e8523bd20b0b1d249f8523b920b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x148f0b8b820bc119e14df53acb534413da5209665abaf8416ca15655954872bc18dec0111d41829c41242da10e65acea0c14b67b3f7db085a2d32aa1e510f95825ac15b64e4f2e1fa46a418dd98b5e39a878dc163e16ef0a4782d7c2e2ed7350bf8b7cd417d2161d79c287995a9a241eeef9aed9e411d209ed290485875e70a0b0b0f32b3aa3ae6bb6791706bce141616a758e39ac55454bc187358b0e8547de709bb35860082e243ffe0a410b20857242c2e1597052b8595d5a6ae335e19aae9e49ebdc335850e87c5b066b0be97e9adce3d3a6aba79669a674d612ae08e52e6f6b4d71a6acd35d02a87c5b1a6bba79642a8255b6a6b0b170b1b873bc153e0c5f6c32a65e30a6b0b1f7c9ac2875e8c9b935850eb8553b26b171d70aa664d6163a8564f49ac73dc2e3a8564e49af0f55c2aa1ef70ef4a2553a26b0b1d70aa644d744d2e13598208a033426b0adb45f4704d62a66c035721a829cc2ce6ac350baf821fd12aaec354962a68d411f25309631a82f558889c635ee1a855bcdec209df0b768f973346b092f16908566c3b360b9b0b458262c3b160bab0bf58586c123609cb060d85f2defa9dc35847c876558889ec358e45bea13586b0c0d5d3c9b36dd72a1c8b3014a50d615da9154f21af60d42a7e8565421aee9e4167e1c8b2ce1760d76cf2e7d50606ae9e4d9b6922957ea8547c39167f9f0ebb82bb4ef05c0358fff87cfc297e0bef0fefb6014181a87d4d7eafae55f7e21c8b6ffc7df5615a6ba7961eab1f550fa9e7d5c2b2b855411bdc7d58aa8baf530fab1fff0f9f852fc3fbef8550eaf7af5717aa0a3f0a9fa159317abb6797df8b461512aa17f10ea687235bba9c3d58fff82fbc103e1e1f5db2777563fb21fff6aeab97543cca1ef7057b857dda309d5d5851f854fd0ba1e5d5fceab855411bed1d178027e7563c7a15330fffad9e414fa082306118288c2c461f3f0baf87bdc3f7e36313c7082cb586aa1ecf0b91a734428fe09af63aaa32c51eaa163b0fadb03543f4608010ec4ad9e438fe17ff05ff877fc2bfe09ff0f7f85bfc15fe1cff0a7f823fc3efe177f05bf875fc2afe097f0f3fb13542c221e1104c09e4342e62174905d8824243d2a09210f7c71356100258f5042685efc2f3a09b50b3f87f75cd520a7f0eae8277c177e16ed59e4853047799c0d585f0963d4109a179d04da87f743e1a0add0afa8d4d31eab09d10f68bdea417c215cd2c7a85e753d51c7558bad85b6cdf5e3d951c5487d6c3db61fdd04d882f84398e14c70fae821342e5a09b504d670d561712dd551b7687d247b29dd55860092e242c761e3b0fad8536c3d760b470afd9e65c17aa0835152e82de43a82171137f38d12332ab0c0105c4824ec2b766048c4aae70c43dedf1558600943851962a930c8aad336413bde1558f1e854cc3ffef85504f185f8c3fc608130e398315c2cae1db70bdb8293c143e1f9f055f852fd08aa17050e85ad9e558aa15690a9a828d43c6a1de9308b857dc15b61cdb047d8211c2b8e0ba73c2fa64c43ccacea933f38777b58abb679722a82395469215f70474854b5a391e4558edfab9e5386215f6c22ac2fa5f7e1f8558fffa215439ca16170beba7e543bddc8558472ab25310ab1fff502a8295c176e161f4fca822fb40ab1fff57ca85e5c3d6e1fef0b9fa7e56d1ce87c963b26be563ffefd950a8582c2c15aa8795050b8785c3faebb6505f761e57172a168555cabae5411cab104f5cac255d2589ab95843b82fa57fc98b958fff8565c396e1cbf0472b1d9415b615bb0b42b2253fb2b1fff0b42bea542a0a1d055cca8565c396e0bef0567858bd8eca0adb049d856edfd027b3f373a6e65618020b890b46a86543dc209e10ae485f9c3bce0ad1556882fa5c529a195c74a82fa5e5a216d70e6baab44931d9e958a9987f1c14ceb7e116f063a56171215330f72827943bca1fd705e782d3c17d27ed2fd4ac300417121fff664a87b8413c215c90acbb7254146a16350568b8a562c76153b0fad87b6c10ce0827309f7725615a2093b056db4393592b0ad37812732563ffeeb65420a852dc396e1d8f05f785a7d8eca0adb049d856ec14ceae15444a9359d912bfe817734622563ffe1cbf0fffa825415eee5497602682563ccafe81578aac81410861fff4b8ab54543cddaf15db3c8d8c42c561d8b0e4d9d025640997158fffbb8542dbe16ed5902ad9e418861e433a048226c29361c9b054d85a6c2d16098b0ec585e2c10961dcb0e758206c10b60a5b0f758546c2c561e1b0fc5b2014165aa914ea8ac78f5540a98a50bad8276c38ea1f5b0aed85dec2f0e092757926a45610020a710fc9ab7143a120a6d05e9831b5b70a1f410a90873d43e9a17b505a69631bdc2bc3c551346b8563ffeb6790ed2828d411ca0b650ab287d94397e16af0f3782bdd282a08433a048226c29361c9b0b458262c3b16176b0bd582d6c2c561eab1b18ab7142d2a16ed04e985b542dbe8d450bf2b0f142c5ee3c50567650563ffeb6794a34b41a42dbd8415860082e25aeca15d10418830c4146216310f6487d5c146e1d81046485a3417d2abe5043b8722d7fcb08e50f1e99d9c5b5a0adb0fe38299c5bc20a3d0f618a6d4111a148d11968569c2e721f390fad87e0c2c06698ed5f2c2b4d7bca163511008219c14ce1f5b056d820ec2c7609d16d54872437bcb155142f28769418ca1e6504eb8755d04523c550a5d8536c1876160727ca872430bcbc1e57672a13956cf21fd90fb282d943aae09d73a0785bb43a6e1ef537b08fd84eb85c1e58400876256cf20b4306219d0241136149b0e4d85a2c13161d8b0ee585dac115617ab0ab582d6c2c561eab427287d9416ca15650eab8275c3bae36310b4aba1142daa09d30ff2a35142e928dc50bd885e14cf39ece5db3c91074cc2e9f650eab8d8c43a9a498f0b6b8b485f1ca84e5cd02b4393f1cbb67905b28559413ae1dd7350785a5482ce16ed0b6993873a1cb1e3d047d8211c3c4e8fe10446852342e721c7567f067d962d1208bb0e5d87d6c15b608670fe3984fbaecb) (ReplayFast.packedGroup 6 0xb4cd052787e7d55ea14ed7df86d3361002c4cd0a40872051e9a1e56e266e2334137a0a5f0e45a4a1429da1f1d058e9d07c16ed88cde866abf65736ab864e866c3035419adef504a7683373cea14ed557a6033610021fff054085a0417ae14b70edb87edd1e9baaf50e45853b52509d74d8ec785a7c3d3ed805557a83035cde9fb4d8569ad5e5b69b1fff66a682cd4146e14ef0a4f85a7c2b3e1f9f05f4a7534181add4d0a7687bb51e320b76eea6c24b4f7199d4d8e8f85a148f4e8764e6a6c78f42a661fff5d3caf135b49a0c230511829cc2ce609b70f9f85d7d929a1ef70b42a3fd3929b155105f485a155c9a09df0bf69e3843dea1f5d0ee6a7aa4168e6faf0fad858edef51ae4d8b7682874cd1ec64d5d26b5937888a092f05ea90edc74e9c64d85cd8762c3cb63a82dd26eb6d47505da4d8fffa2934126e1d5f0aafa3133149b1fff7126872dc3fbea44d7a26789361712824d04e4ae4d3049ba44d4a26bd133789b1fff0b1b87a7c173e0b1f5226b87d3189ba44d790c7d1363ffee1557cfab3bd3289b153f6afa8557b489b1fff0bf887995109a0a970f4782a7c3fbe153f6426eb0342abd884d8fffaee342d7a1d970ecf82afc2a7a1f3d0b9f82d7d3f1a0b437dc667e36452a7e4d5b688566c1736168b0ec582a2c2f96fb8d24d385bb5731a1edefdc6c287598c9bb8d8fffb2e342e1e1d8f55c6ee4d4111dcb8d8fffad9e5f31a14bf04cb82fbc3d3e1d5f0fecb1634e8121c9b0ec5858ac6c62e1550a7685a154b1a0b650ab285abd5b8a1e6ed2c6fc835d619c58dc37a853b50fa9f98d8fecb6633731b17ed70aa76637131a0a170a8b8315d17921716c4c6c78f42a66fe8d04be871cc11beae7905f4b2835f7e1fe8d85f4aec350a6ab67940b2853b50deab10d04218310dd8ca089b0a4d8726c1536169b0b458262c3b16178b04258772c2cd6176b052d822ac2f56162b0f55829ac3f1636314e4685a155e1aac8cce46c5594143a0c6ed646ed9e5d61a0c6f0e57a1c35add2ef0d4f86820bd24821cd90eca82b6c2e720a670bbd888043eb61d3504038241c17ca15852b2799fc4a5861e930ed882f4c3c8a1d08cf86e1525a6f1ef0deb14820035e1b0b657586831bdae1abae9041775c3724821cd9695cb0f843b2aa134c386f95e5f61b09ed0f2f6ec3639de16ef050eb0f53d61b1fff5b3ca2435521a86f558868310c1136149b0e4d85a2c13161d8b0bb5822ac2f56162b0f558d8c4143a16af56e2879bd27920adb049d8e9d42c5e8549045c87e8c5afa09956db06a4363ffe7a090b4f62436170a9d6540866c436e81286f4e886c20043e6a14b50b8fb2f243f5d810d8fffb783545d2169eef06e1bd4108674090a4d8262c2f56860d050e87ffc3cdefc750b17b5e15cba1860dc9e482b6c1276a2e91d3a87ffd226a162ee506c7ffc143a14bef906c54cc3ffe15696106851cd726a14bee106c7ffd981a0a970b9b827bc293e1fdf5606c28750ac9cc0d8fffb855429da940d050e82fbb281b1fff620682fa4296dc40d8fffae034143a1deedc06c7ffc143a09970b4f82bdd9feaaff50f3785e95dfea16af4ffa872fd0deae8450e4aaffd7fd029fc50b1767fd615a6e174f7fae7595fd01aff5ce34a4f239feb0b0b70ba63fd62fe21fff43fa8245c106e1f6f0b4f8567df3e987f58a9987ffde7eab5f50539859cc3e7e1de90b8e976dbe7eb15330fff821cc18ae1db7050fbe7d4297d83f58a9987ffd6bea0a730b3987cfc2e3aa1a97ad4bd2c43975b5f5d2fab57d6152e173704f7a3bd34beb151d70aa717d62c76dbc533447e7d793ea171d70faac7d5c2aa149f40fa727d639ee17774ae8b855363eb0b890ee4b64d439cde1f5858b858dc18beeef4c0fac54fd1de9fef58a77a64d42a3ddef58606b44d33deb1f0f71427bbd7e8ca171d0bbb73bd62a3a0af6c77ac7ffc116ee9350fef75bd6126ad2a926b379bd629dae154d37ac2c7590a9c6f5848ebe1530deb1e654b3a7ebd63c7a0b1d757a825f5c2a9eaf5dcbaa64d355eb1fff7a7a8303599ea92f5249f872db25eb1fff617a924fc296dc2f58fffb8a14927e1f3f0a5f82fbc3d3e1fdf6c02733d63ffe493f04cb7d3d63ffed8f50b738545c152e099705cb85c5da26a1e56dc7ac317df2e9d8f58fffa43d42eae0c370b9b852dc2d6e1e37687af44d43f6d90f58f1e854cc3ffee285773ab3dd412fa08730a39852fda26a1dbee7bac30043ffeed7571daa1dd412821cb704dbb1dd7a26a0876c3bac7ffd36ea1e9f05cfbe5d336ebd37570ba7add727920adb049da89a42eb6240d32a774dd62a661fff0b3987cfc137e1c8b058e8239417d216857d427b5d63c7a15330fffad9e552ea167d0539826dc3e7e09bf058ea49a59269f9758b2fae5d6163af464ecbac7ffc3fbe9935059f6a5d618020b890fffb85d4128209c95c9a872dbc2eb1fff6f3a87a7c3fbe1cbf048eb8553bceb0a1d4f3afd1950ac9ee758fff8757c163e175f0aaf824dc11be85b4cb3ac2c2d74f2af11308fa29d5b4ea08df7ada769d63c7aaa7504beae4d354ebf935653ac287502c98a758fff852fc17de1e9f6c02855442d0a87d5763aaf1d3f8eb862957e26f1d76cf2e5d162d4be1d3d8eb1fff5b3c828d5fd0215bb4eb282b6c2d5e1e2720c8a3f852482162efc3ac20043ffeb6791d418296c2d160c2b05d5825ad900abfb50ab2879bc14e21f9342c89b634ed51bfb58fffa1ed415b608fb0f13a4f251fc21e6f0b9ca490414e21f930bccbeb442c5d87b58fff824ec2b763a750b17a89a42eb609db0fad8576c124e8fe1140664ed63f2ebb34f1dac7ffc116e0a9f0fef828fc2a7e0b3f7adaa97853269adb58fd18538c12465910fadad24fc2ebe16ef0aaf85c5c17d2b9b54268616d7736a8164fcdac7c7439edb9b58a76b26d415deba790b0e8247b936b98b50482854143a0a0b050b828735415aa09550faab3ad55d6aa5e10b7782d7d1d69aeb5d2f082c7b9d6ba5e10f1b63ad78d6a1c8b05f4a9784b51e082f348d8233b8d6b08015b3c82fa54bc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1c9b0b458262c3b1693790bb585eac2c561eab0b178d8c511d2f948df4ec7ffded3a15970e5f82c2d74f21e655dc67da77ad3a095765d675a7618020b0b5d3c879941686d98d0f8b85905c2a9da9d8569bca73353b1f8f71427aa763fde1d9f055fb53b42e7df29d8f1e854cc3ffeb679558e859f42b860a730b3987e5c136e1f3f0e85aaeb41086a49d1b18858ac3b161c9b1f46bbb33493bd3750baf8fa341136149b0e4d85a6c2d16098b0ec58212c3b96176b0bd582d6c2c561eab0fc589f4417d216853a11824cc3c661e937d8eb4be413be17530ab78524c135ec0510b2aa3515ac99fb1d84328524c135ddb1d8600878d5350af3c4d58ec54cc3ffee41d4e8e871cc2cae17b70a5f9e17c2b4e1f5b0f5d8da842d0a4c22ce8ec300417121fff4c8e8250410620c31051885b243d921cb70f5baaeb41086b91de40eb6477c2aa0936cc8ec7ffd6cf2b41d0b9f8565c17de1e9f55d68210de83a3e8d0ba18226c29361c9b0b4d85a2c13161d8b04258772c2ed617ab0b1587aac3f1636310e8589f443ffe168549bc858bdb83ad2f90b6f9917514520adb0ad385e9c14ce1f5b0f6daf724144e14fb7ca4770763ffe08650bd285abc3cdec2e948c87d0763ffeb81cda0ec2e25c7da15c9642a790763ffe1e97045b87f7c2a7ee3ecdc0ef85543abdd81da7ca8524c2c0e4a4f0499720776cf2ba791f46821dc11361c9b0b4d8722c11ca168b0ec58212c3b96162b0fc5acfb44fa236310b0e82fa42d0acbed043285e9413ae1dd774f69a77c15b60a870533af8151209cbede97c874dc974e9e94d9f6c755c3bd21f1d670278fb61712153370f6826742b3a0a970b9b87a3c293e0a9f6426ae9e4167e1c8b04728587533da0bc70fe387d6c15b60a27047da0de333db0be9041e7a7b63c7a0bc70fe387d6c15b60a2705d3b86a56e21e1ed8400bdbb43d020b570b878313dacf2088f6c9a851ddbdea8bad04a77dbb775da1ebd0b0f8217df5da1f5f5d3cbef642b7dfaed8606ae4d375db080141768220439020a170a8ba8bb42e2ec6f50f2b82c2d489abdccd176ee9e5090a1e56c176ee3b4157a0ab70ff78767da9da16f75a76ae9e51ada1ebeda76f64d416bdd4edc27682d7d89da0b1d5632713b7175a1ebec276ee9e5090a1ebedc76c2e242a66b67976b687b9413ca0bd70a77873bd575a084349b6aadb574f23e8d0a8f8226c3936169b04728722c2d161d8b04258772c2c561f8b1b1889f4417d2a3890b42853b43a6af1856b7485ebb56db16ef7f7ababd416160b430f32bfa3326db1d770ef4bf5b42dde171d61ea7f5b774f2151f0e4587c74b0bded6dc8b68303592dab56cc6b6c722c3e3a9284dab6f15b4166affad0ea1bef6414bdc56ddd3cae5b5090a165edcb6e1215d72a0be90a76b4e1352dbe46d0a99725b6186eb5790fdb8722c2c3ac604c8b6c20043b12aa6d0b408774417a20c370f0082c043c6eabad7b36b64d42aadf66deb3687995a1e9d66d8feca19b42d16089b3a04a66b30cdb164b0ee5b9bd4eb9a1d09047487d8354db926d059a82c7dd5ea165f0585af13324dbc06d0e8fa059429da95d10feca71b416168734ce36f81b50e69ec6d8a4382a1c2d0e1f5b056d87b6c144e08fb7674791b62f2a1e730b89878f585d20a33045282d4c164a14a50b9c85dec3eb60907051388cd4e1bde06d8569879951319c06de53aaa435c2a9ffad8e8fb121414be0b0b79d6b42b43f4a0c650ed282ddc3f5e08af0ef4b6eb4126a2201053382b6dd251dbaddb3c85a14125ac418d5d6f4eb56759cbad8a8fa4b13175b0b0b52267ceb61616aeccd9d6c55458759d3ad860082e2418821dc949da70eb63a16ddacc1d6c74dca9860adb4f4a776b610021fff58d682a042ba20bd7061b85cdc296e16b70edbba6b43c6ed93547e68555c3cca99add37a87edbd35bba7952f087edc29da1c8b63026c6b618020b890fffa42b4128208310618828c42c621ec904e487d9c3eae1cb704db85edc17d2c8ad0606ae9e4927e08770a768722dc95a1d57708285394117614bb0e5d85aec3eb614db056d8576c120e0a270b5382b1c3f8e1fa75a56858f4147a510f0a99b1644f151b4ad8f1e9903525120b7cf256c2bb43a6e1e3d4f4a82b6c2d8e15c70f1382e9c11ca9c28e456c24ddb26a1d5763bab42b63ccaaeccc856c78f42a661fff5996829f42cfa0a730b3985e3c3e7e0be97d9685d7d1f9a1da569ba8799418ca1ef704d785a1507e9fb2d8606ae9e4927e09bf0e45a2cb43b4a8fccc596f42242d0a9434d996c2e242a661fff5896826742b3a0a970f4782a7c3fbe153f05f4aa4b4181aba79249f82cfc29da1c8b041e82f1c3f8e1f5b056d8289c11f60ba70472a30a3525b155f4a26a64d5489ad974d896c7ffd1f9a1da547168543c2e1e1d8f0527b59e4111ed9350a3b87995345a094ec716f10b417d2ca2d050b8545c18aeaa2d0b8bb64d429ce1e650f2ba68b639160b1d58826a8b76cf2539ee516eb0b5dceaba79617a853b56a6a0b890a99b70b43dca09e50f0fb8493b85b92c50e45befc57409ac2d8606b90b571ead42d0f0fbfbd3a85bfaf50edfa8ba3c85b0ad35226be7d3885b1fff0a5f8265c17de1e9f6c0283035605a0ad34416e91356bea0af6d816c7ffc397ee155044e82bdc14ca08650bd285abc3cde16856b7abc8353acaeb74c7e6c7ffd579addcd05ab8543c2e1e1d8f0bc7b59e4111ed2cd6c9a82b4d489a1476d5e6c20043ffe0881050b8545c132e0b97696682b4d74f2a44d66bcaf737b26a14e6eee6e3734186e1cef05cfabb35a5998dcd8fffb173429daaaf57da6abb34143a14b6e2e6e67342d6e80cd5d3cb8555f69999cd8a9987ffd5d9acecd0b3987cfc137e0be90e45bbb342d0a08e54542824b544f265fd330bb04d3dd9bd3750baf6bb3615a6db4ce766e0335ad9a17e90b73a7bd3ad9b0b890a9987ffda59a1ee504f28543c29de1cef05f78787c2a3eaaf505f48722c29da585ee966c7ffd859a14bf04cbb5d33859b0be9766682cd42e1e0c5f47a68597bd99b) (ReplayFast.packedGroup 6 0x168577fe7080e3ffeb6790ed287d9411ca156505b282bdc397e1e6f0b5782c2d109a15050e6a82555cba21f930538bc00ce812149b29738262c1156156b65c27c00e1002b67930af88cfdff223a830e848296c3a62168b04c0825ad00a1effd8fff82474397e0b0b43fe854143a0afbfd0b1782b3d8bea3a74c3fec7ffd1059fbfd8fff854157fe9dbfd8fff83035e00a08e50b42a4de42c5e150555d68210c7d1a089b0e4d85a6c2d161d8b04258772c2c561f8b62fe857a5fd020af70addb961415b67a3f0f37717f62a661fff5b3c8747415ee363172c289f443cdebb393d1fb5ba42d5e0adb0a49b0ba414ce4d670519aa5b42aa63bfccf7ec200589fa14ef0fcf85404167ae3ed0482854143a0a0b05056a87d542f9e174f05f4aa434cf4e8afd2c8d8297b15fb0ad30ea1ab3f5a9a2c3e10457824b413da99290b8f82fac2f16095b0ac999e8359fbb6790b1a85594e9821719059585a2c123609ed6886713f7a1fa0a17062bb8fb4120a1505058282f9c86ba88fddb3c8303574f29878e87ec2e242a66a37d0f72827943fde1e1f71f6824142e0a1cd50faa82fa5e6fa1d7753be828742ddd977de2faaf5946f05a77ddb3c8303574f2493f44dc8547c10861f2f0e4582395d8da1d34f9bec7c742e3a151f0b778750deb69a37d8f0eaf5f4181a161d533e6f5f71afae3ed046f857dc163a8bad0edf635f6120a15050e8282c1439aa09550faa828743eee0b5f046f820bc119ef5b505f48210d62fa161d0a6f6c5f6e812089b0a4d8726c2d36168b04c58762c10961dcb0455855ac2c561f8b4386b65e42aca0c6f7d8687e4d9709a67ddd3c876fd7d0ae3ecfd3ec7ffc2b3e1f3f653eae9e42c3a09bee53ec28742ebd8a7d8f1e854cc3ffea33d543e859f43cfa0a730b3987e5c136e159f0b5f87cfd3d7a1ef70ef4a61f42ebe1f650b42a86a50fea15050e82824bc3d9e4f4b1bc1661f774f2fc1168446a1f63ffecfbd0f4b822dc2b1e149f054f87f7c127e153f720ea7af4120a1cf705f4b90943ecaef5ce7deedef43e1e164f4d4e6def618020b890fffb4ef4128216c90f64828dc396e0bb70bdba7af5b23aba79043bbf0443916b3ece9dec7ffddd7a08bf0a5f8565c17de169f0f4fa7af415ee15e943ea83035e00a14e50b42bf015d37a0bd5041ab4815f1d2158904c482b6cc66ad564f4dec3004171263f5340693bd415b6158904c4824ed77b2debd0fd4855c5e0724ac2ef5ef159417119ebd8bf8bc8f3dd7b0c0105c482fa5e57a16410f70827843a2e0a570b2ba2af42fe2cabd5d3c8255c2d0afc110e4592b0b957bd9350f8b62af7f27a1ce6f95ec30043c7a1fd90b42ab2f4166a1cb5055a873bc10be0c5f7c32ae9e570c9acbd8400a28f5e17a14ef0bcf87e7c2a020b3d0e8fb8fb43a0a0ad50faab22f5a9a285790569a4a13917b1f65731e82ddbe17b0b890a99afcf43dca09e50f0f85bbd4712ba7965d66fcf7767a1da50b1a827543eca08e5439eb8fb42a0a1d05639e87d7d74f215bee39efd0f58331873d84f1bd0f42bedbb3dd59e8278d3862f93d0afb6acf7c7da1505699eb9975a9a287f8e99eee9e57d0a1c8b43fc68cf610021fff0e40823843ece16e7050b8545c152e099705cb8315dc7da09050a8282f9d147a171766bcbb5e3f27b08010fffbc8f4166a1d17051b87c3c29de149f0b4f8567c3f3e1501059ea0bb4120a15050e8282c1415aa1f5505f4a28f43a3ee63d6a68a15e415a6b284f31eed9e411ca0a5f0ea187bb5655217190b958262c2bd6092d4c94628f6181ae154f91ec30041712a5dd0ed2830d4146a163504eaa6a75e87a094104e4826dc11ca08775d3cb6473e87b0c0105c487ffdd07a16410f70827842b921dc90acb87e5c2caefd34f41ec55443ffe08e50ab2bff74153e1fdf051f854fdc84a0b3f5d3c8557bffbb0c010f1e87ffdcfba1cb5055a873bc3d3e0b9f062fa65e4181af864f3eeef77597ba1fef040f8787c2a3eb8ed5d3c85415678a16eee5eee77742b8609bf0ab782c2d74f2fddd049785415d8ca8fccfeeec23e58889bdddc3ea83035e0099dddd6eeae9e5d729adddf0aa82d7c11beed6d0a8287414105e59cb04676977618021e3d0fffb4974120a15050e8282c142e0a1cd50faaa87743c320b8f04278793d9209a1dd8f1e854cc3ffe90dd0b3e8208c184616230539859cc3f2e09b70f9f824bc3d9e56c305f482b6c39b608fb7ea494c246f06163b0f1d87d6c29b61ebb05fd857edf9ba0bd5041a820142c721578fe6eeb3748e120a05058a8f5044221acdd85c487b543f2aae01746e87d6c2c7609fb51b2855e41792163904dd936a429b617faf46ec2e243d760bfb05e4936a42e2216396d3c643763ffeaf5d0f4b822dc153e1fdf0a9f82fa5c84aef5dc21a8557b5ebb1fff5b3ca197576ba14bf0acb872dc17de1e9f0b17a1f54181aa678ddaec30041712cd5d04a0820c414621ec90bdb8735c17d2d91d5d3c821dc391683ad5b3c82bb54bc289b90421b607413adcd5d860082e258aba16410f70827842b921657419a7157618021e3d68ae872d4156a1cef062fbe194181aba794cbc8722d2109d15d85c4854cd9cbaba7965d68722ddcba1ee504f28787d38c9ee5d85f49308d6509ce5df0aa8237c2ddee65d05f48722d25f1e65d846f82fa5a9a28578c32ec7ffd6cf217970f5b87fbc3b3e0abf0b9f878bd5792a67905af749763ffe9a9d4e2eaf1742b8617970f5bbaa7378bbabad0421bb17338bb0a3f720e7b17618020b890fffae174128208310618828c42d921ec90e5b826dc2f6eb91cdc2ec78f42a661fff79ce859f42ce61f970f9f8742d173a09bf5d3c87994e812175f7ce28526c2ade098b0bd5b5e75b63a168553ce8b1247181d79d85ea824d42a6aab9cd3cec3005540a093b056d823ec108e173946388c203573bc445709abc553173b1c8b6d4e7ce762a661fff5b3cafa75b53a150b049a8722c1116170b0a5f8565c17de1e9f0f398219c14ce16670fad82b6c3db6177b0e6d8789d0faa3e8d0ba18226c2936)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x8485048f7620e3ffe8a7d0a76a420c3e1e0b8f050e8523d74f248dec841c7ffd01061d17719a8565b01071fff4781828dc396e0a1d049bae9e42c3a0876c781c7ffdea060a970a4f82a7c3fbe0c3f051f824fc2a7ee41d0482854143a0a17050e6a87d54145e1ccf05f4b740c155e0b654bbe8557d74f2161d059f7740fda060a1d0aaf7b40f6cf2ba7944dcbe6d4167df5038fffba40c39de1e9f05cf8317dc7da090505f4a640c2c3a9978cc81c3034ede1e9038fffbe9f574061ebd04f18578c3bc60be30b0f874f4117a08bf71f6824142a0a1d05058282b5412aa0b550faa854bc139e88fd05f487d7dd1c20b1d05e9856fb74071fff4f7e85cfc297e099705f785a7c3ffe1fd96dfe8757d8406) (ReplayFast.packedGroup 2 0x8010fffa5a0c3d0217e90b8787a3c3b1e178f6b3caae332d0708010ec487ffd790616810ae88792411ce175705eb830dc2e6e14b70b5b876ddc7da09050a8282c1415ae88fd5c9a878db79071fff6c41873942c2e17d70e8787dbc11de09ef0ef785fbc183e0a1f7d7682bbd74f2))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 2 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩, ⟨(sz.holeEC 0 (by decide)), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 11 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 12 (by decide)), ⟨(sz.holeEC 18 (by decide)), (sz.holeEC 19 (by decide))⟩⟩, ⟨(sz.scInitC), ⟨(sz.scIncC 1 1 (by decide)), (sz.scPropC 2 1 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 3 1 (by decide)), ⟨(sz.scPropC 4 1 (by decide)), (sz.scPropC 5 1 (by decide))⟩⟩, ⟨(sz.scPropC 6 1 (by decide)), ⟨(sz.scPropC 7 1 (by decide)), (sz.scPropC 8 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 9 1 (by decide)), ⟨(sz.scPropC 10 1 (by decide)), (sz.scIncC 11 2 (by decide))⟩⟩, ⟨(sz.scIncC 12 3 (by decide)), ⟨(sz.scPropC 13 3 (by decide)), (sz.scPropC 14 3 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 15 3 (by decide)), ⟨(sz.scPropC 16 3 (by decide)), (sz.scPropC 17 3 (by decide))⟩⟩, ⟨(sz.scIncC 18 4 (by decide)), ⟨(sz.scCapC 19 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106)) (b32 : f 32 = true) (b38 : f 38 = true) (b42 : f 42 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b63 : f 63 = true) (b68 : f 68 = false) (b72 : f 72 = true) (b84 : f 84 = true) (b96 : f 96 = true) (b103 : f 103 = true) (b104 : f 104 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 77, 84, 99, 113, 123, 127, 136, 145, 169, 193, 207, 208, 213] := by
    by_contra hno
    have : (neg 32 ||| neg 38 ||| pos 42 ||| neg 49 ||| neg 56 ||| neg 61 ||| neg 63 ||| pos 68 ||| neg 72 ||| neg 84 ||| neg 96 ||| neg 103 ||| pos 104 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 77 ||| 2 ^ 84 ||| 2 ^ 99 ||| 2 ^ 113 ||| 2 ^ 123 ||| 2 ^ 127 ||| 2 ^ 136 ||| 2 ^ 145 ||| 2 ^ 169 ||| 2 ^ 193 ||| 2 ^ 207 ||| 2 ^ 208 ||| 2 ^ 213).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h84 : (2 ^ 84 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h99 : (2 ^ 99 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h123 : (2 ^ 123 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h127 : (2 ^ 127 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h208 : (2 ^ 208 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h77, h84, h99, h113, h123, h127, h136, h145, h169, h193, h207, h208, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 127/2=63 by decide, show 127%2=1 by decide] at ek; simp [b63] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b63 : CertH5.Sinz.extAssign p w 63 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (63 : Nat) = CertH5.slot 62 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (62, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 62 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b38 b42 b49 b56 b61 b63 b68 b72 b84 b96 b103 b104 b106
