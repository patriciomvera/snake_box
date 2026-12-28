import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 738238467))) (.fork (.fork (leaf 1275109379) (leaf 2348851203)) (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))))) (.fork (.fork (.fork (leaf 2348867587) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 13087334531) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467))))) (.fork (.fork (.fork (leaf 20342374440963) (leaf 37934560485379)) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (leaf 108311358775427)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 22541666164743))) (.fork (.fork (leaf 40133852209159) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 22541666230281) (leaf 40133852274697)) (.fork (leaf 40134926082057) (.fork (leaf 79791760605864921497911300) (leaf 92918464454791)))) (.fork (.fork (leaf 110510650499207) (leaf 110512261111943)) (.fork (leaf 92918464454789) (.fork (leaf 110510650499205) (leaf 110512261111941)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001391241) (leaf 110512261177481)) (.fork (leaf 118482109776551452418818180) (leaf 1138699))) (.fork (.fork (leaf 14844279480323) (leaf 14844413698051)) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 85221748859011) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 42334217805837) (.fork (leaf 80999653353768227677749252) (leaf 81000833945388945089052676)))))) (.fork (.fork (.fork (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)) (.fork (leaf 81000834017453136196747268) (leaf 86321394720901))) (.fork (.fork (leaf 95117487743109) (leaf 112709673787525)) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 112711552835717) (leaf 112711552966797)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25840603766799)))) (.fork (.fork (leaf 25840603750407) (leaf 81605370651179753903570950)) (.fork (leaf 81605370723237347941498886) (.fork (leaf 81605370723245044590043146) (leaf 81605370723245044522893318))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (leaf 96217938927759))) (.fork (.fork (leaf 113810124972175) (leaf 113811198713999)) (.fork (leaf 113810124955783) (.fork (leaf 1187857) (leaf 82209907429036952849072140))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 88520417976457) (leaf 120899075936032527735685256)))) (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)) (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528)))))) (.fork (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683)))) (.fork (.fork (leaf 85222151577731) (leaf 85222285795459)) (.fork (leaf 98416693764227) (.fork (leaf 1220629) (leaf 15944596496389))))) (.fork (.fork (.fork (leaf 29139004497941) (leaf 46731190542357)) (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093)))) (.fork (.fork (leaf 46731190509573) (leaf 46732801187861)) (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 1237015))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (leaf 30238247673863))) (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 100615985488007))))) (.fork (.fork (.fork (leaf 118209782210711) (leaf 122712686017380005652349062)) (.fork (leaf 122713866717087114120544390) (.fork (leaf 1253401) (leaf 13745439023113)))) (.fork (.fork (leaf 31337759301653) (leaf 31337759285257)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550660251) (leaf 14698143899)) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 51131384569883) (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287)))))) (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (leaf 52228882915343))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 88521357615247) (.fork (leaf 87421577519247) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661)))) (.fork (.fork (leaf 53330676293657) (leaf 53330676293649)) (.fork (leaf 106113677910161) (.fork (leaf 106113677893777) (leaf 106113677861009)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))) (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 99517413531813) (leaf 95119098552453)))))) (.fork (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 125905692565637) (.fork (leaf 126945623585573977877397636) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 88859811120682653817520134)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (.fork (leaf 127005338427527) (leaf 127548389367904913555996806)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))) (.fork (.fork (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826474012186542088) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (leaf 128104447402149)) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)))))) (.fork (.fork (.fork (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 59927477723173) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)) (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277)))) (.fork (.fork (leaf 103915460010125) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (leaf 61027123585067))) (.fork (.fork (leaf 61027123585063) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))))) (.fork (.fork (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))) (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 33538661834773)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 134702859460787) (leaf 134702322573461))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 105015642841255)) (.fork (leaf 135802505322675) (.fork (leaf 135801968418983) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453901671256282153110) (leaf 1515577))) (.fork (.fork (leaf 35737953558581) (leaf 35737953558553)) (.fork (leaf 35737953542169) (.fork (leaf 35737953443865) (leaf 66524816023577))))) (.fork (.fork (.fork (leaf 106115288719529) (leaf 136902151184567)) (.fork (leaf 106115288703145) (.fork (leaf 136902151184565) (leaf 136902151184553)))) (.fork (.fork (leaf 136902151184537) (leaf 1531963)) (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260044443))) (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))))) (.fork (.fork (.fork (leaf 68723839311917) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589)))) (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 1564735) (leaf 35738356211759)))))) (.fork (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 69823350956063) (leaf 96114251522628260181950494)) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (leaf 4362592305)) (.fork (leaf 4362592289) (.fork (leaf 4362575929) (leaf 4362575921))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (leaf 4362477601))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449)))) (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))) (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 46734412128261) (leaf 97926681079912863791333380)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125907571875973) (leaf 1630279)) (.fork (leaf 56630687899719) (leaf 47833655336967))) (.fork (.fork (leaf 56629748359175) (leaf 98531217785703672605851654)) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 137221566992414602499211398)) (.fork (leaf 1646665) (.fork (leaf 57729259987013) (leaf 40136939708425)))) (.fork (.fork (leaf 57729259970569) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 119310502125765) (leaf 119310502125705)) (.fork (leaf 119310502109321) (leaf 119311039013001))) (.fork (.fork (leaf 128107668906121) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625468997)))) (.fork (.fork (leaf 59928551661581) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100344827939109294114897932) (leaf 130305886871749)) (.fork (leaf 130306155323589) (leaf 139034586759936223286427788))) (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 131405666967751))))) (.fork (.fork (.fork (leaf 131406606508239) (leaf 139639713815582235803861190)) (.fork (leaf 139639123456720932223631502) (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (leaf 1712209)) (.fork (leaf 62128917192781) (.fork (leaf 62128917192777) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 140244250521373594172883144)))) (.fork (.fork (leaf 1744981) (leaf 51132995624981)) (.fork (leaf 64327135158341) (.fork (leaf 46734814781461) (leaf 51132995510293))))) (.fork (.fork (.fork (leaf 64327135043605) (leaf 102762974726248130400632900)) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726248130400518164) (leaf 134704738771093)) (.fork (leaf 1761367) (.fork (leaf 52232641470535) (leaf 52232641470487)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47834326425623) (leaf 65426781003799)) (.fork (leaf 65427317907527) (leaf 52232641372183))) (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 135804250415303)) (.fork (leaf 142057860602720521998090390) (.fork (leaf 136903762043081) (leaf 136903762026697)))) (.fork (.fork (leaf 136903761928345) (leaf 142661511833270045606740120)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 67626341195803)))))) (.fork (.fork (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003676356763) (leaf 138003407855771))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))))) (.fork (.fork (.fork (leaf 68725987057741) (leaf 53332555702301)) (.fork (leaf 68725987057693) (.fork (leaf 121510330736797) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 1826911)) (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701855))))))) (.fork (.fork (.fork (.fork (.fork (leaf 122609976598687) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (leaf 1843297))) (.fork (.fork (leaf 53332690051105) (leaf 106390194929471084095537232)) (.fork (leaf 106390194929471084095537184) (.fork (leaf 106390194929471084095471648) (leaf 106390194929471083827036192))))) (.fork (.fork (.fork (leaf 106390194929469984315408416) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851)))) (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))))) (.fork (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (leaf 15369789635)) (.fork (leaf 16309346531) (.fork (leaf 15504007363) (leaf 15772442819))))) (.fork (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (leaf 57731139264581)) (.fork (leaf 57731139264549) (.fork (leaf 64328745918563) (leaf 59930162520133))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930162520101) (leaf 64328209031205)) (.fork (leaf 55531981545509) (leaf 130307766132963))) (.fork (.fork (leaf 128108474425541) (leaf 134706081079523)) (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 125909316706469))))) (.fork (.fork (.fork (leaf 146289027247455171178430628) (leaf 1892455)) (.fork (leaf 61029942616163) (.fork (leaf 65427989127267) (leaf 57731273482311)))) (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))))) (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (leaf 128108608643239))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129453998121) (leaf 108807751456828358694338600)) (.fork (leaf 136904835915977) (leaf 136904835915945))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))) (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 62129722662957) (.fork (leaf 68727060930637) (leaf 68727060930605)))))) (.fork (.fork (.fork (.fork (leaf 62129722466349) (leaf 110016824868412175078228012)) (.fork (leaf 139104127590605) (leaf 130307497500845))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574767) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856913457)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62129722499121) (leaf 111225898279995991999184976)) (.fork (leaf 111225898279995991999184944) (leaf 111225898279995991998988336))) (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))))) (.fork (.fork (.fork (leaf 67627683438675) (leaf 138005152948451)) (.fork (leaf 138005287166179) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727329300565) (.fork (leaf 68727329169461) (leaf 112434676557187077582389300)))))) (.fork (.fork (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (.fork (leaf 139104664461493) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255))))) (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (leaf 140204444672231)) (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 136905775308983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140204310323383) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (leaf 113643749955258445950943320))) (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136904835801273))))) (.fork (.fork (.fork (leaf 152334099125940578825339064) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615707) (leaf 8389615675)))))) (.fork (.fork (.fork (.fork (leaf 8523833459) (leaf 8523833435)) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971))))) (.fork (.fork (.fork (leaf 17114816755) (leaf 17114816731)) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))) (.fork (.fork (leaf 16846250171) (leaf 16846119099)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732019293)) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067180253) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889919)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))) (.fork (.fork (.fork (.fork (leaf 141304358969537) (leaf 141304224751809)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4334095))))) (.fork (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337)))) (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292877) (leaf 4210959)) (.fork (leaf 4260111) (leaf 4292879))) (.fork (.fork (leaf 4227345) (leaf 4260113)) (.fork (leaf 4292881) (.fork (leaf 4309265) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4342045) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4292895) (leaf 4325663)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987)))) (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4309295) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4210999) (leaf 4260151))))) (.fork (.fork (.fork (leaf 4227389) (leaf 4243773)) (.fork (leaf 4292925) (.fork (leaf 4211007) (leaf 4260159)))) (.fork (.fork (leaf 4292927) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))))) (.fork (.fork (.fork (.fork (leaf 4358465) (leaf 4243781)) (.fork (leaf 4211015) (leaf 4260167))) (.fork (.fork (leaf 4227401) (leaf 4260169)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325729) (leaf 4342113)) (.fork (leaf 4211043) (leaf 4243811))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4211047) (.fork (leaf 4227433) (leaf 4276585))))) (.fork (.fork (.fork (leaf 4309353) (leaf 4227437)) (.fork (leaf 4243821) (.fork (leaf 4211055) (leaf 4260207)))) (.fork (.fork (leaf 4292975) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))) (.fork (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4276601) (leaf 4325753)) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4292989) (leaf 4358525)) (.fork (leaf 4211071) (.fork (leaf 4407683) (leaf 4432411)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (leaf 4497955))) (.fork (.fork (leaf 4530727) (leaf 4538755)) (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4424073)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617)))) (.fork (.fork (leaf 4506001) (leaf 4407703)) (.fork (leaf 4424089) (.fork (leaf 4473241) (leaf 4522393)))))) (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (leaf 4522395))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4407711) (leaf 4456863))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (leaf 4440493))) (.fork (.fork (leaf 4489645) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4424129)) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433)))))) (.fork (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (leaf 4456905))) (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))) (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4538829) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4424145) (leaf 4456913)) (.fork (leaf 4489681) (.fork (leaf 4407767) (leaf 4424153)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (leaf 4407775))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4407783)) (.fork (leaf 4456935) (.fork (leaf 4424173) (leaf 4440557)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4407799)))))) (.fork (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (leaf 4522489))) (.fork (.fork (leaf 4555257) (leaf 4407803)) (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))))) (.fork (.fork (.fork (leaf 4555259) (leaf 4440573)) (.fork (leaf 4407807) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 286731) (leaf 1335307)) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11275427880) (leaf 11677319179)) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (.fork (leaf 12214255627) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 13825064971) (leaf 13825564750)))))) (.fork (.fork (.fork (.fork (leaf 745483) (leaf 1794059)) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259)))) (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11274616851) (leaf 11275493416)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (leaf 1204283))) (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))) (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13690830867) (.fork (leaf 13691412556) (leaf 13825064979)))) (.fork (.fork (leaf 13825630286) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 11274616867)) (.fork (leaf 11275624488) (.fork (leaf 11677319203) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363)))) (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13690830883) (leaf 13691543628))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))) (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691)))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 100066832859176)))))) (.fork (.fork (.fork (.fork (leaf 11274772520) (leaf 12550733864)) (.fork (leaf 11274838056) (.fork (leaf 13087604776) (leaf 109962437656616)))) (.fork (.fork (leaf 112161460944936) (leaf 113260972589096)) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 15771959336))))) (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 112161863598126) (.fork (leaf 113261375242286) (leaf 11677687854)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (leaf 16308879406))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996))))) (.fork (.fork (.fork (leaf 112162266251316) (leaf 113261777895476)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 12214296630)))) (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 113261912113206)))))) (.fork (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13690830907))))) (.fork (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (.fork (leaf 1794107) (leaf 1531995)))) (.fork (.fork (leaf 1925179) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13690830915) (leaf 13691805772))) (.fork (.fork (leaf 13825065027) (leaf 13826023502)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 942147) (.fork (leaf 1990723) (leaf 1597555)))) (.fork (.fork (leaf 1990851) (leaf 112163608428616)) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 113263388508236) (leaf 13690953804)))) (.fork (.fork (leaf 14698512460) (leaf 15772254284)) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 13825171534))))) (.fork (.fork (.fork (leaf 14698528846) (leaf 15772270670)) (.fork (leaf 13825368142) (.fork (leaf 16309141582) (leaf 1925211)))) (.fork (.fork (leaf 942171) (leaf 1990747)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 1925235))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd57071387a1c2f4e39691cf48f06264330c410728824a2783309e906bc8e624197a0d9b05cd87e6c10b60e4b06a587d2c19960a3b055d87eec1876167d045e82a0c73c20e129cf4c32f43dfa09fd05fe8ca2413d23ce906b282d943d3e0d1f05aa89a2279d30c01049a82e6c3f360d4b0fa582c6c3f761fc507098347c16c617990b4a88f843f6a0c310f428310412a20df89cb4c32f4157a0aef04bc8baa42dfa1efd04fe82ff41bfa0afd04f488ea41a960b1b046d82b6c62921fc5068f85e642d2a0df9054887d443ebe08cd0be648ea617360bbb049a8384c1aca0b630f4f8337c2fa6170d04614baa669520e4b06cd8aaa27553095106204aaa613d23149049a48aa619063f29052c82bf269530cbd0ff5828ec2cfa0a8304c185c127e530cbd055e85cec1b760c23064182a0c15fa0e13052987a8c10c608830bfa87d7a62530cbd05af85eb413d2290911c482bbc67920cc30b618370c2cfa0a3b071d8392c1a960d9b04ad828ac10361f1b049a8c5243eb2345099e4c3004157a34c9049a8359416ca1e9f068f8c5242f321f59061c828e479023191062085bf412a20afd1bf08e24269930801065e8366c2f361f9b072585d2c3e960a4b051d82d6c3f760913068987d8c2cfa1ffd0fc68e52612c21f6105c04c5261a920d6505b287a7c1a3e17990b4a82ee43d8e09c706e387fec180e0e07042387f1c1aae0e270bd3825e465120df90fda82d442eaa092891c4cf22446e13d898fa082e325b131fbb049a87d2c3f353989849a8359416ca1e9f068f82d54651226898b4a87ed27513092907188b582651309b306258b4c2791308010fac85f643d3e0d65049a8366c2f360e4b0ba58292c2e360cab05ad82a941c120b810fb083124198224310fc64a426157a0845057788dc43fb208391a088cdc412a226111104c3524157a0be3071e87ac43f620d31071885a1469e21ffb042385d9c122e0929056682bf41b2a0df907138249c1a4e0c07070382c1c138e0de70f8382b9c14f21e6d07018240c104209a905964d3c61a920abd0f638289c14f217f906fc8380c1b2a0afd04948adc652020b1699b8cea04180123719ad88a5c417720c79042c8388c6a61297186008352413660be3071e87b1c1b8e1ffb070385fec108e0b2706ab87a1c2f4e0be70620830c43d6217b111f087d4416a21e6d04948b5843dc608d50f7c8fa426b630d4904d982f8c1c7a1f9904a882ee43d8e09c706e387fec180e0e0704238355c1c4e1e870bd382f9c3d621fb10698838c43cda092906ca837e4180a1e8504b187ed45a63084b05f94d4c6157a0afd1bf083524157a0afd1a088345c162e0c3106038381c3d621727052382d4415f239609218c200418020cbd05f1838f4198616c306e1859f414760e3b069d8392c1a960ccb0f9582f6c3e3608cb045e8357444a20c790f638271c1b8e1ffb06038381c2ff60887042382c9c168e1e8705f38e54418820c21061882e043d6217b111f087d843ea208490f3687fc477c139518400835241482095105c087ac412c20e310624824a42ee22be09128ccf042fb20d090f4f4d14610020b050568837443e420a21066f82e343eea1f5f063685ec4150e1e870ffd8381c122e0dc718f0829e253230d4b0bf54c646197a3e6113484fa4617e60c4b0fda4da4671c20c409348c59f410020a3b071d8392c1a96095b05158206c69c138918f5887ec415a20b050ff58206c1c960d4b06dd838ec12260d131c508337a5a230e07058b4d4461a920a870b4387fec180e084707138b84612520d9506fc49846150e1e870ffd8381c122e0dc710404b04616ba08bc9a08c3004157a1f99042c8c04618822011857e8ff861a0e0b070b8b4df86150e1ffb048b4ef863e5a1fa095f0c3654175133e186ca8301247c30d490f5885e1416a208d504944e78616ba0c6294f0c392c147531e1840082af4108a0b0506e882c8410b21799057e8347c147224e10f4f4d3866ec20b049270c2594154938e18bfd8a3863ff61ec69870c352c177520e186898fd862ffa0b3297b0cba041579376186e887c841442178c95b0c24a466c3097907238241c184d2d6186a48211c164e39618494823541b093161872585c6a42c3167d1f30c7d8c1226170506dd8392c3fd52a618ffd8211a64c33061065e4898618c60c129e30c7fec122e24609a30c38e415f92461855e85c8c12460afc9830c7e342f1a1ef517d0c28342cf937a18400828ec1a760e4b066582fac12b60cbb06dd8232c3f1a0d1305c082b0419ea1ef50fa085de418c53aa18400832f43f1a178d1d9082e0c17021ef50b3e4e286197a0c6d069887d7c15de0da30fb1859f24e430c6d1b804ec86197a0a4b04658392c1996095b06dd834ec2f1a0913068982e0c3ffa167c9710c98841225362186dd8244a4c430cbd0fc685e3415ea0b830b3e4f086484217b09610c28c419bd34218fec831e248430a6d066f4e08618020d310fec87ac418822fc1854387fec2ff527c1865e82b0c1386167c99e0c7d642fb20aa50f4f4b70612921eb30bce87e742e7929c185c185e32638309490f59829cc2ce617c89b60c25242f7e0b5f0be44ab0618023f41072485e1c3f0e0e07048387a1c1ace1fb106e087d327e830c0104e085f043f6234410fa64ad061a921fb10bd885d44106209289aa0c300454820a490bc387e1c1c0e09070f438359c2f620da10ba64a90618021ea105d08f1062f62174d1a20c7a1c1c0e09669c20c2af41a460a23057e481062ff60a070ffd8381c150e0b870523829241c920d490fd885ec43d52176904944a606175a08630689486062cda17f50fa64ba0614f2368185918388c15f93a819e4083102550309490b9b829dc2f913c81855e85fec1a0e1ffb058387b1c2e2e2081853c82c8c15f92f01850685e326e030c0106a485ec43f620a3104988f4061aa217511a80c310412520a071480c381c148d3101855e82a1c3d0e1ffb07038245c1b8e0a7905dc8390c2e460afc9600c5d2c1b55340184008252414961eab05c082cfc2f91) (ReplayFast.packedGroup 6 0x90a935ac27a47e6a08dd1e5a88ad61c9620b49e5ac7acc3dd61feb0bbd859e412e630b5847185c12416b0bdb0f9e4fcd62e7a2b3505ed823341c961f5a959ac32f417b617db07258352c14760adb0b3e8368c3f99313586a4826cc12a21f99053c8271c706a0c07060a838541c4e0df8961ac29e418f208391a084e0d618021ec706e387fec1c0e17fb042387a1c6ba93bd58fe68af564ff217da99eac3044187d23d593e08f75614762dd59e1c822f26bab0c411f22825443d6129d59c428310263ab1ffb070387b1c140e0b17053c8eb5618820e59057e4cb56180a0ab50f584f35618220c8e966ac7fec10ad34d59f2287ac249ab1eb305ed820ec1c961f4b0bbd87eec60a9375584a487acc11ba0cdd168a4cd56199617aa91aac5d7412e53d558605825ca5aab087f0b368a6524aab168304c54e5563daa16a894aac2554110931558400832f42d860dc30b3e828ec1a760e4b0665824ac11961f3104588390470ab0a6105c04a15611ba0dcc982ac384c2f4609729fcac7de414a12f95844a87de26f2b0ca9045e49e563eba17c89dcac2524117a33958f9483122472b0b85060f4f65612921eb30f5585dec732b29450be44a656644a1f51188a4865612921eb3045e87cf43eba175d154ac5f7417ba2d14914ac392c3e96083b1a4acc494512a08bc9c4ace5942f9128958bae8f0543e79209585ed820ec1c961f4b051d85dec3f7620e4998ac7d743e2a3d15867885aa25a2b17c904b985eac722b0ccb057d4a45651720800988aceb943e8a28149f0acb00412752e15872082e026c2b22150be4498563ec608e3150ac59f413460972910ac5f743e793c1584a487acc3d56177b151285f22502b3b6510328f9141a5a08470ffd8239a4fcb2a611f224ef9610020d61063082e0247cb09490f598292c16960e4b0ba582f6c1b5608fb1892822f43e7a3a250be44eb9617ea092d067382b9c180e0b070b438349c7d4a0ab505da87fe241cb27c11a824fd962e9608fb04b94dd962eba27658545825ca76cb1fb10b438301c1c4e0ce7050b884926acb17c912b2c33c418913965840083124109216f1040482e025ccb0e2706038271a4ccb0cbd04f6827f42cfa22658f4185a0c11392c6585ed8392c14762ff910524a196109230658ba5832aa40cb0e3d0bf48f91413ba08470ffd8305a574b0dc7063c4ce96133a1fe91aa08b2125b4b0bdb041d8392c3e960a3b0bbd87eec6a093ea58fa287ec25d4b0dab189285f224d4b0949049585cac1c961f4b0f558e492594b0c01053c831e418b20c3906204c2963eba16a89052c32f43fb6083b0ba587d2c15d61fbb0f5c826e41a2609130bc18200c2cf939258be4820ec624b1f5d045e484961c7a092d06968f3e417ea09dc9d12c5d74544b1fdd04b94c89618020c1104f085f84188217fb0ffd8231c144e3fc49012cbfe46a093fc58fa887d142ff21ff90b4a85d62578b0c0106a4836b4175a17ad067f835fc10fe20c51f2287d443e8a2e4504f085f84430a0c4105d885fec12621ffb04948289c79f138c58b7883122518b17c90fb883122418b0c0104238311c148e1ffb06038381c11ce1ee7050388a1418820a310f8685ab2528b0add04b94c516170221458484821227c8b284506a44b9161a922045051887c342d5a16e70f7387fec180e0a8706238dc04508b0be90bf4824a2408b0c0106a4886146e020be90bf4883e412520847052387fec1c0e08e70503824b43fea0c4090c2c3004150e16870ffd8301c2ff60ce7062088a163fea0d5104964b21618022041156083102710b1f99053c4a2161c1a178c9842c24342f192085865e87acc3ec608e31382c59f412e6093b0ba5823ea460b09490b7487ba42f913505865e87acc1a26091305d187e8c7c0b167d0bb1825ca6c0b0d15064c8c81412692a05940285fe2640b0d9b0bcd8392c2e960a3b05758bfe419712805865a82012600b0b331002cfbe42f753ff994f08366a5ff30cbd0f618dee24ff30d4b056d4efe617b617db07258352c3eb60adb046687f324bf31f31065882884170131f99e1c828ea43f31e9505d44fbe62e96097a977cc24a42eaa2688937cc7eec3e96083a957cc5d2c3fb532f98bee85f2245f30d950fda4f3e61b2a1ff8967cc231414f134f98fa687fec14cd38f995b88e10251f30b070b8b8e10241f30c011e80835225ef30a4b05c04dde6136632890b5982acc10a6237985e982fca7af30801065e87b642db2167d05c08c5e61a76217986658232a7cf30e070bab8ca226cf30abd0683889e4160e1717057e489e6136617fb05038f2643ff60e0705e98215c2eae0bf3042985aca6f730bc30b3e49ee653220cea9ddcc28ec2cf92bb98725836ea6773091306898c6e42cfa0da30faf8e6e62cda29b98fa887ec263731f63066f82bbc5d730a6d069885ec24d73080104f4824d41b36179b072585d2c14960aeb0f5c8a2e61cc2176105c0482e616a209289f9cc9e6456720b65068f85e6446b12b39860082af4707232d91a1c8b0e4150e1e870ffd8381c2ff6091704b382bf41cb21f03062085e8448420b4c9e1cc392c17b52c39956c8d042687331011e408e562707316fd11ac83004157a3dd9054387fec2ff6091715ecc2bf41c721f9906204f7667db20a390f4f827a41a12093505528c5841b353ed9855e82bf42e2e0b0706838e56255b32c211e104cb6610020cbd0641820e41472167d057787a7c1c760d4b05158206c3e36209893acc296418b22b59857e838e4188123599880829e43d8e1ffb0bfd8e56648423e5894acc7e6c1a261f4b0fdd4f966180217b10fd88268475513a59865e827a4126a0d9b0bcd87e6c1c96174b0fa5828ec12f61fbb0b3e834cc1b06091293ccc30041a920845057787f64107234111880829e43d8e09c70ffd8301c2ff6084707138310412a21eb1071885a145c213c998bfd8281c3ff60e07042b85d5c61333289055948266160a0aa50590837426e3332890b5949c6618f21ec704e38371c3ff60c07070385fec108e1fc705938245c192e)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x177b0f7d87cec3f76167914718938c12e62ae30fb1859f45f461ed5064a85f242fba3ae38504835a255c70cbd0f828384c1226098304d18308a49c708e3072a8221251c709490f5985d743eba09730be48238c52a93b639fd187cf4624a175d13314f58e1a921f5105a8825fc11be092894b1c23fc15be167f05df8b98e7c8a39b89b31c59b43f61266384a48aa543d652a6386df87efc2ebe3c639f2289c8258c70c0104238291c3ff60e070f638281c53a93fa384f4822f25f470cbd04d18dad41a253ba384af85cfc127e2721051f4f68e117a1f3d05ee8dd542dd2221494d1c7acc1b7626231f51c392c5d4708dd0bbd825ca4d4723050f9e4ea8e1b462ec29551c7acc108a0e350f9e82a2c19c609730f5d8352c3ef530a38400832f417b617db0fed8392c1a96174b0fad828ec3f960adb05ad823342cfa0da306e1823d42f9a1f8d072085e424c470dbb0fdd8392c3e961eab041d88c141179342386e18368c18253823866e8f05250470b5b1811c7dd41b192023846e85e8c117a26f9060949f0e1a9209b30698829b43f620ab506fc8385412f125c385df834c41bdd29c38bda8f91411662cd504234bb0e1b860d129b61c30041a920abd04d98bff416260c93054985a4c15e616f306bb8293c3d5e0bdf0b5f837fc16fa08f3189a8e0d418820a79063c85fec100e0a070bcc87d643ff60c07070385a7c10ae1f470b6385c9c2d4e0c670f738365c148e1f6704598cdf47c8a1f350f5885ec415221f5105a882be4199a177f049485ea43d6616ff0536829fc58060b850bec82d8c115a0c5f0674825943fe239030b618b40c7c060bdb041d8392c3e96171b0bbd87eec12260c1306ea85e8c134a0ad304b94b40e1c6a230515ee8244a720727dd13018392c17b63e038f9e822f417ba37549301c25243d561f5b0be48233419ba343c9601c352417c60de30b9c8319411121f690646826b25ffb0c01055e8a0b4626a0c410bfd8201c140e0d070ffd8301c1c0e0b070f638289c1b4e09e70b4b8269c3dce0a470fb385d5c2e2e0a79063c8b0d468221799042c87d6416860a39064187d0c60fa397d19bec36b4175a0db10bd887d4411be3e449cbec35245cfa25bd04af8e9f4127d2e7d86a485f7c15fe3a7d99448f9143d621f5105a8827e4199a09290fda823a41359307d86a48273c65123e450f5887d4416a209f90666824a43f6a08e904d6824ba4b7b2ebd0fa8836c43d620c6d056f8f9125d7b0d4904d982f8c1c7a0ccd198e8cf741ae61f730bf982e5418963e450f5885ec43f6a0a910bca85b542f5208e904d6879b4747a303d0bf78327c3f3e084504b28342413d21ef11c1e8f2d24c7b0e4b0f954e8f6100209490b88836dc16ba09e91a1ecacd41179243d86848e0f61c96283d8f9587e22607b09490f5982f943fca08151f9c49f76460a3f9d15eecaee43d5533dd85f18358c1a9209b312ce8c774166e219d0bdb4c7761a9209b315d68b6747eba1f0b05f9830541c2a16ef056f8237c3ff20845072a8b3d415220ddd135a4fd76197a1eb31c4e8fe7458ba167d152e8b3d42d5a0a6d06ee87cf417b60e4b0bbd825cc13460e130609821141b860dee952ec5fbc2cfe084506d18384a58bb1eb3051d824ec1c96174b05ed823ec56393f9d865e838d4460a0e130489836ac3dfa174b049d859f25b3b296d1d4e8dab24b3b0d4904d98283c3d1e219d85f98f91459ea1eb1061e882e2753b1eb31c4e8b87413460973107682bec66aa23049c4ec7acc1b761fbb072587d2c3d56177b041d88c14563b3a2d04b94cc7612921eb30bce87e7418ba1edf0f3f834f47c8a2b35054887ac25c3b36ad15d68907413ee1e8f042285ab414da0d1306e18223a483b0cbd12f682ba42dd20e35118287ac41a261eab05488370c1bfa0e4b1c768336c6eaa082c92f6c32f441da3a2d05ed85f6c1c960d4b0fad85aec15b608cd1616821141a260dc306fe8a15471db167f06df829b42d5920ed8f59825cc2ef61f7b07258352c17b61ebb0f9e8b0b41bba084510ba8b9b42cfd296d84d987c2c11c616ef05f94b9b612921eb304b985dec3ef60cfb07258352c3e960bdb040d87aec1bd61f3d045e8b0b42cf2375504b4839a416092bad84a487acc1bca0be50bf287f94102a0c0f06648337c7c8a16ad05368c4a26d5b0949065e87acc2cfa0a3b071d824ec1c960d4b0ba582f6c1456081b0f8d87aec1b5609eb169685f943fca081506648c78415dd2d2d8b3c82004585a084510428e8b42dd20bd5118282c143e020dd09d16c7cf4117a0ddd046e885d42cfd2c2d84d985bbc19c6382d8f8582fca505b0c0106a482af413660a5d072e825741be60c7705c785cbc2e7e0bff061485dcc19e62bf50f638271c1b8e0bc715da87fec180e0e07048387a8c2ff60d870fe382c9c154e08670b7385f9c132e1f970b838389c2f2e0be7040b8395c18820a4104a887e641b621eb106d682ba42f6a1735055a87fa41bf209791586891d4781a1e7d0b7e8a3d41a060b030536822cc10421fbf0bb88f2347b1a0b6304d68327419193d8d8400832f41c260c13061a85b0c2cfa0a3b069d8392c19961f2b046587e2418920e2105c04f23610020cbd06dd85eec1c96174b0525828ec16b60b810b3e825842d8630849586c2af41c7a0e630516859b47f6a0821041c85e1412860d430559822cc1bda0d5306ce83894153a086506444f036157a0be3071e891d43cda1e7d147a8340c13c6169d045985e142fb20c3295fac3004157a0a79063c8d0443f320b430fa183104100e0c070f73826b411fd36f5860082a1c3d0e1ffb070385fec1b8e29d4967ac2af448ea217505a1831e251eb0c01055e879f410b23c81053c831041b8e0bc715da825441c0e0907068187a1c1cae1eb10bda85aca42eb0c01055e8fed448ea0a79063c87e643e860c4104d68201c180e1ee6923ac2f8c138e2bb5060387a5c1ac53fb5855e8d04415fa0a7914708245a576b0c010f638271c1b8e1ffb06038381c2ff60e270f438310412a21f99196a4dad613fa) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdb3190d4d76e16820b8092edc252472ca356494edc33c42f9131db85ed87f6c10760e4b0ba587d2c14760b5b0fdd8b88245b71eb3045e8dd943e7934db852c828e415f938db865e87acc1a2609130bb182e0c12e6178d06058e22c16b5335b85b08e15246b70cbd0f598344c12263aa30bd18d96c2ec60b8304b98b12c5c15365b865e87acc2cfa26cb051d82a2c45693c5b84bc837e258b71f0d05188f10248b70da30bd18f81250b70cdd13314c16e7f660d12902dc24c42f613f9b851d8392c1255379b8be48382c12d2093495cdc32f4107e36c11f0a859f25b3709b30bfd8281c3ff60e0705138209c2eae097905f98258c3ff13a9b856a82fca55371eb304b98318c2ef60e4b065d4d26e1cc60afc924dc26cc1aae0ad71c994c26e55662d0a904dc21b41a993f1b855e826cc11460aa30b51825f416e62d54918dc5e0c2cf93d1b865e823ac1b761eb90bc18244a52372c4b04b94c46e1b2a0928908dc35241c620cd5117c824a24c372f6b0f9e4e86e2fb6390b041d4c86e12921eb306058382c1a261fbb134987d2c3f36083b1825824d25fd7172d1e6985a1a4fd709490f59825cc782a0a8b0f4582aa45b12091292f5c5dec12921eb3045e87cf471d609731e758f6524dd70cbd065d836ec3cf6369306894f3ae12d2080b16a58fbe4166538eb8f5982a2c191609131002834ca5ed71eb305ee85f747b2a269307258344c19762cd296b5c3004157a0a870b4387fec180e17fb0fe38245c1c4e0c4104bc82bf411a20b5907318a81258d738410ba64d1ae18da1f5105d84e1ae12b60b5b1835c392c2e963d9514454beae158e0b27059c85e1277570cbd04018268c1372314b0725823aa6b570801065e87acc18163aab060c85abc137209731625823aa75570cbd0f598dcac3d7208eb072587aac2d76177b04b982ef412922795052a8338a6e570cbd0bc1824147a5609b91015823aa7a570949065e8200c48563e2b13ca826ac1a96344a9f15c200410aa0bd90bb587dac1c960d4b065d8252c17020a991cf0490ae12922fcb04b48c0ae416a202b872585aec19c52fcb84a48c1cc3d360d4b04d589e52679708010f55826ac1b560e4b06a585d2c3e561e9b05a58c1cc170208c1062449b2e197a27050f594ab2e10923ff30f9e48b2e11820b809e65c5ec42e9a38f91f224932e100209490638829c4171120cb8400832f41b7617bb072585d2c14760aeb0b3e8306413712d4b8f5985e6c2f76093505058344a62970cbd0f59828ec2ef6097318d988bcc2f3608030ba582bac13712c4b872585dea68971ebb067582eec7d15284b84bc87fe2609709690f9e4812e11d60d9b065d836ec13720935068982de418c5238b91b987cf27b170e0d05c04b62e13e20b809ac5c7ed4172a0bf29cc5c2e543f69298b973982bf263170cd905c04862e2e420b809f45c7ae412260905067149a2e5baa1eaa9d45c392c14952a8b8faa8319265170c7f05ae87dd459e608bc9a45c344c74161f8c9c45c5d2c51171fdb045e4c22e48e620d29045c200417b6083b072587d2c2cd6172b06b487cc47a170e21170a4b42e10021eb904a0832e272170d4b0fa582aec3f760c6306894b82e12b60bdb06c68e82e3d9a08bc9505c2f141529320b845082e0244170d4b04554f02e13220cb09605c392c3d55340b867a82e0248170d9304854e02e65a60cbc9405c7dd415d9300b8fc48802e117a3ff3957c832aa5fe716e106244dfce17c21ee106204efce1a121f8895f9c23c42f8933f384948d8cc17e53df3860085f8413c20c4092f9c359453e539f38bc8820b253e7080104a4832f4143209190f6782cbc2f920855060482a9245e731b317fc8a56259e717db19b9833b249e70c01055e8351414f20c79041c87f6475a9377386788c4942dda17db19b9c352c3db5237385ed8a9cc2e392d73850485c726ae708470494495ce3e4e0aa70b628219262e70c010ff08378418812e7384d98255c11ae26d29d39c2f6c54e70e4b04ed4c9ce15321e99054a4f1ce12ca0d15049a4d1ce152a09349239cda041579387393118344a50e717fb06204c1ce2db20cd906aa4fece4f661fcc97d9cd084586937b385b6834724f6727f905dd4eece3d660dbb05dd8392c1a96177b0f7d8242c12e539b394f089f0253670b930b3e4c6ce12921eb305f285f94126936b3844a824d24d6717930b8a8209255671ed9056c83552456717d31b3c4f2ce716609c69659c3514566534b38bec85e642f7138b386038329a5167080104dc87ae413b21ed905c087a64123d3b33948a826e2566717d9063c4ccce2e860afc9199c32f42cfa0c23051d8392c2e7539338fc582fca52670c1106174c4ce14f22e6506fc4f8ce17ce0e0706e34d8ce11ae0b0704a34e8ce3d8e205305e34c8ce3d0e29530703820e4574934339f2282d443d6138338b368ce92506734d31cdc4c0ce17b629d3045e4ff4e18020abd10c087d342e9a0afd0ffa8223418813dd38bcc830125ba70e63042c829e45cca0bf894e9c32f43d660cbb06dd8384c3dfa2cd29369c2fcc65120dd305594cb4e1b8616c30b3e4f34e180e0ce69669c302c18c534d38f438a54c6dea0e07071c8ae9241a70abd04238291c58c61ffb070387b1c162e0a79063c8216468c135538fa88d3524aa70abd1b408a14a52a70abd054387a1c3ff60e07048b8371c43260afc9529c26cc18f21ec70ffd82c9c1aae17851c29c335417e528539ac987f644f2520538ffd8241c1aae0e57184c49e4e18f21ec706e387fec1c0e08470f438a64a6b272c631b7a8a64a732709990b3e4a64e54c6296298c9c2e4c12152193842c829e27d270c070713830126d273f61063149a4e1b7626231549c392c7b2932938ffd82a9a452729630498834c454c60a6d1eb187ec415d217e91d898cc4c2fbe0bff1f224ec4e141e0b8f1f224cc4e12920d49065e87acc4226092904e78257c542616ee9089c2524197a1eb30b9785cfc103e2a1384228ed8c17b617db0fed820ec1c960d4b0ba587d2c3d56166b0f7587fac1476) (ReplayFast.packedGroup 6 0x8cf0b4a85e64419e168d196787fb43fa216ed050287a4c7d9e0cb30b5982f4c3e6a17b519448ff1c1aae17b90ffd85e94114e30969f67c215c18ae1ffb060387f1c1c4e3c5a9967cc33c2fc634cf1667c238c3fa134cf8f59825cc13a637b304854c33e2e0a1fd09067c2e34103a0aec97a7c25243e7a08bd05ee832a419622a9304954f53e10020949065e831d414ea0a7d052f82c0419020b8d04ad82d6c1c96174b059587f6c11620cb10f9e822f41cd20ca91a004c13e165e28569027c32f43d66087d063e85c4c3e2608930539859cc189e398e96c7c7d746ee5358f857e828e42f71398f90478a63e12920bdb0fed820ec1c96174b0fa58292c3d5609db065585cac11620cb11f038c70414120e690b8e4823e10021f3d045e8c4942fba31c1135287aac1b560cb1072585d2c3e56095b0b6d82d2c741e1eed0bc487d044c1f090905c04e83e10021f6d0b788f62c17193c0f865e87acc69ee17130f898224c135e17df0fff823bc18fe3497050387b9479323917070382a7c2eae0b650f788ca24189222b30f95822ac10be0e4b06a58342413b61edb0f8e85a343dd934f784008252476ee0a810b40827241b921eb71c0585eb44f4d3b77963b820643eee1ecf04e782cbc195e0d4f041785eb4692e0a070f728f264722e0e07046785d5c16ca32891d8b8e15a58ef2bd705af820fc10fe0c2f0bdf85d7c111e1e6f1a4b85fec140e1ffb07038215c2eae2c3705d68dada4b6f0c4904248a6de10022145050482e043ee236c09b5bc32f43dca3c991c8b8ca2416a61f1f0b5988acc16ca1e9305cf87bc41a120c490f95822ac1c960d4b0f55859ac14b609db043582c6c18b61edb1d1b8db043eba0b1504f683094140631469d1bc5f7410aa2087044e8829c1a192c3791f28865417b61fdb072585d2c3d560cab12ed8399416ca39170f8f4af5e2f5a0dc30b618a15c4dae08f7050787e3c2dee2ee7073282d94692e391705fb49b5e52ae375706f28373c14be09df1c058d25c3dca0a3b1c8b8392c1a3e0d9b05b28c6ca6eaf0801065e8d55c18ea0a7505c68256c7a760b5a9aabc25243d662e571c054a55e12921eb304378ba5c5caf0a3b049d8f05c1c96174b05ed836ac11f62c57845e85f7417ba39949c2bc8acc159d2857859f85efc5b8231f91c054be5e19ba08bc9bcbc252462aa380b051d824ec1c96174b049582f6c1b560cb110cb839a43e79219784a48de542f912e978f37829bc7015269785e187b0c10460c7f0f5b820bc111e2b9a9a4bcdfcc18012497855587d2c2dd5289786988d1aa612f16950bcc82c927e2f08491dca831a42f9127178fa883012762f0d091bed4ac5e14a60d5907318220a7a2f0b0d0ba64b45e1a620db09a8bc25cc18a6382c9c8bc281c7cf22116988bc341c18812117855e85fec1a0e1ffb05838215c2e2e31bb0b594885e3e960a1a9e0bc28ec12760e4b0ba582f6c1b5626a2980bc32f4150625549ff3cfc6c1afd2fe78b6988d526fcf2721049749f9e17d617eb07258352c2fb62de69ef3c7e8c12152de78f9e85f7463cd25e78f8a87a442ef129e785948312263cf1f3d045e82f747b292ee7840082524197a1e8104c0831c414e2167d0fc48d39e4c7a0a3a9273c392c17b621949473c7fec120e17fb05e38b2925ecf35a70f594dd9e197a177b0fbd823ec1c960d4b0ba5836ec1bb6093b06898244c1746167d1f33c360c5ccf0b830f8e4d99e3f462f949333c32f42cfa0c6305418384a44cf0a870f4387fec1c0e17fb048b8371c49e53067865e8c69c3d653fa790698d34c7c8a370093d3c7acc1476093b072585d2c17b608fb1ad3c7cf4117a0bdd11aa4a69e69a6272098d3caa9c1c261fa30f7e825cc2cfa0e5512aa4aa9e197a1eb30bf182a0c11c6167d04b9827f42eba089504854829e44ca0cbc9f93c28ec12760e4b0ba582f6c606608fb116d48c9e134631929e93c2524197a1eb307228244c1a260a0b04d187fcc2cfa0d8305c18909c2f9217dd044e87ea410d2208b04584909e1002094918a382ca413e225f89fe3c26cc3d8e0dc70ffd8381c1aae17a719448d62a7b8f38c713114b71e197a1eb306898244c181609a30ff9822f42cfa1fdb06c185d2c598d2ac78f59836cc2f4629a306894b31e12f60e329a63c36ec452a1fba9c63c36ec3f760e4b0fa5820ec3e7a0bdd0bee8f652768f3207045e8988c17b61fdb04898392c2e960a3b05ad8dfea628f080104f685aa43e820df49b23c200412920cbd0f5985d743eba0b5d19038998c3e7a0bdb0bed820ec5b4a0e4b06a587d2c74360a4b0f55859ac14b609db0bbd82b2c3f96172b0fdd85af42f92097306898244c11161ffd04018821c17020d0d068e822741ada1fa90b60822c418a12087840082c241ad21f21044e49c1e10020cbd0f598988457f6167d0bb1825cc2f461ff3067685bb419820df49f03c200412921691059482e04164217889903c85ec3e7a0bdb0fed820ec1c96174b0fa5828ec16b61fbb04898dfee510a3aa093fdcc9847b16178c95fdc32f43ffa17fd06764f7ee2cfa2dfb85c18360c1a3925fb840082524197a1eb3187d825cc111617631b2d87ff42ffa09ed04c4833c42de2089d0be482e043e420d68987dc200412920cbd0f598be8c3fe6167d05c18360c113a098905048242413da17c905c087d042d51217b865e87acc17ba17dd1c3589a4c2f1a1f8d06898244c17061ffd06058d96a70f709b305538355c46f20c649fddc2af4136608a7042b87c9411660a5905e985f4c17e60afd168885d5a73771f8d0ffe8344a63770c5305298a62a7d77177b13f54baee197a25eb0725836ec3cf60d13048982ccc1a6617fd06c18d96a7177386b145dc38742f1930bb86558976a417708011bed88f9412120b810b788312466771f2b06558f4ee1c96174b0fed8d2524a771eb30bbd8f2d41caa0972909dc2af416ae17570fab8301c1c0e09070b5382c5c184e0c650fd285f4c2fb20afd04bc8216459f216b106fc4df6e10922acb0f95832ac2fba0bdd18354f76e3d66)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe4b0ba587d2c1476097b0fdd89f041a66088b048954b8614da3d16b170cb71c12e542e193f28299af9c30c01055e8231459f274e1863c828e418723ad4a270c5d9416ca17aeac70c215c51ce0e56a470c2d141b0970e18f59825cc2ef608fb072585d2c1b76093b17fc8f46c1a263bab13655ed8617120ca5049a5ad8611320c24a5b0c2004197a1eb32d40839942faa1f650bb28359416ca64a10439836cca0c20ce13e308370c6f2e27e71ee38bd3c18320e19044082f6c2fb60cf113528979c1c960d4b39508c17c18560abb06318b33c1c257c618400832f44fce2f4f1da3820ec18320e1906de87d2c4bce3a1b0b958f02aa0c37fa133d0581863f7e1f230bb75fe869f421f2304179de829f430d4f3bd0c2f74ec821f3cb3d0c2004197a27e71ee382f743e7a0bdb0bed87f6c1076764107258352c2e961f4b060c8386411020dbd0fde8353c119e0c2b043587cec2e5625e706118244c74360d130b4a85d142f322ccf066e87a8c9302305eb950c264419ba0cb10b54834ac1a96086ab650c2af43efa08fd0f3b94d02c94358a1040c826bcc28158a1ada082a3419c2774105f69a48419860cbd0f5987d744d4a7b4131908988c196216af06de8344c3d2209910ff98aa6ac6431f5d06788c494f68237730fed85abc2e96386b065585e34103a1788b490c32f43d660e3d04b687d7419e2312513529ed044c460bdb0bed87f6c19620bd7067b85f3c2e5e0caf0b5787abc3f7a0d4f05678233c1c960d4b0ba582a441322386b0bbd87b6c19560a2f04b985e242d2a17450bcc85fcc3fe220cf0bba94f04c18217d3051c83674f5821ffb0ff354f06157a09b3326085ee414f217d91f67947043ff6091706ab82bf465120bf3052982f4c116551c1871e8289c3fce0c0506ce87a8c693e0d12bb60c3524108e17470674824a2f5830d49042382a9c12521755053254b063d8e0bc70ffd8241c1aae0e571944822cae98317fb0ffd8321ac9830abd0f638271c3ff60c07048b8225c562e0afcb060c5cbc159e08cf0be9828e42f326340bba0c273c2fbe6d413b20822f2f6837641189256d06197a4a4105de87ef4c281534184278ff9ac6833a330bdc50d06197a0e1305418344ada8309490f59832a415ba3d9504b98392c11f6092b0ba5832c416963be4b0a0c7accec8208bd17a782b74437e3be4bb20c2f6c10760e4b0fa58292c2e563be51b4f52906197a1eb32f408f71c624a0bdb0bed87f6c10760e4b06a585d2c3e960a3b0bbd8f65410d61efb0f9d85cac12e62fa30b3e8308c17ae0cf70be78353c159e08cf04178344c3e461ea30ba285e642d2a4981065882a449b030c0505138389c3ff60c070bfd8271c62e62ca4a4c0c21841b120a790b548271c15223e92af40c32f43d660c7d0f898224c624a0bdb125f8a63ab5030801065e8aefc10320c19050c8386412320bd7067b8273c2f9e172f065785abc3d5e088106de87ef4de0208e1045c82bac2e961fdb1faf5bc061a9e094913f38f71c4bce174536808fd7c3fb6083b0ba587d2c1956172b062482ca419616d0184a487acc10c20ce104178c49417b617db0fed820ec18760e4b06a585d2c3e960ccb061585a6c2ef60bfb043582c6c15761efb0f9d825ec2e56085b1fff836cc17ba58010f6a822a43e622ccf04898262c3ea60c22ac00c7acc126a168b07098318c13220cdd1e8a4fffe18020d490f59825cc7b2a17f3064a824d42f2a317f06898244c558e1ea30ff982d8c145e1fc5046782b942f3216950f918834c14f209290f638271c1b8e1ffb06038381c2ff61fc706ab8389c2f4e3289060282fe43f6a08d104bc82da418821fd915294c5fe19860c23120587acc3d461ff30fe2824cc119e08d3057285e642d2a0d55053c828143d8e09c70ffd8301c3f8e0e2704bc82fe2577f1eb3111f8b2fc7d7e3f5f045e87cf477ca0add05ee886fe7eca0b4a9f5fc32f43d6617130f8987af4177a0873145f8238441bd2cbf85ed8c77c497f0e4b05258ef92517f323f1b1f8308c6e7e3be5106f4dcfe1496094b07258352c12560d9b06dd87aec12260949045e8338c19520aa90f98834141269363f9faf824cc77ca3a8b0f3d4c8fe19c23f5e911fc5cec3e7608bb072585d2c3e960a4b059582aac77ca2bde97efc7acc117a1f3d056e89d9257bf094906588b77c16520b8896efc20041962305f0b488a77e16420b8098efc200412920bdb0fed820ec1c96174b0fa58292c1956172b06588c17c2d220b2905c082c84171120df92cf8fd7e129208bd1dca832a419560cb10ba582caa46bf176512654f57e10020849062482c846bb5395f8f7e8384a52bf305f04248c19416553e5f84f48f03c10460c7f041f820bc5ff20a3b071d8392c1a961f2b0f358817a50bf17dd059e4c17e3f5a08b0902fc5d9412922565134b8ce7c3f52084895cfcce541291339f84a489a5c2fba3ae30434821224b3f0bdb041d8392c3e960a4b0b958da7a5d3f0c0b1e0a4da7e129208b106588f81c1952200a914fc7ea42da235db0bc44d27e1002094910278c13c563e1e8104c0831c414e217891d8fcd39c70152b1f84008f53c735e381f0f678e02c14760d3b07258332c12561f2b04ad82f6c11960cb10f9e822f4741e17890484838747b120b809c0fc200412920cbd1bcb8206418320e1904e7832bc1a020d4f10ca89f9c3dca0bdb0bed87f6c10760e4b06a585d2c3e961eab0b8d87d6c13b616bb0bbd82fec3f960adb065585cac2f9225f30458832c42fba1fa90f68829a4159e2acb046685e242e9e17d505b28351416aa17d904678e45c475e346f05a985c7413160d6d0bb685f8c1b9a3f949a37c3004746617b90f60831042d420a65055385a9c3ff60c07042b82d5c613123af8f59825cc19c63667126a82942735f080104a4832f416921f491892833c43eba26a51bcb82f6c2fb61fdb0458832c410320a19070c8273c195e088106a78392c1a96174b0548822a43dca0c2b0ff58276c14f6177b0f6d87bec19560b5b0bc4831242e8a0d0904ea82d94159e) (ReplayFast.packedGroup 6 0xc41061c87c3416621f090fd056326100231b306cd85e6c1c96174b0525832ac1892214527a4c5bc41701774985b287bc463660c49183285e6ab6930c3b06658216c63660e6531a4c5d143ea27d498f918359416ca1e9f068f85a542f324d80a2a4dc1c462e62ca52c7087b1c74661ffb05e985f4ccee275b0af24c32f4117a0bdb041d830ec63b60e4b0fa58332c16be0a3b0fdd8216c12260d1318d982d8c1cca0d6505b287a7c1a3e1f2323c48368c2cfa0cdf0ba285e643ec60aef0bec82d542f721ec70ffd82c9c1a621784a3c4c7d7c1822174510698f91450657389a5448f71c768e091306899fc244f4e219505ed85f6c1c960d4b052587aac2cd609db0bbd821ac3db61efb37445fa2612921729054a5ba26b52209d50bea8d91c4bf566898f59988241b662dc7190d8988a951309490f5985e743f3a085d16e082f6c2fb6083b07258352c3e9609db051d87b6c3f76488984898344ca1134089065e582265bf60cbca044cafec7bf57f09840082524197a1eb31ee389e9c432a0bdd0bee8244c1a260bdb0bed820ecc062386b07258352c3e9616cb061587aac13b616bb0bbd8f65410d60c5b0f6d85cac2f9209733a0489c1c192a2ac704d187fcc7a4e0ce30be887fb42fda31470bc182a845b1562098f598baec412a26eb3f708a46a98133f1704a45d026197a26150f595902617e221f8a204c32f4157a1ea304d1830142cfa0d5920f858026180e1686a004c5d8c12257ff18f8687ab2bfe3177105d45bfc616b20820a7f8c2a1c3d0e1ffb07038245c12ce2c6aadf8d2f84bfc2174ca5f8c2af413660ca30b5188e5287e30c011a8083522bbe3084732f887fec12a20a870fd8597c618020847052387fec1c0e0a87050385ec414620c40a0f8c320c15f97ef1849482d443f616ef184f99b2829de352f11cdc8f914108e0a470ffd8381c14ce0a07058b9d3c2a5e30a870f4387fec1c0e17fb048b8259ce9e338411fe9553c6137264f18f5c826643d323d78ac78c3524150e16870ffd8301c108e0e2719f0824a2bee308eb0725894ea9ee30d3105d85ddc63e8a0b5106fc59dc6157a09b3048b8355c15fa095305f95cdc611d60aeb072585d2c1476177b0bdd8d4129ae30d4904d985d543eaa33f2a2b8c25641881797185138389c3ff60c07042385a1ce3c16171842885aa282e30c0106209d30414216e71865e8318c2cfa29e1065d599c610020cbd20388306414321ecf059782ae4c4e345b13638509c62eaa0ce8be38c34d4174a1724b638c7acc11d60aeb072585d2c3fb617bb045e87cf45d3e0d12b838c341c51f23916b038c7b6c3dd94071bdd89aec42eca31b306cd85e6c1c96174b05259acc2f7632dc10bb28b192d7631eb30bb28b194117a1f3d1eed92ac2fb631eb3045e87cf418162662bad8c245c1aae38411b8c516c611d60aeb072585d2c2ef61fdb0bdd8bf7c122541b1865e87f6c1076174b0fa582d6c3f7639bab358c32f46cb6167d04898aee414754ab19f5d9c384a5630e4b05458d88285630cbd0f59821f418fa0b130b8987c4c11260a730b3982ddc189e0e4f04d785f7c3d7e0bff0fff87af4177a0bb304399ecc4a0616731849887feced817b318bb292c44da616b318400832ac15d60c490424826e43d7208c119055b4c6a8626e3118e087aac88620e4b0f95823ac11360d9b06dd8812c189209b9049a8a60454156e3184009c8c42e960b4b065582bac189208490f5c87dc46415723184a485e6c3fb617bb045e8244c1a260aa91ad5824d2a8636031148a590c61bba0ce8a218c7aac1c9608eb04dc8cf2c3d717031869492d82a0634bd10477580c612920a4b05a58392c2e960bdb17525df4618022759055e59f463e7a17dd13ca5ef464e420c6d17f55af4666b60800a5e8d76441cca0d6505b28217c153e52d1043092c44ada21f231239831fca6220a4b05a5823141c96174b05ed836ac117a31c1066e82dfcf2220afeab68c25245b1e17c90f558392c17b608c5386882bfaa5a34b11216858b4681a20abca168c2524c8a25b5116c785f243d560e4b05ed9a54418fe0aff046283044e1a30abd160882dfc81a3791127a88b3e469b60c78a7a8c7b1c1b8e1ffb07038211c3d0e3c62ada8c7c8c48e60c7f048b82c5c2e2e1ffb070382c1c1b4e0a470bab8341c65120aff04628d25cb4a169518400825242f921eab06d58392c2e961f2b04ad82d2c2f1a0e0d070e82e042de21788ad28c25247c8a791105bf9d1442f921eab07258256c17b60dbb1a455d1461a920d29177c591463e7a0bdb072587aac5b1e31c0a428c3524136617fb05038341c3ff60e0705838369c10ae0a470bab85c5c12523e451944891cc2eaa08b331c8c7ed417a6099505f9576465b1e4290b6c8c2524c32217c90f55836ac1c96174b049587cac1696719186588f57c60bd619184a499a443e7a2acb041d87ea43e96172b182f59a4612920c6907348a57ab5230bdb0fed92a461c96174b052587aac61754291a588825242f921eab04d5836ac1c960d4b0ba587cac2db60e5b06ed82d2c10025711048482e04718a08010f44835043dd957118400821243e3a53112d88c34841a196b11945d82122962317dd050488e2aa6233949040058c46100208490fc68328468156d1185238381c140e0b171a4b8c22a8a230b630f565e446122e0b173488c7fec1c0e0a8705238f18ac223166d3f08504462eca0cb8bf08c3004118a0c1112308245c162e17170ffd8381c160e0a8705238341c7c8a62118fd88ad04ffc17c118f9187bdab8231f23041b5b04618021f450fd885ec412a2083106205e0462cda0d4d3408c299c12ce1ffb07038211c3d0e2e62bff0c354418815fe186a48e104122e0b170ffd8381c150e0a471e659af8612620928a5f0dd7841a9173e18f728353aa7c31ee50bb758f8618020abd167c831e4dbc3085915ec5378617ba0972baf0c299c12ce1ffb07038211c3d0e09291f228816ae3c33e451a35547861b320b80b0f0c7b642cf941e18ff990d02fdc31eb305ed87f6c1076)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb170ffd8381c150e0a471f228bae2a3f37cd927a89d5e4e5b17ef984008252417b61fdb072585d2c14961eab06558a31417016af9861f829fc10fe0c2f041785d7c191e1fbf04db82efcf2f21e6f04628ec5c6fb60a0934bc8b79c173e08bd0f9e8392c11ca0bdd0f958dd54772a0dbf3ed8831b4eaf20e130422837bc4aa66d110fa88d25c7c8a2fc130ec5b5e617e60c5304595d5e62e2e791105838341c692d7979a93c9b9e4782d697985ed87f6c1c96174b052587aac195629b706245b9e6148a52791632828ec12760e4b0ba587cac1b564c08a53cc3914fb31727993e0834caa4f30a4517fc999c284f30e5114395f1e690f21eab072587cac12b60bdb0624822f43e7a40790fb682e3290f35fb93fdc9fe62a0f32c4b05ed581e6148a41d8a03cc38746fb57fb9999d89592bf731f3d156587f6c2e960cab062491ee619e20949050485f22d7730949048e82074962229dab1dcc2004197a0c75053a82e32db73178d060998c4418c555b9865e87acc93720bbd043997ce4605549b98400832f4a2720c19050c82464195e1eaf0fde9bce410460d4f39f08d25c2ff60a070ffd8381c1b4e1757194487acc13665f390f9e82f6c1c96171b0b5d8338c3e16168b044582fcc2d4a0b95056782d543f695f39bb1c87acade731eb33b1c826cc3e7a0bdb0fed8392c2e9616bb057585ae41a9e34970bfd8281c3ff60e0706d385d5c19c63b170f8582b3c17e608e505aa8312c731551399aab832f43d661f8d0bc682e0cd472763985458338c2d760e4b0f9582f6c98116a398400832f43e7a3c17156582f6c2cfa0ca1072587bd45ef1743985ad85d6c2e961f4b3c1cc7f6c15565ad8b41cc252419ba0b290fe6540e617020cf505c6500e6148e20d3070382c5c48c14fd986a485a542f321fb50bdc82354150a7771049452f6612920e131311836ec3f760e4b0fa587aac107667d0baeccd1ac3ea228970498825e487e23cf906ca9ddc41cc61758b0ecc2d149ee141d98411999c2fdb30dbb0bdd87eec1c96174b0fa587aac1956083b2d6cd30243e796ad9a9889302295b30a9104d85cb66c2220ae5063c9df4414f17cd98bfd9a444140d6cd98fa89656299b30bdb2d488392cc9b30a4b148a5136610021eab06d59b5641c96174b0b7887cac1696291518a257d661292089b064d8392c1a960a4b0f55822acbab15b5984a48366c2f360e4b0ba58292c3d560cab2eacca45471296d598f55836ac1c96174b0f9582d2c522a0c48acacc3004157a3e450bf48211c148e0e4725f087fec1c0e090705438289c140e0c2706d8828c44f860c4105ac87fd415fa42598b8682d32f8b30dbb0bdd8392c2e960a4b0f55832ac88b3291512ed5e16614260dbb3acc85eea90b30d311a195c166150e34d30ffd8245c48e57f99997c82522bf33080104a4832f42d0209110688859f47f361f30adccc32f4167e2dc118fc859f2a7330e4b0ba587f6c5bcd7d99906f9b642bb330c7f0608823ba9b332a6305df5d6661c96174b052591666522a6b30bcccc27a4d3d1599992308ff8462e54999b5e89d4a2e3330dad05d685eb43ebe7e1105af57a663e46247305af8245c162e17ad0ffd8381c3d8e08a706d38291c2eae32893a4c8347c99323e451894532661c8a63e8ba4cd92642f320bb8b24cc36e47c8a5898bc4cc2fb41b3958998b4a826cc3f6a1f5506d282fcc18a60b24bf8cc3004157a67a924f482d7c2f5a4c190fac830e4147217d9057782114ac3209e9383487b1c138e0bc70ffd8301c120e17fb048b8329c102e0e57062082bf42dfa0e592ed48392c1b3631b305b2968641a3d5619860082af41aae31d50bab568661c7a32891bbc8294c116616890bd287f4c1b3a17f10f9253066157a09b3063c87b1c138e0dc70ffd8301c1c0e0aa7048b8355c194e17a71f228c4a41bd20e4529f48ca24bed20bd30be982fcc15fa6771347454fa61a3e63e9867082d9463660d9b0bcd87e6c1c96174b0fa58292c1956172b38c85a7a6c1d25968a4f4c2a3413d23e452f74587a6636658c9125f8366abdd37fa9383487b1c138e0dc70ffd8301c1c0e17fb048b8355c112e1e870bd3963a4108a0aef05aa85f6465123fc70fda82f4c2d2a2572ac74d39a4a6d168e984ca82964164a0ba50fda583a63eca27c11ffc8c6cabed309b329608314c17e61f550fda8289410c97b69865e82af43dfa0c63115488ccaa6d30cbd138c995a417b6083b072587d2c14761fbb19dc595a658220cdf139087d7ab2d30cbd0fb28c6cc74b2179b0fcd85d2c3e96097b0fdd883829cd30c01055e87d6418720a390bec8310415fa0aef0b7e83964101a5da907258366c1b7631b30fb282d941a3e0a53044187a8c1a26434111995c1a614f20c79061c828e468217fa985d687eb419be1f5f27a89f6a418f167a9860082af4108e0a470ffd8381c3d8e0a07058b9d38414f17da98fac8c0f2bb530cbd051d8d2a442c175a9855e829e418f22ca5052c828e4402169a98f9182d7ca6220a4b072582f6c117a0b5d066f87d7cf2222472ab54d99c410de5e4905ae87d7c9e520d1306dd85eec3f760e4b0ba587d2c14960a3b05ad87e6cea5231b305af8399419be086d0ba29f8441aca4fc90f4f5fca612f20a0707038209a9e531ea32a948244c1b7617bb0fdd8392c2e961f4b0525828ec16b61f9b18d983994ea52634905af5d4a64ff60800aa94c2d8ccf920b5f0ba2980a44c420d5b05ad8352c2e960abb0bcd8c6cc1cca72293ba48347c48e609170ffd8289c3ea216951ee95c8a61af21f51063185bf4d8525c2986b287a7ad8530abd3ba48347c2d2a179906028289c1c4e1ffb06038245c138e358eb014c28ec6f420e4b07068256c2f194fc9bba48347c182262d0b3e4d6d243e7a0ddd066f821b42e8a58c9073287c8c1aca1e9f26e482d941a3d4dc9a2a491b2462e60c4d0bfd8201c140e1ffb06038381c3d8e0a270f738209c3d5a16950bcc82fe42f72168504bc51b2618020d490bcc9f52441a60a790668823443d8e09290ffd85fec110e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6070a41ac7acc2db60dbb35ea8344c2eba1ff30b765bf563d660a8b044585c72afab0cbd06898244ce8123e6706715af56197a16db065d836ec1a2671d506315f756197a08bd0f9e8bd9c2eba0bdd0bbd8392c2db60dbb06898aa6ce3ab17fd0ffe87bb2c3ab7cd51608507563eca5354bf6ac27a4adaa23e5312a53b561c960a4b298855b5647ca66d5a9888ed1a8dab0cbd122d87acab5ab247312795ab5613660df9060287ed412f209631c295f356197a1eb305ed820ec1c961f4b051d85dec3f760d13122d8244a91ab0abd04d985a8c1afe0cff060f87d444e420d3105439e5c43ff61ff90593834d497e16b5585e085d6296ab0cc31f2f5cd563e8a4ef0a9aad8824cd123ddb1eea5f5561696093b32aa5b5561a7208c2a6aac22547bcd75558525828eccaab2ff9212a51556158609c30f9e9a55617ba26caa4aac32f43d660bdb041d8392c3e960a3b0bbd894ec3f76097304c18238c72be167cad2ac26cc3de66ef0a52ad0e943ff17255babc891caa4ab53113a94589563cde4255948a999c2f8ab6c113f7857156dde209b2b62ac2cac15564784ba2ac7acc17b6083b072587d2c2ef61fbb28b2825cae0ab0bdb0fed820ec1c96174b0fa58292c1956172b1df291e12cf2b24e70bbd51e5670163179298856e5612921eb3253c8ef9414960b4b072585d2c1b360bdb06d5823ec117a1f3d24ca825cc3fba70310be45265612921eb3056e8de6ac32b0801065e8360418320a19070c8246417ae1eaf0680822043f7a69a531b298a54118a5494b14ac399411ca0ae505678233c4be60b1515f9552563d6609b32d72836cc2fe648a52a8a821143fc6174f38e28218441a634d317d98f9143d8e0dc70ffd8381c1aae17a705f98ca2442360cd51c1a8d0cc3d621fb50fec87be45ac15515a60a8275416ca0d65046782b3c2d2a179906a485cc4874a6d1124b28f9142e9e0b050568837442f52092905a89ddc412f21fc7041387fec1c0e0a8705038d25c3d614c158b989a794da223e45280a9c71449aa086105178d34c6fcd50158bf18338c125e08cd3af2828bc18da3fa704308d25c189208490bfd87fecd7720a8705c68d1ac11da0ad10bae8242c3daa0b04baf2c252411ba3bf906e685e44131a29e6b4f2c20bc2dc20c1138e28312441a634d30bf18f91473720a2f046e8233477f268390bc856b963d6609730f8599d942e627ce50b709ca12f9cb78e5042287f8c2e9e71c53688821847c8a7764bc72db4447c8a7f65047185d3cccca2fb30430956e2fecb71c5043095d942e9e7765b3328becaaecb0e550b8259d96186a09d505b283594119e0acf24b28c2d42e9d63658f5985d14c4ca09730f85945942e9e73e120b282d941aca08cf05679259616aa17d92ca254596108a08e30489505962e9e6d111f22999945f660861379c98e12cccb1ec706e38ff1c3ff60e070f9a8355c2f4e5c24b132c7acc1b6673e12bd29c194108a646506718808ac8cb0a2f2c52824bce38a0c6d04308fe9ae0cb1eb306898ab1c3d461ff30505828bc3f8a73a5046755e96186a0b6506898ab1c119e1ea305179ce962d2a179931d2c9c5c874b0a27071387fec180e17fb048b8271c692e63e0a2d2c3044506659a5b6888f912d34b1eb3066185d14994a0973236282a34cd4a71c5048982184108a5f24b352c238c2e9e73e112398245c162e1ffb07038369c148e175719448f914b8494ca58f59836cc894a50a5101151296145e68a5123956296108a0ce2b452dd5e4125d48a586228d99ae14b353105dc542963d660973067182114558d5f258f728388c16467d24bb92c7acc14960b4b072585d2c17b60dbb047d822f43e7a0c13060593782fa4b0abd040c82f5c19ee09cf0be785cbc195e1eaf0ba782bf4e0b26d11048b82c5c2e2e3e450ffd8381c160e1ec706d385d5c1a0e32892fe2828bc40465c25072582f6c844b08bd142d87cf2b84b0d490f59826cc3d56171b0bbd825cc3e160bf305ca87ed411aa0b55049482b3c1a5225f2afe2c30043ea235530618831046822220905dc5ef1610020cbd063a829d41b1973c5b03082af43e460e230591821fc191e0c3f053f830bc2ebe09b705df836fc15fa08c53abc5c716c70a0e65061a827542faa17650fb282d941aca7ac510ca59b1611ba3822a362c7c8c105d7ac5865e82f6c2fb61fdb041d8392c1a96174b0fa587aac3fd609db051d85dec17f6086b062d87b6c16b61f3b0fdd8244c1c260cc30f7e9dd142f7a63b906115dd1610020cbd32228206414320e1905eb833dc139e17cf0b97832bc3d5e0d4f05678233c2e0a174f05aa85f641a8a5945ad228d25c2ff60a070ffd8381c3d8e0da7052385d5c2f723e45194487ed43d2a0925242856916136675a933d487b1c1b8e3e450ffd8381c154e0d570bd38ca24c7225f68b222c32f46aae167d0b4187a0c12921eb329c2825cc49aa0c0b0ff995e149f0b17c93bc2c33c4628d5785850485f74113947858400825246d3e305f065888a7c2f91538585ee8c05ac70b7ed93e3c90fe49b0a083f357c53616cb0a08190fe7882eacb0b4a8506618244c3f0a08450522986143e465bf8b0c2c82ec10ea0ab70b878257c2e7e0cbf0b5f829bc3dde59991230997e4127d4a8585199d212e50b0bdb0fed8392c2e961eab0655831248f720848ba42d1214139e095f105d5121610020cbd3f0287ce4118a0c112d82829f416020c8104de85ef4432a1fdb0ba587cec18465c05060956c16197a20bb05eb833dc2f9e172f065787abc1b7a1fbd39f0886543fb6174b0f9d8308c122608450ba78c8cc41a63e45175c824bafc0b5bf92702829bc41754e05840082914f2f20e13058083204b8095a0585ed85f6c1c960d4b1a0087b6c840b1f5d067882bb2b80b37db05049a01417b61fdb072585d2c68020cab12b25a0165bce7db1072587cac77296005860082c342d3a52e127f896fc414ce17e90ffd8b16c84f21fb0adfcc2004197a0c19050c8353c148a08b8a1fcc23ac15d616eb072585d2c3e961eab3c1c597e6122e) (ReplayFast.packedGroup 6 0x79710fa7837e4122a0d3505ca9c1b417e616cf05e982192a43b1f710be4588761a921f51144b82a1c6a221ffb0fe48b582a83b09311a35590763f2a08d91b025e0761476093b072585d2c17b60dab047d967b2803b75ad0f595ffb617ba2ea2aff6d1b541a256fed84a487acc17ca17e50ff28205419923128adf6c200414760d3b07258332c3e5608eb046588514189222cb04dc5d7b65ff217653cbc834ecf3db2179148a567b612921eb3162b8f05ae3db1f3d05ee95f52c3db7bc504ad8b02ce8715eed84a494c4414960b4b3b928392c2e960bdb06d5823ec442a2fdf0be454bb6186a17650537821bc11de0d4f05b7879bc2f5a7c6d3f26513b612920cbd0f59831f43e2608930539859cc18fe0b7f0bd692c44b2da736d29888292c16960e4b0ba582f6c1b567e6cb9b6c2004428a08493f7c87cf498120e1d0f55836ac1c96174b04ad82d2ca071596d84a487cac19560e4b0ba587aac3fb67e6d97cb85f22bcdb7c6d063f820bc3cde2ff9051d824ec1a760e4b0ba58332c3e560dab04658a4544b6d7c6d8bd68208c10de08ef06a782dbc6aad646d8bd682b84c0f1786d863f85eb48561686d84248925c3d71706d846c87e544d71606d8400825243d660a8104e48372412ee1eb70feb85eb415c22c650f9e822f417ba70e106058344c2f76174b065582d6cd62175adbe6a88d6c3e7a08bd06dd82f747d4569ad85ed87f6c1c96174b0525828ec16b65254af56c2004129254ad05d69f2b4150209c906e4825dc3fae7cd50f9e822f417ba08dd38705f2b68562667105b7821bc762e1faeaa56c32f42f3e0db705bf828bc12de089f0684821243e560aab072587d2c14960a3b0b758eccc51663992a396c7acc2f361fdb049a8382c1679732d90ca82f6c2fb60e4b06a58276c3db6792d0576833c4ca5b34012296c5f74a599792d8bae87d7468023c1529665c4b610460a6f0f72827a4b39a5fcd2b1685d142e62662cab16d1734127d662d90698d34cb34a422d045e87cf4442a0bdd1baa8ee8a845b0bdb0bed8392c1a9609db0fe582b6c7746682d05e69c0b4127d682db36283374e599702d86a482a442f221eb13fe6c34a4d7c15fcd86a487e14108a0c45072287bbc44ce20d317d9966943d8e1ffb0593824fc1a62485917fe824a43fb208d511f087b8c7f8d45cdb16694734b39b086131dc8256ca7320b5aa8e6c2314fd9a4ccd051f5fb3610c63da305ed85f6c1c960d4b04ed82b6c2f9a0dcd05c899b14e59b34012966c2824163962cd86cd8216c1c960ccb061d8b79a999b757927a89f36459f20c7912799f384efa21eef04cf97d34163d60cd862a825ca819b38411c195fd36c4220c00afa6c7e5478e56f4d8f8a8c2929e9b1f453aa65dd362ea23662aba6cc3841225674d85338259c3ff60e070bfd8211c3d0e754ca9a6c32f43d66167d136594ac414756d4d8510835a29a9b095137f85d536f8aa0d48aaa6c5c5412e5654d848b85f1c18020abd063c9b78414f1714da95a82522a29b0a510658585361a2646d504895f936c4e2764d3e6a8ab1c8449764db3268b6944329664dab6a96954f89a624d3306820dc3dee0b4f2b06589363e72174522265f13618020abd04ba835d416ea16b70f879ea32889b0c01055e96e341a320b190b8c838bc185e29330f9187b943ea2087918998371c156a0e070f438e6e2b71b7e8d04a785a3c79aa0c8f3e0887b943ea2166d1a638344c1226098f20c6837dc3ec6219534c6c32f417b6745507258268c7771418d99198b45afd1b0c01055e9923412ea0d7505ba85adc2f9e7a8d86af822fc1c7e56d5061f87d143ea2166d2a468cf543e460b4d21709a8d2a91b660d0b375923618020d492b0687c4411220c9105eb879dc2eee0bb70fa295b54136e570d3306820daae1b1f390f72954328e1b0abd06d882a1c3d0e1ffb070385b9c122e0dc71239831e452a60b430fa185ab2aa1b0abd2e08830442cda0db1054387a1c52a61ffb070385b9c1b8e0c7905a187d0c2d5a1fb6ab06c7d148c19660d91f2909528c1b0d49065e826ccdd6a6a750b5e85bf483aa34c711f28344c122666d50f518268c16c65a55397a87ce4432a1ee52bfa830541c2a1fdf041485d7cda223d630f9192952afeb4af520fa9d154e78a1ee531fa8d34c41a659f526cc58fd6157a09b3064982a4c2efe16ff070f8a70c4e424f511a108dbd2b3eb34d310698a58c7c8a61b5175c82fba83eb17ff04bf823fca7c260610fdf821b4e0b220d30fa8836c415a22292a57ac2184e71172f5adda9fb5484aa0d6f0677825bc2ede086d0fa89ddd47be617e10bfd8281c3ff60e0705438231c144e0a4704138ff147c8a289704bc5ddd618020abd071e9cd54f2227cd90b4e82bf47082170d2cac886544e420bdb3a2a82a1c3d0e0e4b05d787fec1c0e16bb069882c9c2dce0e1704b3979d282eb0bdb16059c152bceb0ce30f5682d343e161ff5051e8310411aa09390bc25a9d6197a6bb507258292c3d5609db051d85dec2cfa647529da94c4471b5647584a4832f43d6634c71a4a91cd41a2609130bed8e86c17060d8306a587fcc1416578504358316c3db64f84addad095418dd6bb585ed836ecd36a08bca9dac20041b7617bb1e468392c2e960a010fb0828ec16b63aa138e25e6d6e0b259b5acd289c82d36b1eb306898244c18164b34b0dadc164b34a6d1113908a58add6b0801065e83064143209cf0b97832bc1b7a411106a798ad4ce6952b585a49c0c2c56b0bdb0bed87f6c10760e4b06a585d2c3e960c2b0f5587fac2e361f5b0b5d85dec3f9617eb058d82b6c3df60dcb065582d6c3f766194b39ac986c117947359a6385d741a260913259acaa6c3d660db305458e86c3e797d3585f9828f43dba1ead042685cb2aa6b0801051082f428a6b0d4904d9834d41b2a0b95049482fcc187a1f8aa09ac30042ff60b27062087f642f09763585138389c3ff60c07048b8271c5ec16a358fd885a1c180e0ce70496838b43d460d5d1c395b0d6197a0d13048988b6c2fb63a1b06a587ff42ffa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x55a3065c8226413320c050b3e8398c83e155a3865e82af43eb21ed90bc2859f42dc616fd057e5468e18020abd0ffc837e41cc65b3cb751c231c144e75d8bb51df934c8da0dad05d697154ac0654a3064f87e7ca4fa094906bc9cd0c99b2431d0f7882d24864554a386a49290c92460d9f048f85e7cbf8609790502834c4512e0a870ffd8211c2e8e4cd9226c90c743de24323069487d74f8460929059e87fc4c861432384a485f24b6b25f59050485f743f120b3d0f9585d741c9664d9262e5248e12927bc30b8f8227cbf8609790502835e499b244d9218e83424f84617c92dac97d6410aa17dd049a82cf42eba0a94be11c32f419e21f5d0fc482cf43e560bdd07258292c147616bb148a8eccc5166167d06718200cf0b15fc38fe38209c3ff60e0705438281c7be63700bde1d49f418020949055e835e4e68617a905a4830248586097505ba826fc2f02177d071f87d44c3861fb130ec82184bd0609eeb0e1c352413660a870b4387fec180e08470fe38355c19ce092904bc838b41a621edd17d587b8c17e542c3ba6197ab4522a1ef1239e5330e13c243f0ba61de30c6e0228973f948f7caf1870a870ffd87f1c12f20a0535a18a4541496094b05a58392c1a96174b06cd828ac3cd608fb2a9a9d60ad687431d3278982f2e68709490be4823c4162a4143328187a6413323d790f5c89ae411d60ceb062a8392c1a963d950fe5821acc2e141438f598a4542ec20a4b05a58392c2e9617cb0fd58366c11f608512ec15290e12921eb3053f836fc3e3e0b9f061f949f41af21f512cc182184522a17611b808292c12960b4b05438392c1a96174b0ffd85f2c3f560d9b0515879ac11f61fc70428825e4140a55353ac185f2411e20b152ec1c5aa4126a0add30665d60e3d6608553e5e824d43fba554cacc1c2524d1060d290be482154dd060bb112e197a0e8d7a47dcb741c2a1c2d0e1ffb06038245c1aae0e27254191af413714a83855e826cc11321e9904cc830147af20e6304b189ae415fa0bf30b8a8320c3e1626cab441c25241a920abd04d99ee74bc060a870ffd8211c3f8e091706ab824a412f217a90be4823c4162a6503044c830141cc60963057e82fcc2dc60c3d06e98926aca0709b9067582bac2dd60d4b0ba587d2c1636179b05559ed842f895e0386a482ec4512e093115b05580eed7a73fd053f836fc177e1f1f05cf830fc18020abd06bc87d44af3a7b9d0ffc85c0c12c650030f60905c42eb20a3106639802468d5500386a4826cc6e025df10543824a43ff617a9049882c9c1aae547d05f9837bc3dc60b84b9fec35e4e5fa0d3f0b3f8327c3f3e1f512f7e8e6e42d0e431d0f788301c1a120e270fc4837e43e56089907258292c76655efd84f085f847be643f10bfd85ea43ff6547d054385fbc1c620bb0b97ec2af4d9fa4d7d0b4f85c7cc9fa089eb67ec2af41b3e0c5f0bcf993f63ea2579d3dce87fe43d4617032fbe827842fc26cbd2a0e90fc2befb0d49055e92f84bbe2791137ce824a470820afd0543824c42e1a78590ffd82d3416c616e736bec30b42d594d7d860082af4df7a4be1293e945f412ea0d7506a687ccc1699517d84a483524bbe209290bd485f2411e2667d3b1e8a452ccfb54ad062495e74155608990fa59c9f62dd609b8a93ec7aac1b560e4b0ba5823ac16963b33148a993c2a8fb0949046c9c1b4162a17150be4894ec1b560e4b0ba5823ac169629150f5c5bef61802086104f085f84ab7a43f10620824c42ff608070ffd8301c150e16c70b938d1aceb7a61bd05f75d6f6dd7a48e0aadec3524157a0d7d071f95e742eb26cbd046392e7468d561bd846c9c1b43d7217152fb85baf6170a16e3059c5daf61a921fc90694922f28d7b0949047585bac1c961f4b0f5582aac2f920c0904245f2f610aa0c0906b45b2f6157a0a870b4387fec180e17fb06638f7cc1afa1758a45ed58f411320b51399e582f61292431d0f788ecccdab20a4b0be48392c1812283ca39ec7e24f67b263d052556cf62eb20afd0fe090962e67b0c0104a482af499b2431d04dc8eccc10c20b4b0fd885d2c2d0e0dab060385f24168e0cc707138f3e42e06175905e082ea41aba285ebb1ec90f41495563dac1e825242cfe0c9f0fcf93364863a5b592fac87bc42ea26d590be4834242fba3511059e87ec42eba0861262e560f6c07a0b511a8887ec410c254acb01ec5d44863a7bdd05cf837e46a2279710fd894e744b8547dd846c87ae2f7bb6bdd1a8887ec2d7bb08610f5c837e46a220a2730ec87fec2ff63df304f7823641b3d55dd860082524157a0d19058c85c643e3208f706e787f3c3e5e0aaf04d7836bc873a09e93f2685d94175a0d2f071797d743d6a08b50b728339489b20ccf0b6787bc41a121f890f9587d44af3a0df90725834a4f2e2166b0be482b442fba085506b457d76197a09e93f2685d941b5a0bad0697838bc99b244d9218e87d14e2ba0d9524ce821843d7209b92df685a543ea27b9d15028333c3d460999118d9e162e2bb09492bce834a42ea217c92dac97d64141217dd059e835742eba4c5d04308a4543f620a4b0b438392c180e1f2b05a397fc43f114c5d840087acc3d7209b9042487cac1c960a4b0b3585dec12e60955049a835a464e6218ab7cec31b453714f9d85d697fb45a05579dbdce9f872cf3b7c59218e9a672f73b0d4905139e5c4973b1ffb04988d5caa73b08d9043087ae2873b0ae9055a82ed47c8a08473f2687fec175a0a273f0e838bab33b0d31310e5a676c13a769ca4cec7d143ea21fb105438d4443ff6093105538355cbc39769d84009aa74522a3b330f5c82a6463156a9d865e87acc14960b4b04658392c2e960ccb06cd85bec11f60d3b049a8395412e6175d0fd18284c12161f6314d958276197a1eb3044a9947419723b33056c82d2c1196174b0665823ec1a7609730b3e8238c17467858a18ec23ac2dd60e4b0fa58292c3d560aab222c594762d320b7910428284ab23b0d4904238ea22923b0d4904d98211c1aae3a9b04945f8763ea20df8af0ec26ccc43a) (ReplayFast.packedGroup 6 0x1fbb072587d2c2ef6083b04b98322cb4157e4b840082524a7160c710f38827a4f895664bbd259a92c12257a4b865e92e4c3d656a4b86dd8392c1476177b0b3e8334c12e57c4b865e87acc9f160d13048988d6c11160d8328258268c3f46167d14f09aed2a0971eb304b989b2c2ef60ba307259af529f171eb306dd87eec1c961f4b0bbd820ec117a1f3d064588d52a7177e4d065e87acc2dd223051681836ac2f56088b06c185d2c19962693049d82bec542a0d12a8c5c32f412da50332cf985af42dfa0af5234593dcaad170dbb38798d31a8d170e110b6b8375c166e0cb7063b859dc1aee688b04308c76c3f1a095b05ad8392c2e96177b0bdd9742c1225688b85f69a82c3e8a4f0b06dd8392c2ef609e917b35bc2e2eba2326a785c344c12263aa30f5182d8c1b6e1f510bdb831b4f9b26d0b04ad8392c2ef65d0b84f488b6ada170c0106c6830349c160a3104988310413d208bd06ae9042c136a59a530365042e18026f9d3de887f04b1e14e0b86d882a1c3ff616e70f5683774b41709e90f9e5a82e197a1eb305ed87f6c10767cd5072585d2c3e9617b706db85dec15d60b5b0fdd836341a26091306068268c1006698d05b1825cc186e1f0b04a282af41c7a0c6d3c8887d441a620afd06d882a1c3ff60b270b738385c3d5a0a3d046a85e143eb20839065c87f5ab3e7080104a4832f4a1e66553257982d74f9aa30230fba9e04c1a7a09110b8894d34179a0b832ba682b6a95e778f33a7990bcaa5e70de935099984a85e70cbd0f59828ec2ef60bfb3fa95d3ce1c960dbb0689835e4e12578f396d28e86ab1e7757927a89f364b5a970f3960588c12a1e71eb306d985fcc2eba7bb33bb993dce13d27e4cbbb9c200412920e11048885c442dae0dd7059b832dc18ee167706bb9a24c1b6e65730fdd87d2c10763fa2b2b9c7acc1a2609130f518282c3fe61fa33f39985ce1c9609e935da5f9ce197a0a3b0bbd859f4e8120a0d061b85edc128a09e906a4838f4117a38db0bed87f6c10c20d4b0ba582c6c16b61f510698831b4f2220d8d3cb8836c42eea176d0b438301c19ce0a170b96827741b52440906029ad841c6d7bb3a9d985b5c1bae0b37065b9e6caa7671eb313118ab1c1a2609130ff987e8cd3660e4b0f5588c14fc9979b38708831dc856569b384008256c2db66bb5067688c142dea09ab06d585eac1a96174b06658376c3d760b4b049d82bec17022621071095f52856709e904a483524197a0abd0f59838f4117a61d505ed85f6c3fb6083b061d8c76c5b4a0e4b06a585d2c3e960ccb043085a6c14761edb057587eec10b6167d06898244c19061ea3050587fcc16c61f63049a85bb419da17950bb885dd4fd1a167706bb823241b6e0c370bdb83554128a79110fa8831b41a620afd06d89e5c4150e16870ffd8301c108e0b270b838339c142e3e450bc2935342e5a382104ee836a43fae73a32204838daa067080104a487acc18e20a710f3882b24120217492f299534c1b66175d26e994f4c1c9643d2a9e9c5b6c50164834a1e9c32f413b60a3b17d087c729ba70cbd0fd18b694e6e208950689822f41b760bbb1dd9837a41c960d4b0bc987bac13b60a3b059d87f2c16d617eb0f6d859f415da280b23c987e4411f20cf90f3c82e6415b20a430f4687ae2a9a70cbd0f5999d4c1b761fbb072587d2c1476177b05fd820ecfea7167d04b985d8c17ba1f3d05ea8262acea71eb3048998d4c4d9609730fbd8352c1bb64792b1a9c32f43d660a8b0bb1859f41c760d4b06ed85c72caa70cbd0f598256c16b60e4b0ba5828ec2ef617bb0b3e9002412e55e53857a9814c3d66625306898244c75460ba3241a8392c13b6177b37ea825cac4a71eb306dd82eec3f760e4b06a587d2c13b6177b05fd87b6c1076097305769bf54f7262f66b029c5d74172609a30b768344c61c21edabbc9c7acc106a0e0b045e51e4e5cce0cbcbdc9c2f54127a098ab5c9c2f7413154b9384458360c4d9553938b4a85c92c7270c8b04b950e4e10020e0904248248415494d93845192352eb271eb306d982a2c44c1459384008252418e20a710fc45264e3d8e09c70ffd8301cb23a0e2706ca9ddc2dd272eb911338c4042e46092306dc8d4c2f5271fb10bd882d44d7c14a93a01c8f912e52769a92a9454a4e1b76483504898dd9c45b55c93866e85aa2d92717f305f95324e3e560cab072585d2c1476177b0bdd98532d12717a3046e8c16ae1270c6337388aa6c157617632ba657c4e197a1eb33c89822f43e7a38eb36898392c1b761e7b06898244c1a660b330ff98360c2ffa66b0b689c7acc1476177b04b98202c600a2dc6bc89c7acc17b6083b3f708392c3e960a3b0bbd87eecc5c15e13840085c14110a172106ec5584eb6220800b309c200412920911068887cc2d427092b0b959c84e1c961f4b0bbd820ec5ecd7c1384a487acc3fca08150607833243f667f1904375e04ec3aa601311825a04e2eba1f5d3809c25cc12aa17c8b009c7aac1b5617ab072585d2c19960dbb049d82bec9f3947e3860083524fc2224610b3f8245c162e17170ffd8381c160e0a8705238341c2f621fb10518824c4643159e3851c8230ad3c70dbb072585dec5ecd51e3865e87d8c120a0e050b3e85a643ef227b9065c55b8e3d460a12b371c200412920b3d05ed85f6c1c960d4b052587aac10d60b810be4836442d514ce38f5985c242fba09a517f382cf2f1c70d4904949247411aa096314255438e13660d950fda82d543eaa097905f98258c79f1576384a4824d4162a17150be48f0541ad14b638f5983264c83a3c730f3c83154914a0972b6b1c2b8c1ba64534bab1c30041a9209b3046a8335412520bf30f6e8258c2e160ba904299ad52fcc70d4904d9838f470827355300290334d8c6092906ca87ed4d5aa51a30b7c825e41a620985066a9f4d2d8c70abd04d9824c4bf460d3505ca82fcc187a0ce9054487c34169a1ead0bfa82b8c15f95fa38fda9468c11aa0978bbd1c7ad41b6a0b35045a85b9419ca09e53b5152e8e1c820850b9d1c32f4157a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16f10b7050fee1bd21fad0f729a9ec10c2799931bd82a34b33231730bfd8201c140e0d070ffd8301c1c0e0b070f6387c5c3dce0a970bab85c5cad5261e93ba48ca241aca0d1f0f4f8845c1c9a0c4d0ba28337c69660aef27bd8392c17b62c11049582f6c19760dbb3db4822c43e7a0e130568837748a214f7b865e82af42ed61feb1a5485af42dfa5e13057e82d8c2fa659e2b1bdc200416be6bbb06e18c55470160a3b069d8392c1996092b0f958366c12b616db05ed821ec11960cb1049a822f43e7a0b651d0787e4ccf76787b14ef569ee2f866bbab53dd89ec16be1f23223d987a2c4f70a8d35dd8330c70160a3b0f728392c1b360935223dc5d14c9b5787b840085bd416820b8d0bf687bb2a0f77c1337f687a7c15d20d65049a5beee13d227a6a7ddc2524196e0b0f0be459eee19c21788a3ddc25243fae16f70be45aeee1292775b0732830d4146a09d50bea962ec1c2209c906e485b5c1bae0b37065b831dc2cee0d770f59900741b6e74bb04309eaecda767e6b06898244c117a0c0b3a9d5eaee197a1eb320d887cf417ba69e3068987ff413461f8d04b98b12c12b574bbb25d85d943fad64bb8ba29c164b36a17b6ac5dc20041292453b0638829c43ce216c90f6490074e6766d3b0489832f44f4e167d06c190f4c1c960bdb29495cceeda760d1305d18268c906a2c4b361a5b4ee1b7672130fdd5d4ee197a66b132a98a7028a7709490f59900eccc761f9d042e8b704b7320bdb041d8392c3e9609db0fdd982241225663b84a487acce07608613f26837943fca08150b9b8383c1b9e0e5f0b6f8277c17be0cc90bb283594a5da1e9f0ba297a64f825703b84a487acc8fb63b46a01dd776c83622dc1045e87cf412921eb310bd91f6e1bca08150b9b8383c1b9e0e5f0b6f8277c17be1fb32b545776e10c255db06f287b7cfc9955dbbced8397c3e7e7e4cbcedda76c9daa0dbab4edc344c12263aa30f518268cb5b656db3f2682e742f1e1f2f3d6d55b6e1c1e0dcf0b6f9eb6ec8da4adaad6dc5cdc14ee7e4ca56dc25243d6644db3f268205413be0bdf043787d7c2e8a7293326ddf04cb85144db84a487acc2f3a1f9d042e8b70417b617db07258352c13b60a3b0f6d94222eeb70949065e87accef360b9d0bce87e7410ba0877053b8363c2f1e1f2f0f6f87cfc3dfe0dff0bd9831cc1a7a0bdb0bed87f6c10760e4b06a585d2c3e960a4b04ed828ec2d761edb055d832ac16b61fbb244487e14108a0c450522838d43fde0b6f0f7296694da22505b0b5e9616c10c2736b0fbf5616e197a1f8d0ffe8338c1825505b865e859f43efe736b043085e3417066db8bbcdc25243d665c9b06f282f942fca0d370b9b8303c1c1e0dcf072f85b7c13be0bdf04f4991b4d35a7a9b045e821bc19be17450f7296694dfda08611a4b85fec3ff60a872c648211415de289705ae87d7af5370e45049a8366c2f360e4b0ba58292c14760b5b24cc5726e197a582b0fc282114188a0a450722838d41baa59eb0b5e9026c166e0a0f2df55026e96361fd70b7b96faade37219505ae82f6c2fb60e4b06a587d6c15b608cd06e652c6eda367d1b2df585b5c196e751abe8dc21c4161e751ab68dc375c11ee5beaba8dda06c11ea0da30400825248fd6721b0708824442e220c770b3b830dc2f6e17cd0f7296694da220d31056d941ac1a96086106ad87e32e437080104a496fac18e20a710ba49164c601630a30655823742e962aa30bdd8d08ad0371ee523f59d4acb7d61ed705c787e3c13ee0a8f0f4796694512e562b237551fae1aee0a4f2df5da6b4bdda1f3d05ee909aaa7d743eb07188c46a87d70c0106a4830c41c62092922f587e646d225baaa2f5dd8d4a3d67770acf5c7accc8d60db33fb595baaa3d71e850b4282ee41b8e3fc707038212c2f4e211aab75dcbac141e7ceaa375c2af413664d93382c5abae1802576b055e5cbaefed642eb04309e9aa85d750eb3e75d7bb4f4d55ceb8600835243f0208410f888224419221e770bbb82edc3f6e1ee52d95543ae10e21ed729b585bdafed7080104a4824442e224c6b3a9555dae1a320b190b8c822bc1c5e1f4f2cce834bae6d70d31283554dae100209493d3597bb418e20a71047b82c3c171e1f8f0527827dc60161ee52cd282374e0b20a8f144b87a3afcd70cbd05ed87f6c1c96174b051d82d6c5e02167cbd35d09ac8b262ee70555828343e96175b0bc6509aed35a37db0f9e8885471754c6b846e85e8c77aa08bcb235c200412926cab36d59daac122217113f55541ae1a927059242c87ac412520951046a96eac3d8e3fc70ffd87b8c82695bab86008becc48e60e23059185c5ce14a0b070fec8c45adb57080104a487acc14e21e7122c98bb9c3e560a0d07258276c2ef643d331c982c72fd570b5d0fba8b04457aa0bccbb55c32f4e5561f3d1e0b87f6c2cfa174b05068a08ae5571eb3133182f7419ba0973283c822f2d957662b2c55836ec3f760e4b0fa5820ec85e558ab8f599acac12e6177b047d82bec1c96174b066587cac17b60b4b0bd59d4ac3e7a4593356c56cae18da470cb595d0cac1c960bdb065d9d64c3e79432b865e828ec17f6167d0bb19ae4aea570e110b6b8375c166e0cb7063b859dc1aee0c370feb836dc2f6e1ee50698963ccb34a346b2b15cbf04692d662b8f599e92cf8560c1306318aa6c15760c8b06a585f6c3e797c2b8f59836ec3f760e4b0fa585dec10760973064587cf2b057080104a4832f43d66518b05a99f92c1c220911068882c442e2216d706eb82cdc196e0c770b3b835dc8196664b065e85fccd1260db72ce58344c12261fa306c1859f4c2e60a3aace5c32f413660dbb0bdd87eec1c96174b0fa587fac14760b5b041d859f41b061f83042185e343e0a17b70430830dc2eba0d3d045e8377415d20c6d05a287b4c6e020937054382d543ff60d57194482fcc3dc6249aa065d6d2c13460d1305dd87eec1a961f4b0f7d820ecef266f0aada5c32f43d66454b06898244c3ffa088b04b985dec1c96095b05ed83634143a5a0aa2a5c7acc1b76) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1eb2afebc5d7416796fd78bc18338a9faf51e10b3e5df5e197a1fa33c2c9478c19c60d550bc183424d0d973d7840085aa497460c48a1ebc27c41b226f4caeebc5d34430269e6a6ebdd7b4fc9975d7948a9635cbf4e0c48a2ebc2ad47c8a336106fc5a75e14627ff0a4ebc32f42f76174b0575825ec13721eb90599834cc18060843106559b5e13d21f88a36bd378416797ad78f95832ac2d560e4b0ba58332c1476177b0bdd9135ab9af0a4b04658392c19961e7b069d9f85a89af0b7b3f0b5e35e16964598ac6bc3984428968d7847585bac1c961f4b051d85deccf2d7f578fa29be72beaf0b55165985f643d8e32930fd259d5e2f32169506928f2cc14f16b57855e87e6411a21fb90602820e469357d5784da92a4abaaf1ef1199d8efca9aaf080104a48388414421f8906b48a76ab2af4a933749824fa92af1eab0b8d897caa2af355735dd5855e3de20c48a0abc27a43eca7ec7282b82b0c13865f990b7082314ea8e1ef11d1e85edca3f20e36a92bc2b6c3df60dcb065582d6cc3296c57868d82c6c1c960d4b0bed8d25288af08c53ff35e15e100216f10f449b5342dc17057872f9e21aa0af1ecb06e582f2c1c96174b0fa5828ec2ef617bb33cbc35ecfc2d47978bd6969eaf72f571704309745c111e09e9244b82eb4118a0811268b8d25c2ff60a070ffd8381c3fce08570bab8ca2417da0e3d04b683674722e16b31e4c87c7c3d260b53115982d943de20b9f2d489fb9c1a126fe70f95822ac2eba7da70b8a8392c1a96285f04d187aac10d60c5b0f6d8c51c6d8148978b44838f4fc9a0cc31e07825b4692e17fb0ffd87f9cf131571784f492c5c175a17ad06df82314c3694b17b68b8223c118a7e4d3e93986d41b7d5d178bd69b45eca2e5516a68bc36fce4aa0bbeaa8bc5eb4d7756517b7dd8e02a8a2f0a8d2d93836b4175a5c16a48bc200411c624e32bb285c841ba17e17865e87acce4f227c105999285c12e617530445859f42ffa0a12a50bc32f43d6609930ff9859f41b060a12ae0bd999c48c25999058b8381c148e08c51f2291f8ab02f1ec706e387fec1c0e17fb042387a1cc28d7fe786009299c15796fe78400832f43d660d093f7387cac19560e4b0ba587aac2cd6171b052d8276c2ef6179b04b98315417ba57632ca3822742e420c4306865a79e157a170d0f8682bf4f9ce34f9048b5fb9e3de23bf2af73cefcc12420cc5067895c9c154966e78f6587cac2dc216f11df95ab9e10020b8105258392c3d961f2b17f95f39e180274e7055e5b39e3d8e1745063c5d39e3fea17f518085939e157a1ec704e382f1ccd4e1ffb06038241c18960917064b8355c112e0e5723b382bf42fea6566a3b3dd59c13657b678f598342410921f2b07258386c2e36177b0662825cc18aa16d30f525d59ecf4e17d336bc5959e13660a53052c822cc11060bd3053182fcaa2cf0a3b049d834ec1c96174b066587cac1b5608cb12ed5999e2e8a0c1132538d34c41a62962a533dd5e4f9b24f513633831e43fea17f515ac5b19e18020abd3abc9f3649ea20a79383382d342e1a1f0d1d6a5c19e12ce4be1070385fa43d0e774cafd3c200412920a4b0f5594874170167a78b8682b8c1472083304615ae9e2e2a1ef105b285e4c1892672704855f69e2e2a17932a535b69e129216fb0f7d837ec1c960d4b06658292c3d5609cb0455829ac2f9225db198a833c41b2216e1048487e22ad4f2379045959a9e157a09b30f6387fec122e0c9706ab82fcc17a652c1052982bf42e1a0ae32cf15d29e3d0e7f4caa53da29c121564a79a698834c66fa4a9323935a29e129216fb0f7d8392c1a961eab045582e6c3f120935067895c9e10aa17c8b393c882c3df547278fd8824c47ac55b278f91827a4c38e61d523e398c9e16ba23d53e93c200412920cbd1a6382d74582223e505ed85f6c82ea0e4b06a587aac13b60a3b0bbd82fec3f96086b056d87b6c3df64c270b7896e1c46660a830b4187a0ce38a24d52bc283904a70a39550be45309e10021eb305c09009c12e60bdd065e82424414e167d0f7e837f4de354027865e85e8c8682167d3785837f4192a08951cf951f1e10020949065e831c414e21e712f6382d7458226347180585f6c107616ed05b28352c3e9609fd063d87eec46661f930bd190d02c38f794720a382a3afd8f1f652f8957b1e3eca09c305618bb9aed8f0cbd2c6387cf45ece0bdd0bbd87dec1c960d4b0f958396c1bb6167b22c985e241aca44c70f8e87a0cac2544c7865e85a0c13a558c78f5982f6c3fb60e4b0ba58296c13b6177b0655825cc2f120bdd058e8829cac254747b5ea9f7541c96083b0bbd87d2c3f766c34b1a3c5b6c3db60e4b06a585dec2fb62f66baa3c7d9418925f131cd987caaf28f7e473f265651e12ca09a4b4a3c25244d1617c8b8a3c5d742f264d54b0a3cf914fe9941478ba291692fc8f34c711f29b21cf50e764790ca89e9c17b617db07258352c18561eab0b358276c2d76177b05fd821ac18b61edb055d87becc88f5d87040082524197a1eb30be487d7419e2738704b982f74b70e2333133382a0c414e1f1538e283884cdc55b87865e837f413fa09ecb9c3c7acc192a6f0b3bc29078446655d878400832f42fba0a09105388ccc3dfa0dfd25ec9ba1c60ce0a5524aa835a42eba09d127a489992dd0f1eb3067185a2c11160d69104382f42f50f27c111ea8fc9c2eba209522aa54a1e1b36085b07258332c18763494b643d05d443294c87853382d9c3ff60b070bfd99532f10f09490f598379417ca17e50ff2820542e6e0c0f0f678373c14be09df06ef82f7c3f660bed21fd82314da0e0bad0bd69c6643ebe0b5f0f7291692da0f1ee522838330c3e466bbb05af5141e13d20e3d280382a34d776380b051d8392c1b360935283d82184102234971e078359416ca17fb050387a7c1a3e1ffb07038229c1b4e1fe7042b8291c2eae0d9d1f228ca241ca64851045982fc43d2a7c710fda5401e16be0c113e0987a7c1aca093506cd85e6c1c96174b0b8d8372c195658c9068490e4c3f12) (ReplayFast.packedGroup 6 0xc0f052f8c6ccc41e0d9aa28fde0745ff1791f8400832f41b020c19050c8246413ae1f770f67822041b7a1fbd04f485d94c6de0cc30b989b15ca50e34c7199d82524432a634705ed85f6c3fb60e4b06a585d2c3d56169b052d87d6c13b60a7b0bbd82fec3f96086b064d82b6c18f61efb0575822e4dbde17c924ab82824cdae1ef121f78274cac265784a1f7c7acc1b6609551a395b7be12920b49069487d7419e2300b1df987fc4159e41ef3677828bc2cda706ea0f7c35243d6609730bf9832549ae2093539eb835542f46092f0686823341b9a090b05368d33c3d260ddd28275b3be12921eb306d982f7481de0935058a822a43f262d8f060e8262c2fc63bf8a077c7acc3daa168b0be29724c1c261f9304e6827b28edf09490f59824d43f8a17c50bc9837c4e025636fb138832e286df79111c209b6babadf1f2b06558392c2e960a3b0bbd85eec4049796f86d682eb43f5a5e6f06db85edcc2df6daf1c2087d14f2215e6f84a487accbb1e4c6f05f285f94181e1ecf052f827a42eca09352937c366c2f360e4b0ba5828ec5ff278d6a637c35e4e0de646eaa37dd58cd5a9646fbc3787a3cd0dd786fb6d782a3cd0df09e90bb2981bae0df0a2f36d7824bac0df532f31d79bebc127e77aeb7d7db6bc147e77afa18e93364f71e2ff93c6b85d2c89b2099b047d827ecfe5d63afbed7824fc8b5d7dafb6d7828fc8b5d6dafa11782d141a627911383397aba8b5f431d266c9ee3c89b22ff93c6b85d2c1536179b047d9e2babd5f1f513cb89b3641b625fc32ef882a1c2d0e09870ffd8301c120e0d870ba385b9c1c2e0d57056b8331c19ce0cd70fd38ca24919d78af849a82524de1e17c9219185f743de2472d3f445fcbe12920cbd0f5987b54ce1e0855062a85f2412e60cf120a19bc2cc3c21eb8a997c281412920cbd0f59934bc127e792ea697c2524197a1eb32117828fcf25f431d3dc78bfe4f1ae44d93d6785d2c3daa0a55072a820ac18d6099b047d827ec2f920973201b833c4de1616a90b3e8c26c10a1422f86a4826cc3e8a1f513c889f364e0ce59592fe189c84bbe20979054385a1c130e1ffb06038241c1b0e17470f5385b9c1c2e0d57056b8331c1c4e0ce70fd38ca24d39e0d3506ca82e542d2a092905f99f98c12620c3d067487c24dac62d6ab4e7c30041a9209b30fda9ab54f1c651a30fe49438c12b216d5062082e2c2f1669d6bd67c252489b27b8f17fc9e35c2e96082b0715831ac13d60c1b054d85e6c11f6498f0b3c824d4ca1e0c953f875233e1366674f069a8335416aa78e305f99f98c3dba0c5304b185c2ace9f0d4904d987ed41b2a0b950b4a824a417e67e63061e87b8c17a61f8ab6a7de35c2e960e2b06d5825ac1536179b2ca7d513c3daa5e4ea4a7c25241c560dab04b582f4475c617c8af27c25243d664cd93dc79e35c2e960dab06358266c137608fb33878342410aa0c550be4825cc662a0b2934479df5aa89f0949049a822543e2a17c913319423a909f29e117fc5c13e2eca679ca827dbe3c7c8a738f049499cc4150d6f8f84d98211c128e1ffb05838215cd71d7b8f869d9e7b4a2cd6b8f846b8ca24ad4d738f9f229cc3aa71f0e4b06a587b6c840a710eaec7ce104122e0b170b8b87fec1c0e0b0705438291c1a0e54b6a4c7c200412921eb30b3c98a3c126a0a55072a85f2412e608f1056e9cf5c2d520aab042887d2c2ec21741393e58a3e12921eb30b8a82c5412e617c9127187f743f52431d0f7893174d11f66d73d9e8a452e11f085539a15423e1412608fa487835a2811f174104285fc3e2f9217dd23965bc3e12921eb30554832548dad670f84a487acc806e0b3d0f45825a41aa9730f84a4835243daa4037052a85f241a520cf104949443c2d51650f84a487acc12e60a9505a49245a921f5535262e5c43e13b6652ca887c24c495b1610f84a487acc2f3a1f9d043b8363c165e0b3f04ff82dbc148a176504f49283e906e0b3d18fc8bfe2c41f0e4b3aaa5083e3e721ee50f91992dc828e4bf6ba07c200477ca305f06588f57c1aca73892263834742e3a1f2104c482e043e820aecb7fbdc15c108a0aeebbfbc2004197a5b27053a8343c160272b710ca52fde2e8a537706d690bdcebee09e9297b98bdc14da17b6bafbc32f43d66087d063e85c4c3e2608930539859cc12ee0c4f0f5e82ef416fe094904f492f441846173b0f9d8392c2e961eab0fed92c44fcd952f7853687dfac5ef788739db50bde108a0e45071a837543faa0c35053682bfc3efe48f70bdb824bccced48f7869b87b3c14be1f5f3e0982bbc3d3e2fb30f6387fec3e4e1ec505ae83424601617710f7899d5c1a3d537784a4955dc17920d37382b82114807260770577555debf6e1f7f04f482bfc9cee173120bb941dc108a40393b3b505dea0ee084506ea830d4aced4e7785d6859faecef60770ba7559de2f6e66778b3f8200416ba2c1105ed85f6c3fb60e4b06a585d2c3d56166b0fad82b6c1b960cab22c99c1dcb52208cd23db95edc2dc17077acab87bbaa0ef17b739db581de44ce2fb31c70952dabf6f0d49201c9c164faae7a92abdbc390413ea0bcca3dbc24249aae300b0bee833c4d28d73b78400832f4ab6e5db7053a9145abb6f08012adb9145c16027ab6aadbc7ddc145e0bad315a8f68ab36f0bdb0bed87f6c1c960d4b0ba5830ac3d561feb0b8d87d6c2d76177b0fe582c6ca4ad7ab7a28b828fc175a2c11395bce9cc10020cbd228b831d43cea0d0f0640914b4b40954b79f2293d32c96f0d4904d982e7414ba095d063b82e3c2e5e16df0b9f82ffc185209e9269b87e14108a0c4507228207c44ce2fb30f6387fec2dce08ff0536834c46d861f0d0556534deb26e75379ee388f94fc9a683731939d91ab26f0dad05d6823fc12fe08c5201c9c164990e3d631419836c4156a0a31251b85c347f6a3411073198e92946f0c01055e82d343fea7ce7062085fec100e1ffb060387b1c3dce0c7905a1832b2b06f64473f265a0de1c8a6c86a41bc27a4f1ae2af9059e580de1a6273a2a01bc2524d026)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4f0f5e82ef4856291410b449c5342eca6d90c8a0c28cd9c820c230b9d87cec11760e4b0ba587d2c14961eab362a7390682ea208ec720c2004197a9a4106c08206418320a19048c82f5c3eee0cf70f67bf0033483824106078383c14be16df6920ac906e0ae086ee920d49e41476e24187258366c2eca31b2c120c20041292984104c0821c418e21ed7047b8283c161e0b8f0fc78293c120217493aa3ae105808216f6dc20d99fc46bdd8418ba59f55330836837043a82adc2e1e1fcf04af85cfc197e90418b5fb2203c0830a3356c0681068a2eff80e020c7b95008345173dcb7fe063cde1ee56bc077e07df0209e964407be061b5a0bad0bd6824fc147e67ff041f75e0610fe7b970f3779e0610ea0b0f06afa1e0613d2fb818519a3605c701db81842b8295c3ff60e070bfd8211ce94df381bf2682314fa4e5ceac9c0c5d144325e381bf269147d860208370677859bc3ede1ef70bb7b9c035b038d8126eb831bb1b031f3961809d4db6b0334c7341b9f49cb0bde581860082af41a320b190beb82bdc179e08af4740bda043e72c301061782314fc9a0cc30fdc87b1c1b8e1ffb07038211c3d0e3e4505199f49c73720e2ec740eda05ed034dd705a76da0786022932eb40c29141c8a0dd50fea830d5750186818b369a0441699ba81f040a6a03b5030c8f724066a061002094911f288654d4be0bdb0bed96a441c960d4b0f55821ac2f921f5d067885aa47a16300af640c59bdc10233d4e640e1205190371c50ff1b120479aa0c117240c21fc14fe9880e240c2a34d7758481867787dbc3dee176f4840662063f7ec880f440c2a3410466bbae440c2004197ae301298fa4203a103c5010f59642074102e08185469455b410397010522830d43cde0a33438082184e38a333b11f28976cb52217ab1c8a88b6b2e030a337380ecc050e024dd70f3761c06a1be0e650f5a826d41b6a0b35045a85b9413ca0ce526bf6cc0610c27537228f999c3c6031f395080a0c0386030a8d368b60c0614661ee54e8082a34efed9d018400832f43d667b97063a829d42cea1e75058083204107ec501f0809ef1412b60b5b072585d2c2ef61fdb0bdd87cf4117a0d13048982a2c7aa9e10186619c4b342031f850422830d414661ee54300a98051c02aa016700fd8041bdd8e018f77bd806da2259a5382c9cdad8c028400d300c2a34841dc601a9f5835230c030861105d9c71418221fe330f6820fb540335573bad7280610020cbd06c08206418320a19048c82f5c3eee0cf77e00c273c2f9e172f0657bb0063d5e5bff06a7b100410c227e71ee39c714b36ec000d200c8acc7931c4018f72a200308030be3071e85ec43d62355304a8879b47c665baac400c9f9c7b8e08c52cdb8f68c125e79b5051770006cf2a22dac000d083c105d7fff86d682eb42f5a092f0517820bccfff0c11308887b9488ad5bff8f9c82914cefe17ad0497820bcd9fe08611ef98201c140e176506038381cb7f21f470523823ac15d616eb1f228392c2e961f4b0f5587f6c155608490ff8825241a920d09050482b3c2f920d2915cf824a4167a09310baa990c2d9ff0a3327cf839942dca0ce5046782b3cfdce1f2b0455832ac1c960d4b0ba587aac2ef64957058d85e6c162a476eb3bfd91b42eca082f31b787f0cc6fe086121fc96fe2c6ff4f9f0b7283394119e5d570567535fe12921eb320bf9a9fc2f3a1f9d043b8363c167e09ff05b782914941d417f869b8303c14be0ddf043782914a4de31b2b33fd75bcf13e1f2b24279324ad4ff0801065e961fc18ea0a750f3a822dc1a1e0b01064082c7c133e7ee7223fc7caca71e08aaac3fde6fc1c8a1fad36df97efc189e08ef0470929e2bf7f080104a487accb72a0c710538824042e9216f722c98c02c11c21f2b2eb78ab2c1c967fed3c4f5b6fe3fae6613049b8238416560d0914325e6fea27e0a45065e87accdd7e17130f898224c12ee0c4f36cf5bafece7e493f071b824dcfdce1f2b065582aac1c96174b0fa5828ec2ef61fdb0b758bfe45ece0dad05d699d342f6e0db71b809e444bf861f51054385a1c70821ffb060382c9c198e0e27301b825e4a345673f8400825243d660c710538859c43ce20bf722c987fdc3e5608ab07258352c13b6177b058d89acc12e60bdd0b6985c72927f7b8f17fc9da8aa27f08010feb85bdc11de17af0fd783424cbbe7ee70f95822ac1956333b07258352c2e960dad05d6830ac3d56166b0b8d85dec10d60c5b0f6d87bec2f361fdb06b7825bce0ce79111b8097f0c7082168706038331c1c4e1f5128d1825e4140a53df2bb185f44d8be0bd0a9efc7acc3daa0855062a900dc8f760973378585e4cef0965df8422831141baa1fd534efc200412921ef13f7387cac11560cab199d8392c1a96174b05d68204c3d56166b0b8d85dec3f96086b0fed9d37c2f9217dd06b49338c2e42494eba6fc20043d661f5d0b5482cf410a20bdd07209ae9c12e550df84009843c9f3e0a6f06a787f5c2dee086f0477827a4c4be333b11f295a2cd06e27a731a38865417b617db07258352c18561eab0b358276c2d76177b05fd821ac18b60abb0f7d9c97c1baa1fd5061a8976cd4be47bb0fae833c42d5266d707208983ad4bf17dd05049a17ae4bf7e4d3193960dac4bf0dad05d6835bcc2de096eb62fc5c8499c54c5f84008274412420d6906428885c1ad5585f91f29d91ad0bf0bdb0fed96a441c96174b0b358372c19567857336b53e7e197a1eb3052291a7c10fa0c7d0b8987c4c1126167304bb8313cfb3d439fa26c9d67afb3f09e90bb29b67e89b2719f3acfc5f745ae609db06ed8392c1a961f2b04a591162e33f31c1067887d742dda16db0f6d8392c1a960a4b04559d75acd3f4cd9160851a7ef2de0d793c8f827a4100209490bb29b47cfe3e09810638829c43ce2300b05ae85d74ed8e4746bc4fc238446be08ab06558352c2e961fcb059594532fe3f0801358f85a044f4e2ff90fa2987541b6e166d21b785edad63f0801065e9375ca63f0c75053a879d416020c8139965b47e1a6e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xac11064777c47ae221737072f82f7c10dea91105afadc462f5a89a0eb88fab05b6220bd70be785cbc3d5e0d4f3fffa1983b623eac14988821d4116e0ab70b9f85afc14deef815b3064c4618020d497560be44410820e110f88822443dae1777041b828dc3dca85110608b5a041b5a0db105438f18464658511d608826dbf2238911065b835dc3faec9115488fab05fb41c911c60887adb1223d1117888c2185f641b11186849a77ba223eac10519ab8443dca53e10b7b833bc2cdeee610bd6a1c043cddae11855e826cd74220cfd05798293c19dec6115608829fb8c231f236b4082eb4c7e9ba11860082af50422097506ba82c3c117e166f610887c8d0d020e3f05d6b5a038423ac11061f60847d582cc1105c785dbd4c02d1615608c5eb5ad01cc11fa08a5043182317ad4a507d047d5820a8d53009437b2823a4112e8b879bb4823eac12e8bb380308231f390522a204370232ff90bb29ee3b30230c01756087d452bc1c8118b6e990231023b011697087adb6023e0116008b4b84111de011861f85eb5cf01c0118600bab04c8da176504db829fc3f7e175f0519bb9842e620dad05d682efc1b7eeae10fa887d14f9b292e1218e93364f71e78d70ba5820ac1b560c6b04f58306c1536099b0bcd823ec13f6d1e10f8f85a550bc217e91f229ee74108e1ffb0543a57861b620d310518915c48bad85e1f56089c84150e09870ffd8241c1aae1fa7194487ed42f2a78aee8f0fab04138a498f12e1837bcfe5e0db13cb8824d4150e168704c3824543ff60c0704838211c3f8e0d5705a38331c19ae1fa71f228ca24a8de1fb4f570e4b84863a679d36a762b862ebe17ad23cbb1983a5c317ad744064b86f71e2ff8f170d9e74b29da2e184eb87b3d940182e18600835243e72dd610438825c416e20a29071485b5c19ee0e0f0bc7828cddcc20dad05d685eb4131e168f06479f044118a096d055e826cdd5821f5133ab90635b6c2174d10c085c3452a60afd3fab8245c162e17b5055a87fec1c0e0a2705cb8215c104e16b304bc8354c1a161ff8edb0c2af5d5820a6706b382d9c3ff6090705838245c1aae0e570be38ca2418f29381199982acbbac3a96106f282cdc141e09cf04af87b7c1466c6617560836b4175a17ad056f8237c2ebe1f2304629321cbbada961f560828cd4c02d16158b0c5eb59341d161f56087efd00021eb70bdf82d7c107e08c53dcb821159c01ee61c730ad9858cc2e660c730f268412bec660db30c21d43f9e095f5bd079987f4c2d68172c071987ad02ad80c330c275d9401fa61840082525d582b8610b4083844122216d7065b831dc1aee0e010b8087add78c20a457ed087f5b78c3eac1663087f5c182241575300731863e7217657560828cd0e020861163287cf4117a175d05ee9c38370c3080104a4b1e843e720a4573c0ade85ef420a710f3885d948b261f2b06558392c2e9609db051d85aec2ef61fdb0bdd8bfe4e3d9f7a18519b8e036f43eac1055b8343c2e1e173f482071e87d5828ba1043a82adc1a1e170f0b9f85afdc6020a6ec5d0fab05bb42d681043887b5c161e0a4f0b7b8223dfb430c110519a9803bb43e78174d0ad6843dae0837051983045e701b5a1f560a6685f342087105c78293c3dca5b26fcd0df9341466b580ecd0d9d5c2fed99a18b7ba1203d34309b70447b6a0393430a8d44d0f92853d42fea14a50829bc1a9e16f70feb821bdc101fea1840c8373c3f9ec300cf50c2915ad42081906eb823dc1b9e1fcf26eb75a8610020cbd7560a8a8410ea0c75053a859d43cea0a7d045b82adc1a1e170f052f85cfc2d7e0b010640b420345430801065ebab05d1020c19050c8246413ae0bd70fbb833dc3d9e17cf6a50c5cbdd80194a18f9cb1283c9430b2f059fb5f038943eac10462a7c841a6e173706078383c3d9e0a5f072f85b7c17be6ff73c43b1204140a1ee5061a91e553a4259a5148467c8610028f21054085a0586018f21f560b280586020875055b8343c2e1e173f0b5fb7e03f643e3c1054685eb5c6429d21040c8375c11ee0dcf0fe787cbc135ed680f190c3794166e0a0f04e78257c3dbe17df6b40674870f821ee105f0bc485aa421ebf05ffa0483aa43b921043a832dc161e17cf072f87cfdd901b921c09082e7418ee0b8f0b9785b7c2e7ecc80f890c38443dae0bd70b9b82adc14ee0b776b4060487ff82f621043885b5c19ee0e0f0b8785e3c1c9ecc80fb10c3004188217fb05038341c3ff60e07058382a1c3d8e0a2706d38291c2eae17171f22a3f04197aa221043e825dd2f81a221f56087b9448e63289721087b3c14be0aef624093f6470160d1f051d8392c3e566156f210c200560420a810b40b1204701616c306e1828ec1c960bdb0f9e9fdacd2a9b0218400bab059402e30104c09164c763ec480ffe0c2c4c1aee0a4f0f5782f7c2d7e0dff464063f06165e0b3f04ffb5f0650aec480cbe0c313c143e44ed144b82bfb0f83eac10b37829bc1a9e0cef0b7b87f5c16de0837047787bdc2ede086f484078f06bb32f1c10b37829bc1a9e0b4f063785bdc3fae0b6f0f3782ebc106e1ef70bb7821bc7be617fb050387fec1c0e0a8705238f91599020bad06b78a25c12ddf1c186008304467aa1ee105f08f35452661eb70bdf85d7c136e0b5f0fdf8223c105e0c410bfd8281c3ff60e0705438291c7c8ada8105d68970c177e346b06df7ab06157a09b30fbe823f411460ca3055185a8c3de609f30b3b879dc3f1e084f06578277c197e1eff0fff8af150f020e356b407530611c20ce16c60b23041c9e1ebf063fa980411ddd8c1843882c3c111ea6010b7b72307e1820e5f7dc07c307de820e0f04a485a24e29a3be5052582d2c1c96174b05ed836ac6c29ef41e7a085b7d6481cf41c24087b94841e1fbf402075d0612921eb346a085e743f3a085d0f39821dc1b1e0b2f059f827fc18e62dc105ed85f6c3fb6083b07258352c2e961f4b05258276c14f61edb065585cac1466740ec6a0c25252a8209c904bb94bcb2a830cbd0f59a390410fa0c7d0b898224c2ce6) (ReplayFast.packedGroup 6 0x7579123998b44f0da08611a4b87b8496aa17fb04038281c3ff60c0707038351c144e0da70ff387d1c148e08270bab8f9146512b5f10729921442ea2c810daf8c38f5d5820d9d5f28883e42f321695356a7e7c61466176558b0abf44157a09b370f8a84c419260a93067787c8c5385e1f1f560af1c5e822a0410bf08f7cc13c244e10bfd8201c140e0d07383887fec180e0e07058382534149a0c4d05438231c144e0da70f8b85b1c152e0a47041385d5c2e2e32896ad878bc613d20abd04d9828cc2d12de310546a82c576e209b505da8f91542620847052382c4c19260a93052787abc17be16bf06ff87fec1c0e29c305438289c140e0cc30f918f7cc19de78d70ba590c7489b2082b0715831ac12d609eb060d82a6c2f3608fb717087d4530220db10b4f834c4931e0e1eddb8c32f43d668371043e831f4162617130f898224c14e616730627aa444db3e08eec1b8c2004197aeac15d38831d414ea1e75053e8343c14be0b3f0b5f82c041902df8155c8bab0410c217e11ef9827842ff6080705038341c3ff60c07070382c1c150e08c705138369c3e2e16c7054b8291c104e17570b8b8ca247082867153388267deb62a400d338c342488fe0848c338c7ad42dcae730dd38c2004197aeac1413883064143209190fbb87b3c165e1eaf51709fffcb7fe0d4ec138f66c51f62bc71860082af413660be375608324c15260b7d0479833bc3dca08c50f9183044bf8627212c0bb6e04e0ce0a870b43831e411661ffb060385ad42dce0997071387d446dea0a310bd087f64169a097906f19b5f43ff18fb1d488b9ec43d6a16e52fe1a42c3cf63eac17a0885f847be609e10bfd8201c140e0d070ffd8301c1c0e0b0705438231c144e0da70f8b85b1c152e0a47041385d5c2e2e32891c20bd6c4e0e2efd0fad8c2934189ad5b186a4bab043e8a1f511a35bd2c4126250e30494766c63e721f4504a487accbf8691b10bce87e741b1e4a0ec8d8c2af4136688b120bfa6cc4192616930527a4b84f1ae174b218e9336489b2082b0715831ac12d60a9b0bcd823edc5c2a2b10b438301c194eacb10bb082145c8a243230bb887bc4a726169ed158c9c8468d608610bf08278412628c51069490fc359638c5104dcb1145c8a1f4b1855e826cdd582c8b10fa885a54562e28970fda8b66c15fa0d3905c58362c1185c8b1f5609d763116316e520bfa42c4149e9430c858fab054e628700d058c2005d5820a8106bbaa44542621f452fe1a6cc41b6a0b35045a85b9419ca4d7f7398fab054e6317e11ef9827842ff61ffb05439ba8b3663eac17a0885f847be609e10bfd8201c140e0d070ffd8301c1c0e0b0705438231c144e0da70f8b85b1c152e17570b8b8ca247082a53138389d7634a630abd04d9bab04189a0a4d0fa89d764512e1695158b87ed45b360afd05c58362c3eaa6d54d098c26d42fd20be97a0885f849985de31d118826d4176a3e455b18825dd62c21eb6db18c32f5d5829a310bd6ac5848562087d05898313cda227c6ccd18c5efc18fe0b5f04178223c107e0a7f7fc0a10443e72a430d118e10c562c217bf0f5b82d7c105e088f773085eb4107e0a7f7fc087ce5c8629431c9709de8bc86384115218c2184bcdace50c218c32f41c7aeac1043e82c4c12ee0c4f063f9e1b4f8da0cc30f7282314534e08611a4b8f97c2ff61ffb0ff3825b4f131efd18fa29d7635fa30a7f6bc073f4618020abd043a825d41aea0b75065b82c3c2f9e0e5f0f9f87afc137e09e94b48bee05c0220dad05d6834fc1c7e83d10bb2bf7442cddc3d18fe1b2e4307a3edd17ee8c30443e4608c5383382d33dba3166f4970825243d66f2d10f4e9e35c2e96431d3e2c9336489b20e2b04b582a6c2f3608fb4b6887fec108e16e7676882cf43eba175d201b85f2486460973049a828243de243ef304e9823b9da30d4906ee85f74155a7fcd27dd65b463d660e3d04738305d7ea20d5d059e85f7417ba4fbb04b9834a42fe609dcf968c25b4f71e431d3e2c93364f1ae174b06d582a6c2f3609bb047dae344108e0c470ffd8301c14ce08e70f738826dc2a20ddd059e835757ea1b8d186a48f914ef468b516fa8824a42f52093127dd87d74167a0ddd055685b9c3ff608e75fa8c7d441c59df51f56085d441c5a08e7067382b9c3ff60c07058387f1c1aae0ba707338349c6512209b0430826e411321f4506ca9ab5316a309490f5983574167a0ddd42a8834a42f921fdd04b4831a412e60935044a85c543e8a7811043087ae413720849692887cac7516da50c2a8c352413660e3d0494824c4155a16e70ffd8239c182e09dd058587d441259e1518556832b415620b632b71824b37ca3083d04988222484e1ee5185d6ab94725c2ce51bc6b85d2c10560dab063582a6c1336179b0fed826ec2f7608fb65287694610020cbd066c82b649fadca51bdc790c743d72fc5104dc74946197a1eb3054a90fbc14166fd73c2c7f14708a28c513787b9144126ac451382799c3b18a309490be4828242fba5fd7262e7914619e26f0f185271146811e0800c228c32f43d66b0513db3823643db20db30671859f410060a12d828c2004a4fa54f10475833ac15d616eb07258352c2e961f4b052587bac2e36177b0bf585e6c15564b6339a19c23c1812093505c482bc41b8a0b810b6c82a935723eac1438072e46100278d73d6b9275cd1ae174b0624821243d7209b9047d8230411425cd705c07b64618020abd040c8346416320dd70beb823dc15ee0dcf0fe7822bd33220b4f5c08957733323b691054687b941a922933046282ee43d8e0dc70ffd8381c108e1e871f22b96041b5a0bad0bd8834bc1c5e09313ba6824a36d230c2f0bd6b0c032d230c01055e87e14108a0c450522839141baa1fd5061ab924410320d19058c85c641bae17d7047b82bdc1b9e1fcf045782d3c3e9e49936648adc44185dcc91854683044177209b5733082eb4d5d5e491860083525be22087104b8835c416e216d7067b8383c2e1e1ef706fbafc4418221ee50f9197d5cceae080f588885fdb7e23))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb969f8d483794166e0a0f04e78257c3dbe17df04f4a2b851cd21fad40b4ae9a418dd8169f8d483794166e0a0f04e78257c3dbe17df7d34639a7e3520de5059b8283c139e095f0f6f85f7d64d2e040fd34c28cd1b01ba69f8d483794166e0a0f04e78257c3dbe17df26eb6c9a7e3520dad05d682b7c11bebfa9063785d95e3520de5059b8283c139e095f0f6f85f7d68d37b8f218e933645ff278d70ba5820ac1c560dab0635825ac1536179b047d825243d66f1a906f282cdc141e09cf04af87b7c2fbecb08dfd4c231418221f23060083524157a09b37560bc6a4182a0e150f9b8243c179e0d5f0fef87dcc69a61f5114199321c874a2dd306fc836c42f6a1f990bcc828c468220c410b8685fec169a1ffb05fa82e5c10ae6ce706a985d0c1165d5a98600835241366f1a9050a838543e6e090f05e78357c2ff60b27062087f6491c1f1a9d0d487cbc135eea0904f4bb64343530c0106a4b68a410820e110f888224419221ed705eb85cdc156e0a7705bb85dddd412173169548218515520c11041b827a42ecac3d17728bb983155309b70bd6827a51341d2a98519a8aa413d2ee60d154fab041b5a0bad0bd687edc176e09b704f4b92a4708209170ffd82a1c13620bb506d8792a6197aad29041b85d958e52a129266c90c74f71e2ff93c6b85d2c10560e2b06d5831ac12d60a9b0bcd823edc5c2acb1148a85d841cc2094b04288352dc8a20e5b06ed8aa048a5a1f83068671ca699b2431d3dc78bfe4f1ae174b0415838ac1b560c6b04b582a6c2f3608fb7170ab2c42ec2085172288aa04864617dd06b69283b5a530abd7560823143dca0db1054385a1c3d0e31010ffd8301c1c0e16e7048b8339c1b8e0c79689482bf42e1a0b430b56744a6157a17f50b81824b342530837266c90c74f71e2ff93c6b85d2c10560e2b06d5831ac12d60a9b0bcd823ec873ee2e11540ab2c5c8a217610428768a744520cb70f8785f3c1cbe1f3f045f87afdd412e7810fd6b3f4344530cbd0f59bab05ef92087d063e82c4c2e2608930539859cc12ee0c4f072782ffd4052982906f487eb5ae8208610519b5303305309e9057fa282416fe0bad6814aa4446515d029847785d94cd3e08eed014fab043f0a08450522838d4186a0a1f0477aa445e2221ee57b007df27f7920a45071aba82562c2178f06ffb70242f7dfbc9d684836b4175a17ad0fd6b0f256792bd0904f4a8f23679316d7063b85edde4120db6d1e4c28cdfb91c3c9867b85cbdb411fdc9860083524157a09b37560b722410e2097106b882dc41c520e0f0b878253c191e168f04c7a0a243e723cd5046287c8c3dca096d4170a6b241aca0b65040785fdcc9ce9289063c828e415fa0917068b82c5c3ff60c0707038229c2d4e17571944aeb247f760bf30b998aa2b75930995062985c933593934959a4a0b242ef608fb057d8392c2e960ccb0f9582d2c2f5625dac164e73241bee5f577d448203b39930abd0f59826cdd582e0c94fc485fdd2512d0c904079939c18f20a39057e8245c1a2e0b170ffd8301c1c0e08a70b5385d5daf11d0c98fca8daccf6cde0c9b3ab85fdc3de20c490f95822ac1c960d4b0bb587bac3fd60e1b05fd82c6c2cf2a7495d448203b4e931eb30452a1124158a0935135982c54782a097304718262c19a65e12d9a4c366c9522179ac9a4c20041292c589045297d5c1beef14906cd82e6c2f36085b07258352c2e960ccb0f55859ac2ef6086b06e5832ac1876b589336b82824121217c9357383905c8a1f14984a499d5c2fee1ef14b2485dec15f68b8907258332c2f961f2b0fd585eaccdae0a090be487d74162a73d6cb24c2524197a1eb34fc4a1124126a0b150b8a825cc4cc608e36e2485f24141266d7262f87cac1c96176b05fd894ec1316084306ec771263d5609ab05d58392c1a961f4b0f95828ac10360deb336b859e414124916c224c7acc1366eac10bca8395412e617f31c3d87fec150e1ec7051382e5c10ae7f5749c085ed4156a213b06a995a9b3f131eb3068a824d41caa0a5504b99b69ce28dd789ddc4824d42f2a0e550632825cc17a66c92ddc4c7acc1366eac1048a822546a2e1724c5c4c25242ef61f7b057d8392c1a960ccb0f6587cac3f561e6b0bd5ad624cdae0a09048485f2487ae16e0dac4c252419e217c90bee82954f0adc589840082524101e0d096f44bea242ef61f7b047d82bec1c960d4b0ba58332c3e5666e70f8d8246c2f567ee72f7377a2612920d9b0bcd8392c2e961eab0b358372c19563bf3067885f242fba08553c2b7ea27b342ba898f59bab043ea2418d06fb87e54126a171504b985b4cdfcd928985298296414f23cb30f9260a2612921eb37b8487bdbb913ff096244a52256912f2090b9f85ffd4911b4898b7f824fd491194898bbf828fd4913a9115c44712262dbe0cdf790487d7b7113c0890430a422511120a8f450487a3b1113b0895044825bb61138a095044835bb21130b8f0bb7a82262ecaae50e044eae44171e9f08ff84c7efc1b7ef20905df67c2612921eb35488aae442edef7098bb2a4b8499b2431d3c6b913642e96082b0715831ac12d60a9b0bcd823ed9613e2e1565885d8410a2e451219185f243de217dd21f788d54941dbd0985ce85e3c3efef2090f3f6b42613d2b1616f04a642410ee0d8f0bc782cfc1bfe17bf16e0aa4443fb6d84105b7664261292c90904e4be98392130a336304a44241a1e0a5f773064427f4c20c0f05ef82d7d5222086f71209d553bc130801065ebab041b020c19050c8246413ae1f77067b87b3c165ed4a0e304c21c42dae0e0f0bc7bb983b4130bad0fd6aa823d4130e354b486a826145e092f4504c31b5e41316cd717883994146a9c0904ff837fd62c217bf0bb2b702752220b6ece04f50241bbe0bdf58b082d7c2ecaa911043775026197aeac17404829f4116e0d0f055f85afdbf02176505377a0272012097706bbac5843d6e1765548887f5b2013eac16ff8be7c43d5ea2e13fff85d941a9ddff1858985a25d582176506b282d9411de085f054f823155222) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xe3506ea87f54186aba8106a4826cdd582f1a9060a82f3c1abe1fdf7eb487e14108a0a45071a830d42dde0c6f7888836b4175a17ad056f8237c2ebe0d310fa8836c4150e16870f4387fec180e0e07048bb56a41c4e0dc712309ad5bfad3b9690732827a5e352cd690f72831bb9ad3f1a906f282cdc141e09cf04af87b7c2fbeba6905d687eb568d1) (ReplayFast.packedGroup 0 0x78d483794166e0a0f04e78257c3dbe17df7eb4829141c8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 3 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), (sz.lift (by decide) (m.bitC 54 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124)) (b12 : f 12 = true) (b32 : f 32 = true) (b39 : f 39 = false) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = true) (b86 : f 86 = true) (b96 : f 96 = true) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [25, 65, 78, 85, 87, 88, 97, 106, 113, 128, 145, 173, 193, 249] := by
    by_contra hno
    have : (neg 12 ||| neg 32 ||| pos 39 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| neg 72 ||| neg 86 ||| neg 96 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 25 : Nat) ||| 2 ^ 65 ||| 2 ^ 78 ||| 2 ^ 85 ||| 2 ^ 87 ||| 2 ^ 88 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 173 ||| 2 ^ 193 ||| 2 ^ 249).testBit k = false
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h78 : (2 ^ 78 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h88 : (2 ^ 88 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h173 : (2 ^ 173 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h249 : (2 ^ 249 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h25, h65, h78, h85, h87, h88, h97, h106, h113, h128, h145, h173, h193, h249]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b12 b32 b39 b42 b43 b44 b48 b53 b56 b64 b72 b86 b96 b124
