import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 5000000 in
def Valid (f : Nat → Bool) (c : Nat) : Prop :=
  ∃ k, c.testBit k ∧ f (k / 2) = (k % 2 == 0)

set_option maxHeartbeats 5000000 in
def pos (i : Nat) := 2^(2*i)
set_option maxHeartbeats 5000000 in
def neg (i : Nat) := 2^(2*i+1)

set_option maxHeartbeats 5000000 in
abbrev Assignment := Nat → Bool
set_option maxHeartbeats 5000000 in
def slot (x s : Nat) := 1+x+64*s
set_option maxHeartbeats 5000000 in
def project (x : Nat) := (x-1)%64
set_option maxHeartbeats 5000000 in
def sheet (x : Nat) := (x-1)/64
set_option maxHeartbeats 5000000 in
def near (x y : Nat) : Bool :=
  if sheet x = sheet y then adjacent (project x) (project y) else project x == project y
set_option maxHeartbeats 5000000 in
def cycleOK (xs : List Nat) := xs ≠ [] ∧ xs.Nodup ∧
    ∀ x ∈ xs, 1 ≤ x ∧ x ≤ 128 ∧ 2 ≤ (xs.filter (near x)).length
set_option maxHeartbeats 5000000 in
instance (xs) : Decidable (cycleOK xs) := by unfold cycleOK; infer_instance

set_option maxHeartbeats 5000000 in
def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

set_option maxHeartbeats 5000000 in
theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
set_option maxHeartbeats 5000000 in
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
set_option maxHeartbeats 5000000 in
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
set_option maxHeartbeats 5000000 in
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
set_option maxHeartbeats 5000000 in
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

set_option maxHeartbeats 5000000 in
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
set_option maxHeartbeats 5000000 in
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
set_option maxHeartbeats 5000000 in
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

variable {p : Path}
set_option maxHeartbeats 5000000 in
theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

set_option maxHeartbeats 5000000 in
theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

set_option maxHeartbeats 5000000 in
theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
open scoped Classical
set_option maxHeartbeats 5000000 in
noncomputable def assign (p : Path) (n : Nat) : Bool := decide (Seen p ((n-1)%64) ((n-1)/64))
set_option maxHeartbeats 5000000 in
theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


set_option maxHeartbeats 5000000 in
theorem forest (h : Good p) (xs : List Nat) (ok : cycleOK xs)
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
          apply (h.2 i j).mp
          unfold Wedge.Glued.near at edge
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
set_option maxHeartbeats 5000000 in
theorem cycleC (m : Good p) (xs : List Nat) (h : cycleOK xs) : Valid (assign p) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply forest m xs h
  intro x hx
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

end Wedge.Glued

end
section
namespace Wedge.Glued
open  Wedge
variable {p : Path} {x : Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem edge (h : Good p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem inj (h : Good p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))


open scoped Classical
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def rank (p : Path) (x : Nat) : Nat :=
  if h : ∃ i, idAt p i = x then (Classical.choose h).val else 0
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem rankAt (g : Good p) (i : Fin 52) : rank p (idAt p i) = i.val := by
  unfold rank
  have h : ∃ j, idAt p j = idAt p i := ⟨i,rfl⟩
  rw [dif_pos h]
  exact congrArg Fin.val (inj g (Classical.choose_spec h))

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
def turn (x y z : Nat) := inside x ∧ inside y ∧ inside z ∧ near y x ∧ near y z ∧ x ≠ z
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
instance (x y z) : Decidable (turn x y z) := by unfold turn; infer_instance

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem twoSteps (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    rank p x + 2 = rank p z ∨ rank p z + 2 = rank p x := by
  obtain ⟨bx,byy,bz,xy,yz,ne⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  obtain ⟨k,rfl⟩ := (hit bz).mp c
  rw [rankAt g,rankAt g]
  have sep : i ≠ k := fun e => ne (congrArg _ e)
  have u := (edge g j i).mp xy
  have v := (edge g j k).mp yz
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def phase (p : Path) (x : Nat) := decide (rank p x / 2 % 2 = 1)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem opposite (g : Good p) {x y z : Nat} (t : turn x y z)
    (a : assign p x) (b : assign p y) (c : assign p z) :
    phase p x ≠ phase p z := by
  have := twoSteps g t a b c
  unfold phase
  simp only [ne_eq,decide_eq_decide]
  omega

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
noncomputable def extended (p : Path) (start n : Nat) :=
  if n ≤ start then assign p n else phase p (n-start)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem phaseC (g : Good p) (start : Nat) (bound : 128 ≤ start) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (extended p start)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [start+x,start+z]) := by
  let f := extended p start
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f extended; rw [if_pos (Nat.le_trans bv.2 bound)]
  have ext (v : Nat) (bv : inside v) : f (start+v) = phase p v := by
    unfold inside at bv; unfold f extended
    rw [if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=start+x) (by simp) (negOk h)
        · by_cases h : f (start+x)
          · exact anyOk (x:=start+x) (by simp) (posOk h)
          · exact anyOk (x:=start+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
variable {p : Path} {x y z m i j : Nat}
def touches (x y : Nat) := inside x ∧ inside y ∧ near x y
theorem oneStep (g : Good p) (t : touches x y) (a : assign p x) (b : assign p y) :
    rank p x + 1 = rank p y ∨ rank p y + 1 = rank p x := by
  obtain ⟨bx,byy,xy⟩ := t
  obtain ⟨i,rfl⟩ := (hit bx).mp a
  obtain ⟨j,rfl⟩ := (hit byy).mp b
  rw [rankAt g,rankAt g]
  exact (edge g i j).mp xy
def consecutive (m i j : Nat) := (i+1)%m=j ∨ (j+1)%m=i
def label (p : Path) (m x i : Nat) := assign p x = true ∧ rank p x % m = i
theorem neighborLabel (g : Good p) (t : touches x y)
    (a : label p m x i) (b : label p m y j) : consecutive m i j := by
  obtain ⟨a,rfl⟩ := a
  obtain ⟨b,rfl⟩ := b
  rcases oneStep g t a b with e|e
  · left; rw [Nat.mod_add_mod,e]
  · right; rw [Nat.mod_add_mod,e]
theorem different (g : Good p) (t : turn x y z) (hm : m=3 ∨ m=5)
    (a : label p m x i) (b : assign p y) (c : label p m z i) : False := by
  have := twoSteps g t a.1 b c.1
  have u := a.2
  have v := c.2
  rcases hm with rfl|rfl <;> omega
variable (f : Assignment) (idx : Nat → Nat → Nat)
structure Labels (p : Path) (m : Nat) : Prop where
  phys : ∀ v, inside v → f v = assign p v
  spec : ∀ v, inside v → ∀ i, i < m → (f (idx v i) = true ↔ label p m v i)
theorem chooseC (h : Labels f idx p m) (hm : 0 < m) (hx : inside x) :
    Valid f (neg x ||| lits pos ((List.range m).map (idx x))) := by
  by_cases e : f x
  · rw [h.phys x hx] at e
    have l := Nat.mod_lt (rank p x) hm
    exact right (anyOk (List.mem_map.mpr ⟨_, List.mem_range.mpr l,rfl⟩)
      (posOk ((h.spec x hx _ l).mpr ⟨e,rfl⟩)))
  exact left (negOk e)
theorem adjacentC (h : Labels f idx p m) (g : Good p) (t : touches x y)
    (hi : i < m) (hj : j < m) (no : ¬consecutive m i j) :
    Valid f (neg (idx x i) ||| neg (idx y j)) := by
  by_cases e : f (idx x i)
  · exact right (negOk (fun b => no (neighborLabel g t ((h.spec x t.1 i hi).mp e)
      ((h.spec y t.2.1 j hj).mp b))))
  exact left (negOk e)
theorem differentC (h : Labels f idx p m) (g : Good p) (t : turn x y z)
    (hm : m=3 ∨ m=5) (hi : i < m) :
    Valid f (neg (idx x i) ||| (neg y ||| neg (idx z i))) := by
  by_cases a : f (idx x i)
  · apply right
    by_cases b : f y
    · rw [h.phys y t.2.1] at b
      exact right (negOk (fun c => different g t hm ((h.spec x t.1 i hi).mp a) b
        ((h.spec z t.2.2.1 i hi).mp c)))
    exact left (negOk b)
  exact left (negOk a)

end Wedge.Glued

end
section
namespace Wedge.Glued
open Wedge
open scoped Classical
variable {p : Path} {f : Assignment} {n : Nat}
def ind (n x i : Nat) := n + 128*i + x
noncomputable def fill (p : Path) (m n : Nat) (u : Nat) : Bool :=
  decide (label p m ((u-n-1)%128+1) ((u-n-1)/128))
noncomputable def extend (p : Path) (f : Assignment) (n u : Nat) :=
  if u ≤ n then f u else if u ≤ n+384 then fill p 3 n u else fill p 5 (n+384) u
theorem atInd (p : Path) (m n x i : Nat) (h : inside x) :
    fill p m n (ind n x i) = true ↔ label p m x i := by
  unfold inside at h
  unfold fill ind
  rw [decide_eq_true_eq,show (n+128*i+x-n-1)%128+1=x by omega,
      show (n+128*i+x-n-1)/128=i by omega]
theorem extendLabels (b : 128 ≤ n) (a : ∀ x, inside x → f x = assign p x) :
    (∀ u, u ≤ n → extend p f n u = f u) ∧
    Labels (extend p f n) (ind n) p 3 ∧ Labels (extend p f n) (ind (n+384)) p 5 := by
  have unchanged (u) (h : u ≤ n) : extend p f n u = f u := by simp [extend,h]
  have phys (v) (h : inside v) := (unchanged v (Nat.le_trans h.2 b)).trans (a v h)
  refine ⟨unchanged,⟨phys,?_⟩,⟨phys,?_⟩⟩
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_pos (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv
  · intro v hv i hi
    unfold extend
    rw [if_neg (by unfold inside at hv; unfold ind; omega),if_neg (by unfold inside at hv; unfold ind; omega)]
    exact atInd _ _ _ _ _ hv

end Wedge.Glued

end
section
namespace Wedge
open Wedge

set_option maxHeartbeats 2000000 in
theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

set_option maxHeartbeats 2000000 in
theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (near s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (near s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (near s)
  have b := (oddBudget h hk).2
  omega

end Wedge

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
def mult (s : List Nat) (x : Nat) := s.countP (fun y => adjacent y x)
set_option maxHeartbeats 3000000 in
def demand (s l : List Nat) := ((l.map (mult s)).sum)
set_option maxHeartbeats 3000000 in
def outside (s : List Nat) (x : Nat) := decide (mult s x = 0)
set_option maxHeartbeats 3000000 in
def extra (s l : List Nat) := (l.map fun x => mult s x - 1).sum
set_option maxHeartbeats 3000000 in
def pool (s l : List Nat) := l.countP fun x => decide (0 < mult s x)
set_option maxHeartbeats 3000000 in
def side (b : Bool) := cube.filter (shade b)
set_option maxHeartbeats 3000000 in
def losses (s w : List Nat) (b : Bool) :=
  ((side b).filter fun x => !w.contains x).countP (outside s) +
  extra s ((side b).filter w.contains)
set_option maxHeartbeats 3000000 in
theorem debit (s w l : List Nat) :
    pool s l + ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.filter fun x => !w.contains x).length + demand s (l.filter w.contains) := by
  induction l with
  | nil => simp [pool,extra,demand]
  | cons x l ih =>
    cases hx : w.contains x <;> by_cases hz : mult s x = 0 <;>
      simp only [pool,extra,demand,List.countP_cons,List.filter_cons,List.map_cons,List.sum_cons,
        hx,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons,
        outside,decide_eq_true_eq] at * <;> (repeat' split) <;> omega
set_option maxHeartbeats 3000000 in
theorem countMore (x : Nat) (s l : List Nat) :
    demand (x::s) l = l.countP (adjacent x) + demand s l := by
  induction l with
  | nil => simp [demand]
  | cons z l ih =>
    simp only [demand,List.map_cons,List.sum_cons,List.countP_cons,mult] at *
    split <;> omega
variable {p : Path} {k : Nat} {w d : List Nat}
set_option maxHeartbeats 3000000 in
theorem paid (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    demand s ((side b).filter w.contains) ≤ 2*s.length := by
  induction s with
  | nil =>
    have zero (l : List Nat) : demand [] l = 0 := by
      induction l <;> simp_all only [demand,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
        mult,List.countP_nil,Nat.zero_add]
    rw [zero]; simp
  | cons x s ih =>
    have nd : (side b).Nodup := List.nodup_range.sublist List.filter_sublist
    have one : ((side b).filter w.contains).countP (adjacent x) ≤ w.countP (adjacent x) := by
      simp only [List.countP_eq_length_filter]
      apply List.Nodup.length_le_of_subset ((nd.sublist List.filter_sublist).sublist List.filter_sublist)
      intro z hz
      simp only [List.mem_filter,List.contains_iff_mem] at hz ⊢
      exact ⟨hz.1.2,hz.2⟩
    have := h.degree x (sub (by simp))
    have := ih (fun _ hz => sub (List.mem_cons_of_mem _ hz))
    rw [countMore,List.length_cons]
    omega
set_option maxHeartbeats 3000000 in
theorem cut (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) (b : Bool) :
    pool s (side b) + losses s w b ≤ cap k + 2*s.length := by
  have a := (h.capacity.2 b).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side b).filter fun x => !w.contains x).length ≤ cap k := by
    simpa only [side,emptyCols,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  exact Nat.add_le_add bound (paid h s sub b)
set_option maxHeartbeats 3000000 in
theorem oddCut (h : Sheet p k w d) (hk : k%2=1) (s : List Nat) (sub : s ⊆ d) :
    pool s (side true) + losses s w true + bit (col p 0) ≤ cap k + 2*s.length := by
  have a := (oddBudget h hk).2
  rw [List.countP_eq_length_filter] at a
  have bound : ((side true).filter fun x => !w.contains x).length + bit (col p 0) = cap k := by
    simpa [side,emptyCols,shade,List.filter_filter,Bool.and_comm] using a
  unfold losses
  rw [debit]
  have := paid h s sub true
  omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
set_option maxHeartbeats 3000000 in
theorem charge5_0 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge5_1 {p : Path} {w d} (h : Sheet p 5 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true + bit (col p 0) ≤ 1 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_0 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 40, 48] ⊆ d) :
    losses [0, 40, 48] w true ≤ 2 := by
  have t := cut h _ sub true
  rw [show pool [0, 40, 48] (side true) = 13 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge6_1 {p : Path} {w d} (h : Sheet p 6 w d) (sub : [0, 12, 48] ⊆ d) :
    losses [0, 12, 48] w true ≤ 1 := by
  have t := cut h _ sub true
  rw [show pool [0, 12, 48] (side true) = 14 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_0 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 24, 40, 48] ⊆ d) :
    losses [0, 24, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 24, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_1 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 36, 40, 48] ⊆ d) :
    losses [0, 36, 40, 48] w true + bit (col p 0) ≤ 3 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 36, 40, 48] (side true) = 15 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_2 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 20, 40, 48] ⊆ d) :
    losses [0, 20, 40, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 20, 40, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega
set_option maxHeartbeats 3000000 in
theorem charge7_3 {p : Path} {w d} (h : Sheet p 7 w d) (sub : [0, 60, 12, 48] ⊆ d) :
    losses [0, 60, 12, 48] w true + bit (col p 0) ≤ 2 := by
  have t := oddCut h (by decide) _ sub
  rw [show pool [0, 60, 12, 48] (side true) = 16 by decide +kernel] at t
  simp only [cap,List.length_cons,List.length_nil] at t; omega

end Wedge.Slack

end
section
namespace Wedge.Slack
open Wedge
def penalty (s w : List Nat) (x : Nat) :=
  if w.contains x then mult s x - 1 else if mult s x = 0 then 1 else 0
theorem sumLoss (s w l : List Nat) :
    ((l.filter fun x => !w.contains x).countP (outside s) + extra s (l.filter w.contains)) =
    (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp [extra]
  | cons x l ih =>
    cases a : w.contains x <;>
      simp only [List.filter_cons,a,penalty,extra,List.map_cons,List.sum_cons,Bool.not_true,
         Bool.not_false,Bool.false_eq_true,if_true,if_false,List.countP_cons,outside,decide_eq_true_eq] at *
    all_goals omega
theorem point (s w l : List Nat) (x : Nat) (hx : x ∈ l) :
    penalty s w x ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h
    · omega
    have := ih h
    omega
theorem pair (s w l : List Nat) (x y : Nat) (hx : x ∈ l) (hy : y ∈ l) (ne : x ≠ y) :
    penalty s w x + penalty s w y ≤ (l.map (penalty s w)).sum := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp hx with rfl|h <;> rcases List.mem_cons.mp hy with rfl|k
    · contradiction
    · have := point s w l y k; omega
    · have := point s w l x h; omega
    · have := ih h k; omega
def regular (s w : List Nat) (x : Nat) := penalty s w x = 0
variable {p : Path} {k : Nat} {w d : List Nat}
theorem pairCut (h : Sheet p k w d) (hk : k=5 ∨ k=6) (sub : [0,12,48] ⊆ d)
    (x y : Nat) (hx : x ∈ side true) (hy : y ∈ side true) (ne : x ≠ y) :
    regular [0,12,48] w x ∨ regular [0,12,48] w y := by
  have a : losses [0,12,48] w true ≤ 1 := by
    rcases hk with rfl|rfl
    · have := charge5_1 h sub; omega
    exact charge6_1 h sub
  unfold losses at a
  rw [sumLoss] at a
  have := pair [0,12,48] w _ x y hx hy ne
  unfold regular; omega
theorem endCut (h : Sheet p 5 w d) (sub : [0,12,48] ⊆ d)
    (x : Nat) (hx : x ∈ side true) (odd : odd6 (col p 0)) :
    regular [0,12,48] w x := by
  have a := charge5_1 h sub
  unfold losses bit at a
  rw [sumLoss,if_pos odd] at a
  have := point [0,12,48] w _ x hx
  unfold regular; omega

end Wedge.Slack

end
section
namespace Wedge.Glued
open Wedge
set_option maxHeartbeats 2000000 in
def miss (w : List Nat) (x : Nat) := ((List.range x).filter fun y => !w.contains y).length
set_option maxHeartbeats 2000000 in
def hole (x : Nat) := 345+x
set_option maxHeartbeats 2000000 in
def threshold (x j : Nat) := 408+18*x+j
set_option maxHeartbeats 2000000 in
noncomputable def counter (w : List Nat) (f : Assignment) (n : Nat) : Bool :=
  if n ≤ 344 then f n else if n ≤ 408 then !(w.contains (n-345))
  else decide ((n-409)%18+1 ≤ miss w ((n-409)/18))
set_option maxHeartbeats 2000000 in
theorem step (w : List Nat) (x : Nat) :
    miss w (x+1) = miss w x + if x ∈ w then 0 else 1 := by
  unfold miss
  rw [List.range_succ,List.filter_append,List.length_append]
  by_cases hx : x ∈ w <;> simp [hx]
variable {f : Assignment} {w : List Nat}
set_option maxHeartbeats 2000000 in
structure Counts (f : Assignment) (w : List Nat) : Prop where
  empty : ∀ x, x<64 → (f (hole x) = true ↔ x ∉ w)
  value : ∀ x j, x≤64 → 1≤j → j≤18 → (f (threshold x j) = true ↔ j ≤ miss w x)
set_option maxHeartbeats 2000000 in
theorem counterOK (w : List Nat) (f : Assignment) : Counts (counter w f) w := by
  constructor
  · intro x hx
    rw [counter,if_neg (by unfold hole;omega),if_pos (by unfold hole;omega)]
    simp [hole]
  intro x j _ h l
  unfold counter threshold
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
      show (408+18*x+j-409)%18+1=j by omega,show (408+18*x+j-409)/18=x by omega]
set_option maxHeartbeats 2000000 in
theorem stayC (h : Counts f w) (x j : Nat) (hx : x < 64) (ok : 1≤j ∧ j≤18) :
    Valid f (neg (threshold x j) ||| pos (threshold (x+1) j)) := by
  by_cases b : f (threshold x j)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) ok.1 ok.2] at b
    rw [h.value _ _ (by omega) ok.1 ok.2]
    rw [step];omega
  exact left (negOk b)
set_option maxHeartbeats 2000000 in
theorem firstC (h : Counts f w) (x : Nat) (hx : x<64) :
    Valid f (neg (hole x) ||| pos (threshold (x+1) 1)) := by
  by_cases a : f (hole x)
  · apply right; apply posOk
    rw [h.value _ _ (by omega) (by decide) (by decide),step,if_neg ((h.empty _ hx).mp a)]
    omega
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem incC (h : Counts f w) (x j : Nat) (ok : x<64 ∧ 2≤j ∧ j≤18) :
    Valid f (neg (hole x) ||| (neg (threshold x (j-1)) ||| pos (threshold (x+1) j))) := by
  by_cases a : f (hole x)
  · apply right
    by_cases b : f (threshold x (j-1))
    · apply right; apply posOk
      obtain ⟨hx,l,u⟩ := ok
      rw [h.value _ _ (by omega) (by omega) (by omega)] at b
      rw [h.value _ _ (by omega) (by omega) u,step,if_neg ((h.empty _ hx).mp a)]
      omega
    exact left (negOk b)
  exact left (negOk a)
set_option maxHeartbeats 2000000 in
theorem capC {p : Path} {d} (s : Sheet p 5 w d) (h : Counts f w) :
    Valid f (neg (threshold 64 18)) := by
  apply negOk
  rw [ne_eq,h.value _ _ (by decide) (by decide) (by decide)]
  have b : miss w 64 = 12+5 := s.capacity.1
  omega

end Wedge.Glued

end
section
namespace CertFive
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
end CertFive

namespace CertFive
open Wedge
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,12,48]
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

abbrev columns := Wedge.Slack.side
abbrev mult := Wedge.Slack.mult ports
def eligible (x s : Nat) := x ∈ columns true ∧ s<2 ∧ mult x ≠ 1
instance (x s) : Decidable (eligible x s) := by unfold eligible; infer_instance
def satisfied (f : Assignment) (x s : Nat) :=
  if mult x = 0 then present f x else f (slot x s) ≠ true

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

end CertFive

open Wedge
namespace Q7.FiveReach
open  CertFive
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
structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 5 t d
  num : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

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
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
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
theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  have a := h.num
  exact if_neg (Ne.symm a)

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
theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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
theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold CertFive.near at edge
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

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,CertFive.near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold CertFive.near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open  CertFive Wedge
variable {p : Path} {d t : List Nat}
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    assign p (endpoint (project x) (sheet x)) = true ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact (atEnd (col_lt _ _) (by decide)).mpr rfl
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z


end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
open scoped Classical
noncomputable def start (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else decide (n-281 ∈ d)
noncomputable def middle (p : Path) (d t : List Nat) (n : Nat) : Bool :=
  if n ≤ 1578 then Wedge.Glued.counter t (start p d) n else Wedge.Glued.phase p (n-1578)
noncomputable def total (t : List Nat) (p : Path) (d : List Nat) :=
  Wedge.Glued.extend p (middle p d t) 1706
variable {p : Path} {d t : List Nat}
theorem small (n : Nat) (b : n ≤ 1578) :
    total t p d n = Wedge.Glued.counter t (start p d) n := by
  unfold total Wedge.Glued.extend
  rw [if_pos (by omega),middle,if_pos b]
theorem beforeF {x : Nat} (b : x ≤ 280) : total t p d x = assign p x := by
  rw [small _ (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos b]
theorem counters : Wedge.Glued.Counts (total t p d) t := by
  constructor
  · intro x hx
    rw [small _ (by unfold Wedge.Glued.hole;omega)]
    exact (Wedge.Glued.counterOK _ _).empty _ hx
  intro x j hx hj jl
  rw [small _ (by unfold Wedge.Glued.threshold;omega)]
  exact (Wedge.Glued.counterOK _ _).value _ _ hx hj jl
theorem basePhysical (x : Nat) (b : Wedge.Glued.inside x) : middle p d t x = Wedge.Glued.assign p x := by
  unfold Wedge.Glued.inside at b
  rw [middle,if_pos (by omega),Wedge.Glued.counter,if_pos (by omega),start,if_pos (by omega)]
  unfold assign Wedge.Glued.assign
  simp only [decide_eq_decide,if_pos b.2] <;> rfl
theorem labels : Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 1706) p 3 ∧
    Wedge.Glued.Labels (total t p d) (Wedge.Glued.ind 2090) p 5 :=
  (Wedge.Glued.extendLabels (n:=1706) (by decide) (basePhysical (p:=p) (d:=d) (t:=t))).2

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open Wedge CertFive
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def D (x : Nat) := 281+x
set_option maxHeartbeats 3000000 in
theorem delta (x : Nat) (b : x<64) : total t p d (D x) = true ↔ x ∈ d := by
  rw [small _ (by unfold D;omega),Wedge.Glued.counter,if_pos (by unfold D;omega),start,
      if_neg (by unfold D;omega),decide_eq_true_eq]
  simp [D]
include h
set_option maxHeartbeats 3000000 in
theorem portPin (x s : Nat) (a : x ∈ d) (u : s<2) : Valid (total t p d) (pos (slot x s)) := by
  obtain ⟨i,_,_,l,_⟩ := (h.sh.ports x).mp a
  have b : x < 64 := l ▸ col_lt p i
  apply posOk
  rw [beforeF (by unfold slot;omega),cell b u]
  obtain ⟨i,j,_,l,r,dif⟩ := (h.sh.ports x).mp a
  have ne := mt (layer_eq p i j).mp dif
  have := layer_lt p i
  have := layer_lt p j
  by_cases e : layer p i = s
  · exact ⟨i,l,e⟩
  exact ⟨j,r,by omega⟩
set_option maxHeartbeats 3000000 in
theorem dblC (x s : Nat) (ok : x<64 ∧ s<2) :
    Valid (total t p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : total t p d (D x)
  · exact right (portPin h x s ((delta _ ok.1).mp a) ok.2)
  exact left (negOk a)
set_option maxHeartbeats 3000000 in
theorem absent (x : Nat) (b : x<64) (no : x ∉ d) :
    Valid (total t p d) (neg (slot x 0) ||| neg (slot x 1)) := by
  by_cases a : total t p d (slot x 0)
  · apply right;apply negOk;intro u
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at a
    rw [beforeF (by unfold slot;omega),cell b (by decide)] at u
    obtain ⟨i,l,v⟩ := a
    obtain ⟨j,r,w⟩ := u
    have dif : (p i).1 ≠ (p j).1 := fun e => by have := (layer_eq _ _ _).mpr e; omega
    apply no
    apply (h.sh.ports x).mpr
    rcases Wedge.close h.ord (l.trans r.symm) with e|e|e
    · exact False.elim (dif (congrArg (fun a => (p a).1) e))
    · exact ⟨i,j,e,l,r,dif⟩
    exact ⟨j,i,e,r,l,Ne.symm dif⟩
  exact left (negOk a)
variable {r : List Nat} (sub : r ⊆ d)
include sub
set_option maxHeartbeats 3000000 in
theorem uniqueC (size : r.length=4) (nd : r.Nodup) (x y : Nat)
    (ok : x<64 ∧ y<64 ∧ x ∉ r ∧ y ∉ r ∧ x≠y) :
    Valid (total t p d) ((neg (slot x 0) ||| neg (slot x 1)) ||| (neg (slot y 0) ||| neg (slot y 1))) := by
  by_cases a : x ∈ d
  · apply right;apply absent h y ok.2.1;intro b
    have nd2 : (x::y::r).Nodup := by simp [ok.2.2.2.2,ok.2.2.1,ok.2.2.2.1,nd]
    have s : x::y::r ⊆ d := by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|u
      · exact a
      rcases List.mem_cons.mp u with rfl|v
      · exact b
      exact sub v
    have := List.Nodup.length_le_of_subset nd2 s
    simp [size,h.sh.size] at this
  exact left (absent h x ok.1 a)

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)
set_option maxHeartbeats 3000000 in
def regularClause (x s : Nat) :=
  if mult x = 0 then pos (slot x 0) ||| pos (slot x 1) else neg (slot x s)
include h
set_option maxHeartbeats 3000000 in
theorem reg (x s : Nat) (e : eligible x s) (r : Wedge.Slack.regular ports t x) :
    Valid (total t p d) (regularClause x s) := by
  have b : x<64 := List.mem_range.mp (List.mem_filter.mp e.1).1
  change (if t.contains x then mult x - 1 else if mult x = 0 then 1 else 0) = 0 at r
  unfold regularClause
  split
  · rename_i z
    have hx : x ∈ t := by
      apply Classical.byContradiction; intro m
      simp [m,z] at r
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  · rename_i z
    have m : x ∉ t := by
      intro hx
      have := e.2.2
      simp [hx] at r; omega
    have u := e.2.1
    apply negOk
    rw [beforeF (by unfold slot;omega)]
    intro a
    apply m; apply (h.present_iff b).mp
    rcases (show s=0 ∨ s=1 by omega) with rfl|rfl
    · exact Or.inl a
    exact Or.inr a
set_option maxHeartbeats 3000000 in
theorem jointC (x s y a : Nat) (ok : eligible x s ∧ eligible y a ∧ x ≠ y) :
    Valid (total t p d) (regularClause x s ||| regularClause y a) := by
  rcases Wedge.Slack.pairCut h.sh (Or.inl rfl) h.sub x y ok.1.1 ok.2.1.1 ok.2.2 with r|r
  · exact left (reg h _ _ ok.1 r)
  exact right (reg h _ _ ok.2.1 r)
set_option maxHeartbeats 3000000 in
theorem endpointC (x s y a : Nat) (ok : eligible x s ∧ y<64 ∧ a<2 ∧ odd6 y) :
    Valid (total t p d) (regularClause x s ||| neg (endpoint y a)) := by
  obtain ⟨e,b,u,o⟩ := ok
  by_cases m : total t p d (endpoint y a)
  · rw [beforeF (by unfold endpoint;omega),atEnd b u] at m
    apply left; apply reg h _ _ e
    apply Wedge.Slack.endCut h.sh h.sub _ e.1
    have q := (Wedge.oddBudget h.sh (by decide)).1
    unfold endCol at m
    split at m
    · rw [m];exact o
    rw [q,m];exact o
  exact right (negOk m)
set_option maxHeartbeats 3000000 in
theorem missingC (x : Nat) (b : x<64) :
    Valid (total t p d) ((pos (slot x 0) ||| pos (slot x 1)) ||| pos (Wedge.Glued.hole x)) := by
  by_cases hx : x ∈ t
  · apply left
    rcases (h.present_iff b).mpr hx with a|a
    · apply left; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
    apply right; apply posOk; rw [beforeF (by unfold slot;omega)]; exact a
  exact right (posOk ((counters.empty _ b).mpr hx))

end Q7.FiveReach

end
section
namespace Q7.FiveReach
open CertFive Wedge
variable {p : Path} {d t : List Nat} (h : Physical d t p)

variable (ext : Path → List Nat → Nat → Bool) (before : ∀ {d : List Nat} {x : Nat}, x ≤ 280 → ext p d x = assign p x)
include before
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      pos (endpoint (project x) (sheet x))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with z|⟨y,hy,r⟩
    · apply right
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)



end Q7.FiveReach

end
section
namespace Wedge.Glued
open Wedge
open Q7.FiveReach (middle basePhysical)
variable {p : Path}
theorem phaseTotal (g : Good p) (t0 d : List Nat) (x y z : Nat)
    (t : turn x y z) (sign : Bool) :
    Valid (Q7.FiveReach.total t0 p d)
      (lits neg [x,y,z] ||| lits (if sign then pos else neg) [1578+x,1578+z]) := by
  let f := Q7.FiveReach.total t0 p d
  have same (v : Nat) (bv : inside v) : f v = assign p v := by
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by unfold inside at bv;omega)]
    exact basePhysical _ bv
  have ext (v : Nat) (bv : inside v) : f (1578+v) = phase p v := by
    unfold inside at bv
    unfold f Q7.FiveReach.total extend
    rw [if_pos (by omega),middle,if_neg (by omega),Nat.add_sub_cancel_left]
  by_cases a : assign p x
  · by_cases b : assign p y
    · by_cases c : assign p z
      · apply right
        have ne := opposite g t a b c
        rw [←ext x t.1,←ext z t.2.2.1] at ne
        cases sign <;> simp only [Bool.false_eq_true,↓reduceIte]
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+z) (by simp) (negOk (fun hz => ne (h.trans hz.symm)))
          · exact anyOk (x:=1578+x) (by simp) (negOk h)
        · by_cases h : f (1578+x)
          · exact anyOk (x:=1578+x) (by simp) (posOk h)
          · exact anyOk (x:=1578+z) (by simp) (posOk (by apply Classical.byContradiction; intro hz; exact ne ((Bool.eq_false_iff.mpr h).trans (Bool.eq_false_iff.mpr hz).symm)))
      · apply left; exact anyOk (x:=z) (by simp) (negOk (by change f z ≠ true; rw [same z t.2.2.1]; exact c))
    · apply left; exact anyOk (x:=y) (by simp) (negOk (by change f y ≠ true; rw [same y t.2.1]; exact b))
  · apply left; exact anyOk (x:=x) (by simp) (negOk (by change f x ≠ true; rw [same x t.1]; exact a))

end Wedge.Glued

end
section
namespace Wedge.Fifth
open Wedge CertFive Q7.FiveReach
def Fits (r xs d : List Nat) := ∃ x ∈ xs, x ∈ d ∧ d ⊆ r ++ [x]
variable {r xs d t : List Nat} {p : Path}
theorem pick (fit : Fits r xs d) (ok : ∀ x ∈ xs, x<64) :
    CertFive.Valid (Q7.FiveReach.total t p d) (lits (fun x => pos (D x)) xs) := by
  obtain ⟨x,a,b,_⟩ := fit
  exact anyOk (g:=fun x => pos (D x)) a (posOk ((delta _ (ok _ a)).mpr b))
theorem gone (h : Physical d t p) (fit : Fits r xs d) (y : Nat)
    (ok : y<64 ∧ y ∉ r ∧ y ∉ xs) :
    CertFive.Valid (Q7.FiveReach.total t p d) (neg (slot y 0) ||| neg (slot y 1)) := by
  apply absent h _ ok.1
  obtain ⟨x,a,_,b⟩ := fit
  intro m
  have z := (List.mem_append.mp (b m)).resolve_left ok.2.1
  exact ok.2.2 ((List.mem_singleton.mp z).symm ▸ a)

end Wedge.Fifth

end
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
def pivot (x y : Nat) := ((x &&& (y >>> 1)) &&& ((2^5462-1)/3)).log2 / 2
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
namespace Q7.FiveReach.Reuse27
open CertFive Wedge Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 40 v)
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

theorem b {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 21] ⊆ d) (fit : Wedge.Fifth.Fits [0, 12, 48, 21] [7, 11, 22, 24, 25, 26, 41, 42, 60] d) : Claims (total t p d) (leaf 16643981331) :=
  (jointC h 8 0 59 0 (by decide))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in

def s0 : Store := (leaf 16643981331)
set_option maxRecDepth 65536 in

namespace Q7.FiveReach
open Wedge CertFive

set_option maxHeartbeats 3000000 in
theorem lastC {p : Path} {d t r : List Nat} (h : Physical d t p) (sub : r ⊆ d)
    (size : r.length = 4) (l : List Nat)
    (ok : ∀ x : Fin 64, x.val ∉ r → (∀ y ∈ r, adjacent x.val y = false) → x.val ∈ l) :
    Valid (total t p d) (lits (fun x => pos (D x)) l) := by
  have e : ∃ x ∈ d, x ∉ r := by
    apply Classical.byContradiction; intro no
    have s : d ⊆ r := fun x a => Classical.byContradiction fun n => no ⟨x, a, n⟩
    have := List.Nodup.length_le_of_subset h.sh.distinct s
    have := h.sh.size
    omega
  obtain ⟨x, a, n⟩ := e
  obtain ⟨i, j, ij, ci, cj, dif⟩ := (h.sh.ports x).mp a
  have b : x < 64 := ci ▸ col_lt p i
  have nonadj : ∀ y ∈ r, adjacent x y = false := by
    intro y hy
    cases ha : adjacent x y
    · rfl
    · exfalso
      obtain ⟨u, v, uv, cu, cv, dif2⟩ := (h.sh.ports y).mp (sub hy)
      have xy : x ≠ y := by intro eq; subst eq; rw [adjacent, Nat.xor_self] at ha; contradiction
      have ne_ju : j ≠ u := fun eq => xy (cj.symm.trans (eq ▸ cu))
      have ne_iv : i ≠ v := fun eq => xy (ci.symm.trans (eq ▸ cv))
      have ne_iu : i ≠ u := fun eq => xy (ci.symm.trans (eq ▸ cu))
      have ne_jv : j ≠ v := fun eq => xy (cj.symm.trans (eq ▸ cv))
      have a1 : wordAdj (p i).2 (p u).2 := (adj_pack _ _).mp (by rw [ci, cu]; exact ha)
      have a2 : wordAdj (p j).2 (p v).2 := (adj_pack _ _).mp (by rw [cj, cv]; exact ha)
      have a3 : wordAdj (p i).2 (p v).2 := (adj_pack _ _).mp (by rw [ci, cv]; exact ha)
      have a4 : wordAdj (p j).2 (p u).2 := (adj_pack _ _).mp (by rw [cj, cu]; exact ha)
      cases hsi : (p i).1 <;> cases hsj : (p j).1 <;> cases hsu : (p u).1 <;> cases hsv : (p v).1 <;>
        simp_all only [ne_eq, not_true_eq_false]
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i v).mp (Or.inl ⟨hsi.trans hsv.symm, a3⟩)
        have h2 := (h.ord.2 j u).mp (Or.inl ⟨hsj.trans hsu.symm, a4⟩)
        have : j.val ≠ v.val := fun eq => ne_jv (Fin.ext eq)
        have : i.val ≠ u.val := fun eq => ne_iu (Fin.ext eq)
        omega
      · have h1 := (h.ord.2 i u).mp (Or.inl ⟨hsi.trans hsu.symm, a1⟩)
        have h2 := (h.ord.2 j v).mp (Or.inl ⟨hsj.trans hsv.symm, a2⟩)
        have : j.val ≠ u.val := fun eq => ne_ju (Fin.ext eq)
        have : i.val ≠ v.val := fun eq => ne_iv (Fin.ext eq)
        omega
  have mem := ok ⟨x, b⟩ n nonadj
  exact anyOk (g:=fun z => pos (D z)) mem (posOk ((delta _ b).mpr a))

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
theorem exactLast {p : Path} {d t} (h : Physical d t p) (sub : [0,12,48,61] ⊆ d) :
    Valid (total t p d) 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by
  have a := lastC h sub rfl [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] (by decide +kernel)
  have eq : lits (fun x => pos (D x)) [3, 5, 6, 7, 9, 10, 11, 15, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 30, 31, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 46, 47, 51, 54, 55, 58, 59, 62] = 327348358621798456176118368166752462141199533277826658565047646125976650087014810978513236007925592806168517269867347246905640619724200640836895089955139841781402816698768649109089371258914649606337872265216 := by decide +kernel
  rw [eq] at a
  exact a
end Q7.FiveReach

namespace F61BankH1H2Proof
open Wedge Wedge.Glued CertFive Q7.FiveReach

def bankFn : Nat → Nat :=
  (fun j : Nat =>
    let page := j / 16
    let k := j % 16
    let pg : List Nat := (if page<84 then (if page<42 then (if page<21 then (if page<10 then (if page<5 then (if page<2 then (if page<1 then [0x3,0x83,0x1b,0x9b,0x63,0xe3,0x7d,0xfd,0x42002000c004,0x42003000c004,0x420030010004,0x81810c046013005801c00a004,0x43021000c004,0x440210010004,0x406104,0x40c204] else [0x40e104,0x414208,0x416104,0x41c20c,0x41e104,0x424210,0x426104,0x42c214,0x42e104,0x434218,0x7002800c004,0xb002800c004,0x13002800c004,0x23002800c004,0xb003800c004,0x13003800c004]) else (if page<3 then [0x23003800c004,0x13005800c004,0x23005800c004,0x23009800c004,0x80028010004,0xc0028010004,0x240028010004,0xc0040010004,0x140040010004,0x240040010004,0x140060010004,0x240060010004,0x2400a0010004,0x83821c08e02700b803c012008,0x412108,0x416108] else (if page<4 then [0xd0048014008,0x250048014008,0x150068014008,0x250068014008,0x2500a8014008,0xd0048014006,0x250048014006,0x250068014006,0x15006802400a,0x25006802400a,0x45006802400a,0x2500a802400a,0x45012802400a,0x2500a803400a,0x4500a803400a,0x45012803400a] else [0x84822409202900c802800e005,0x11006802400a,0x40a10a,0xe0038018004,0xe0040018004,0x160070018004,0x260070018004,0xf004801c006,0x17004801c006,0x27004801c006,0x27007802400e,0x47007802400e,0x2700b802400e,0x4700b802400e,0x47013802400e,0x27007801c006]))) else (if page<7 then (if page<6 then [0x2700b803c00e,0x47013805c00e,0x86823409a02d00e8038016005,0x1900b802400e,0x49023802400e,0x40a10e,0x41e10e,0x180048020008,0x280048020008,0x280080024010,0x2800c0024010,0x480140024010,0x480140060010,0x87823c09e02f00f8040016007,0x1900c0024010,0x412110] else [0x41a110,0x9004001c00a,0x11004802000e,0x19004802000e,0x11004802000a,0x19004802000a,0x49004802000a,0x190088024010,0x4900c8024010,0x11004801c00a,0x19004801c00a,0x49004801c00a,0x19008802400e,0x49008802400e,0x4900c802400e,0x19008802400a]) else (if page<8 then [0x2900c802400a,0x4900c8044012,0x8882440a2021009003c01a009,0x310148044012,0x390148064012,0xe0058028004,0xe0060028004,0x1a0070028004,0x2a0070028004,0x1b0078034016,0x2b0078034016,0x1b006802c006,0x2b006802c006,0x2b00d8034016,0x4b00d8034016,0x4b0158034016] else (if page<9 then [0x1b007802c006,0x2b00d803c016,0x4b00d803c016,0x2b00d802c006,0x4b015806c016,0x8a82540aa03500e8058026005,0x8a82540aa01d00c8058026005,0x8a825406a01d00c8058026005,0x1d00d8034016,0x2d0158034016,0x40a116,0x416116,0x422116,0x426116,0x42e116,0x100068030008] else [0x1c0080034018,0x2c0080034018,0x1c0068030008,0x2c0068030008,0x2c00e0034018,0x4c00e0034018,0x4c0160034018,0x1c0080030008,0x2c00e0040018,0x2c00e0030008,0x4c0160070018,0x8b825c0ae03700f8060026007,0x8b825c0ae01f00c8060026007,0x1d00e0034018,0x2d0160034018,0x3c0160070018])))) else (if page<15 then (if page<12 then (if page<11 then [0x412118,0x422118,0x426118,0x42e118,0x110068030016,0x1d0068030016,0x2d0068030016,0x2d0088034018,0x2d006803000a,0x4d0168034018,0x1d0088034016,0x2d0088034016,0x2d006802c00a,0x4d016804401a,0x8c82640b2039010806802a009,0x8c82640b2039010806802e009] else [0x8c82640b203900d005c02a009,0x8c82640b2039010806802e015,0x8c82640b202100d005c02a009,0x8c826407202100d005c02a009,0x8c816407202100d005c02a009,0x31016804401a,0x51026804401a,0x3d016807401a,0x42211a,0x42611a,0x42e11a,0x4e008003c01c,0x4e00f003c01c,0x4e017003c01c,0x4e00f004001c,0x4e017004001c]) else (if page<13 then [0x4e00f0038014,0x4e00f003800c,0x8d816c07601f00e807002600b,0x4f027003c01c,0x50027004001c,0x5e027007801c,0x6e02700b801c,0x40611c,0x40e11c,0x41a11c,0x42211c,0x42611c,0x42e11c,0x110078038016,0x11007803800e,0x2f008803c01c] else (if page<14 then [0xf007002c00e,0x1f007803800e,0x8e82740ba03d010807802a00d,0x40a11e,0x40e11e,0x41a11e,0x42211e,0x42611e,0x42e11e,0x110080038018,0x20008804001c,0x30008804001c,0x200080038018,0x300080038018,0x200080038010,0x300080038010] else [0x30010004001c,0x8f827c0be03f010808002e00f,0x412120,0x41a120,0x426120,0x42e120,0x110080034012,0x21008804001a,0x310088040012,0x110078034012,0x21008803c01a,0x31008803c012,0x51008803c012,0x210088034012,0x310088034012,0x510088034012]))) else (if page<18 then (if page<16 then [0x31010804401a,0x310108044012,0x510108044012,0x510188044012,0x7102880c4022,0x320098048004,0x3200a0048004,0x3200b0048004,0x3200d0048004,0x3300d804c006,0x53019806c026,0x9282940ca0350148098046005,0x9282940ca02d0148098046005,0x40a126,0x416126,0x41e126] else (if page<17 then [0x42a126,0x42e126,0x1c00c0054028,0x1c00a8050008,0x5400e0054028,0x5400e0060028,0x5400e0050008,0x93829c0ce02f01480a0046007,0x93829c06e02f01480a0046007,0x2000e0060028,0x412128,0x416128,0x42a128,0x42e128,0x5501a8054028,0x1900a804c00a] else [0x5501a8054026,0x5500c805400a,0x5501a806402a,0x3901a806402a,0x3d01a807402a,0x9582ac0d602f01680b004600b,0x9582ac07602f01680b004600b,0x41a12c,0x41e12c,0x42a12c,0x42e12c,0x9682b40da03d01700ac04a00d,0x5801c0060028,0x5801c0080030,0x3901c0064030,0x4001c0080030])) else (if page<19 then [0x1900c005c012,0x3900c806002e,0x3900c806002a,0x2100c8060012,0x390108064030,0x3900c8060012,0x1900b8054012,0x3900c805c02a,0x39010806402e,0x3900c805c012,0x2100c8054012,0x39010806402a,0x3900c8054012,0x390108064012,0x5901c8064012,0x7902c80e4032] else (if page<20 then [0x1e00e006c034,0x3a00e006c034,0x5a00e006c034,0x3a00f006c034,0x5a00f006c034,0x5a01d006c034,0x3a00f0070034,0x5a00f0070034,0x5a01d0070034,0x9982cc0e603b01b80d0046013,0x9982cc0e603b01a80d0046013,0x1d00e006c034,0x42a134,0x42e134,0x1f00d8068016,0x1b00d004c016] else [0x5b00d8068026,0x3b00d8068016,0x5b00d8068016,0x5b01d806c034,0x1d00d804c016,0x1f00d804c016,0x9a82d40ea03d01c80d804a015,0x9a82d40ea03d01b00cc04a015,0x9a82d40ea03901b00cc04a015,0x9a82d40ea03d01c80d8066015,0x9a82d40ea03d01c80d8066025,0x9a82d407a03901b00cc04a015,0x9a81d407a03901b00cc04a015,0x422136,0x42a136,0x42e136]))))) else (if page<31 then (if page<26 then (if page<23 then (if page<22 then [0x2000e8070018,0x2000e0068028,0x2000e0068018,0x3c00e0068018,0x9b82dc0ee03f01c00cc04e017,0x9b82dc0ee03f01c80e004e017,0x9b82dc0ee03901c00cc04e017,0x9b82dc0ee03f01c80e0066017,0x9b82dc0ee03f01c80e0066027,0x9b82dc07e03901c00cc04e017,0x3d01e0074038,0x4001e0080038,0x416138,0x42a138,0x2100e8070036,0x1d00e006c01a] else [0x3d00e8070036,0x2100e807001a,0x1d00e005401a,0x3d00e807002a,0x3d00e807001a,0x5d00e807001a,0x1d00d805401a,0x3d00e806c02a,0x3d00e806c01a,0x5d01e8074036,0x3d010807401a,0x3d00e805401a,0x5d01e807401a,0x9c82e40f204101d00d4052019,0x9c82e40f204101d00dc052019,0x9c82e40f204101d00dc06a029]) else (if page<24 then [0x9c82e408203a01b80d4052019,0x40a13a,0x42213a,0x42a13a,0x42e13a,0x2000f807801c,0x2000f006801c,0x2000f005801c,0x9d82ec0f603f01e80f006602b,0x41a13c,0x42213c,0x42e13c,0x3f00f8078036,0x3f010807c036,0x3f00f806c02e,0x3f00f806c01e] else (if page<25 then [0x7f02f80fc03e,0x400108080038,0x400108080030,0x400100078038,0x400100078030,0x400100070030,0x400100070020,0x600200080038,0x400100060020,0x9f82fc0fe04102000ec05e01f,0x9f82fc08204001d80dc05e01f,0x406140,0x412140,0x41a140,0x422140,0x42a140] else [0x42e140,0xa0830410204201f80f4072021,0x42e142,0x320118088004,0x320120088004,0x320130088004,0x320150088004,0x2b0138094046,0x330138094046,0x27012808c006,0x630138094046,0x330158094046,0x2b012808c006,0x630158094046,0x33012808c006,0x630198094046]))) else (if page<28 then (if page<27 then [0x33015809c046,0x2b013808c006,0x63015809c046,0x33013808c006,0xa283140ca0550268118086005,0xa283140ca0550248118086005,0xa283140ca04d0248118086005,0x290138094046,0x2d0158094046,0x40a146,0x41e146,0x426146,0x432146,0x2c0140094048,0x340140094048,0x280128090008] else [0x640140094048,0x340160094048,0x2c0128090008,0x640160094048,0x340128090008,0x3401600a0048,0x2c0140090008,0x6401600a0048,0xa3831c0ce0570278120086007,0xa3831c0ce0570248120086007,0xa3831c0ce04f0248120086007,0xa3831c0ce0570278124090043,0x290140094048,0x2d0160094048,0x3001600a0048,0x406148]) else (if page<29 then [0x412148,0x41e148,0x426148,0x432148,0x2d0128090046,0x350128090046,0x350168094048,0x35012809000a,0x6501a8094048,0x65012809000a,0x350168094046,0x2d012808c00a,0x650168094046,0x35012808c00a,0x6501a8094046,0x65012808c00a] else (if page<30 then [0x6501a80a404a,0x6501a80b404a,0xa483240d2059028812808a009,0xa483240d2059028812808e009,0xa483240d2059025011c08a009,0xa483240d2051025011c08a009,0xa483240b2051025011c08a009,0xa483240d2059028812808e045,0xa481a40b2051025011c08a009,0x3901a80a404a,0x3d01a80b404a,0x41214a,0x41e14a,0x42614a,0x43214a,0x2e014009c04c] else [0x36014009c04c,0x66014009c04c,0x66017009c04c,0x6601b009c04c,0x3601700a004c,0x6601b00a004c,0xa5832c0d605b027813008600b,0xa5832c0d605b026813008600b,0x29014009c04c,0x41a14c,0x41e14c,0x43214c,0x27013008c00e,0x670138098046,0x2f013809800e,0x67013808c00e])))) else (if page<36 then (if page<33 then (if page<32 then [0xa683340da05d028813808a00d,0xa683340da05d027012c08a00d,0xa683340da05d028813809600d,0xa683340da051027012c08a00d,0xa683340ba051027012c08a00d,0xa683340da05d0288138096045,0xa681b40ba051027012c08a00d,0x40a14e,0x40e14e,0x41a14e,0x41e14e,0x42614e,0x43214e,0x300140098048,0x380140098048,0x280130090010] else [0x3801800a004c,0x300140098010,0x380140098010,0x6801c00a004c,0x680140098010,0x3801800a0048,0x300140090010,0x3801800a0010,0x6801c00c0050,0xa7833c0de05f028012c08e00f,0xa7833c0de05f028814008e00f,0xa7833c0de05f028814009600f,0xa7833c0de051028012c08e00f,0xa7833c0be051028012c08e00f,0xa7833c0de05f0288140096047,0x3101800a4050]) else (if page<34 then [0x4001c00c0050,0x29014009c04a,0x3101480a004e,0x3901480a004e,0x29014009c012,0x3101480a004a,0x3901480a004a,0x290140094012,0x3901880a4050,0x3101480a0012,0x3901480a0012,0x31014809c04a,0x39014809c04a,0x290138094012,0x3901880a404e,0x31014809c012] else (if page<35 then [0x39014809c012,0x3901880a404a,0x310148094012,0x390148094012,0x690148094012,0x3901880a4012,0x7103480c4052,0x2e01600ac054,0x3a01600ac054,0x6a01600ac054,0x3a01700ac054,0x6a01d00ac054,0x6a01700b0054,0x6a01d00b0054,0xa9834c0e605b02b8150086013,0xa9834c0e605b02a8150086013] else [0xa9834c0e605702a8150086013,0xa9834c0b605702a8150086013,0x2d01600ac054,0x406154,0x416154,0x422154,0x426154,0x432154,0x2d01580a8046,0x2d01580a8016,0x6b01680ac054,0x2f01580a8046,0x2b015008c016,0x6b01580a8046,0x6b01680ac046,0x6b01680ac016]))) else (if page<39 then (if page<37 then [0x6b015808c016,0xaa83540ea05d02c815808a015,0xaa83540ea05d02b014c08a015,0xaa83540ea05902b014c08a015,0xaa83540ea05d02c81580a6015,0xaa83540ba05902b014c08a015,0xaa83540ea05d02c81580a6045,0x40e156,0x432156,0x2d01600a8048,0x2d01600a8018,0x3001680b0018,0x6c01800b4058,0x6c01680b0048,0x6c01680b0018,0x3001600a8048] else (if page<38 then [0x3c01800b0054,0x3001600a8018,0x3c01600a8048,0x2c0150090018,0x3c01600a8018,0x3c01800b0048,0x300160090018,0x6c01800b0048,0x3c01800b0018,0x3c0160090018,0x6c0160090018,0xab835c0ee05f02c014c08e017,0xab835c0ee05f02c816008e017,0xab835c0ee05902c014c08e017,0xab835c0ee05f02c81600a6017,0xab835c0be05902c014c08e017] else [0xab835c0ee05f02c81600a6047,0x3101800b4058,0x3d01e00b4058,0x4001e00c0058,0x3101680b0056,0x2d01600ac04a,0x3d01680b0056,0x2d01600ac01a,0x3101680b004a,0x3d01880b4058,0x3101680b001a,0x3d01680b004a,0x2d016009401a,0x3d01680b001a,0x6d01680b001a,0x3101680ac04a])) else (if page<40 then [0x3d01880b4056,0x3101680ac01a,0x3d01680ac04a,0x2d015809401a,0x3d01680ac01a,0x6d01680ac01a,0x3d01880b404a,0x31016809401a,0x3d01880b401a,0x6d01880b401a,0x3d016809401a,0x6d01e80b401a,0xac83640c205a02b8154092019,0xac83640f206102d015c0aa049,0x40a15a,0x41615a] else (if page<41 then [0x42215a,0x42615a,0x43215a,0x3001700a801c,0x30017009801c,0x2e015009801c,0xad836c0f605f02e81700a604b,0x42615c,0x43215c,0x3f01880bc05c,0x3f01780b8056,0x3f01780b804e,0x3f01880bc056,0x3f01880bc04e,0x3f01880bc01e,0x3f01780ac04e] else [0x3f01780ac01e,0x3f017809c01e,0x7f03780fc05e,0x3101800b8058,0x3101800b8050,0x4001880c005c,0x3101800b0050,0x4001880c0058,0x3101800b0020,0x7001880c0058,0x4001880c0050,0x3101800a0020,0x7001880c0050,0x4001880c0020,0x7002000c4060,0x3001700b0050])))))) else (if page<63 then (if page<52 then (if page<47 then (if page<44 then (if page<43 then [0x4001800b8058,0x4001800b8050,0x4001800b0050,0x3001600a0020,0x7001800b0050,0x4001800b0020,0x7002000c0058,0x4001800a0020,0x7002000c0050,0xaf837c0fe06002d815c09e01f,0xaf837c0c206002d815c09e01f,0x412160,0x422160,0x426160,0x432160,0x3101800b4022] else [0x7101880c005a,0x7101880c0022,0x7101880bc05a,0x7101880bc022,0x7101880b4052,0x7101880b4022,0x7102080c4022,0xb0838410206202e81640a2021,0xb0838410206202f81640a2021,0xb0838410206202f81740a2021,0xb0838410206202f81740b2021,0xb083840c405f02e81640a2021,0xb0838410206202f81740b2051,0xb082040c405f02e81640a2021,0x41a162,0x422162]) else (if page<45 then [0x432162,0x7201a00cc064,0x7201b00cc064,0x7201d00cc064,0x7201b00d0064,0x7201d00d0064,0x7201d00d8064,0xb181cc0d60670328190086023,0x7303900cc064,0x7403900d0064,0x7603900d8064,0x7a03900e8064,0x406164,0x40e164,0x416164,0x41e164] else (if page<46 then [0x42a164,0x432164,0x3b01a80cc064,0x3501980c8046,0x3501980c8026,0x3b01980c8046,0x33019008c026,0xb283940ea06d034819808a025,0x42a166,0x432166,0x3801a80d0064,0x3c01a80d0064,0x3501a00c8048,0x3501a00c8028,0x3c01c00d0064,0x3801a00c8048] else [0x3801a00c8028,0x3c01a00c8048,0x340190090028,0xb3839c0ee06f03481a008e027,0x3d01c80d4068,0x3901a80d004a,0x3901a80d002a,0x3d01a80d004a,0x3d01c80d4066,0x3901a80cc04a,0x3901a80cc02a,0x3d01a80cc04a,0x3d01c80d404a,0x3d01c80d402a,0x7501e80e406a,0x3901a809402a]))) else (if page<49 then (if page<48 then [0x7501c80d404a,0x7501c80d402a,0x3d01a809402a,0x7501e80d404a,0x7501e80d402a,0x7501a809402a,0xb483a40f206a0338194092029,0x41216a,0x42a16a,0x43216a,0x3801b00c804c,0x3e01b00c804c,0x36019009802c,0xb583ac0f606f03681b009602b,0x42a16c,0x43216c] else [0x3f01c80dc06c,0x3f01b80d804e,0x3f01c80dc066,0x3f01c80dc04e,0x3f01c80dc02e,0x3f01b80cc04e,0x3f01b809c02e,0x7f03b80fc06e,0x4001c80e006c,0x3901c00d8050,0x4001c80e0068,0x3901c00d0050,0x4001c80e0050,0x4001c80e0030,0x7802000e4070,0x3901c00a0030]) else (if page<50 then [0x7801c80e0050,0x7801c80e0030,0x4001c00d8050,0x3801b00a0030,0x4001c00a0030,0xb783bc0fe070035819c09e02f,0x412170,0x41a170,0x42a170,0x432170,0x3901c00dc06a,0x3901c00dc032,0x7901c80e006e,0x3901c00d4052,0x3901c00d4032,0x7901c80e006a] else (if page<51 then [0x4101c80e0032,0x7901c80e0032,0x3901b80d4032,0x7901c80dc06a,0x4101c80d4032,0x7901c80d4052,0x7901c80d4032,0xb883c410207203781b40d2051,0x41a172,0x42a172,0x432172,0x3c01d80e8064,0x3e01e00e8064,0x3c01d00c8054,0x3c01d00c8034,0x3e01d00c8054] else [0x3e01d00c8034,0x3a01900a8034,0xb983cc0f607703a81d00a6033,0x406174,0x416174,0x422174,0x42a174,0x432174,0x3f01e80ec074,0x3f01d80e8056,0x3f01d80e8036,0x3f01e80ec066,0x3f01e80ec056,0x3f01e80ec036,0x3f01d80cc056,0x3f01d80cc036])))) else (if page<57 then (if page<54 then (if page<53 then [0x3f01d80ac036,0x7f03d80fc076,0x4001e80f0074,0x3d01e00e8058,0x3d01e00e8038,0x4001e80f0068,0x4001e80f0058,0x4001e80f0038,0x7c02000f4078,0x3d01e00d0058,0x3d01e00d0038,0x3d01e00b0038,0x7c01e80f0058,0x7c01e80f0038,0x4001e00e8058,0x4001e00e8038] else [0x3c01d00b0038,0x4001e00d0058,0x4001e00d0038,0x4001e00b0038,0x7c02000f0058,0x7c02000f0038,0x7c01e00b0038,0xbb83dc0fe078039819c0ae037,0xbb83dc0fe07903c01cc0ce037,0x412178,0x42a178,0x432178,0x3d01e00d405a,0x3d01e00d403a,0x7d01e80f006a,0x3d01e00b403a]) else (if page<55 then [0x7d01e80f005a,0x7d01e80f003a,0x3d01d80d405a,0x3d01d80d403a,0x7d01e80ec05a,0x7d02080f405a,0x3d01a80b403a,0x7d01e80d405a,0x7d01e80d403a,0xbc83e410207a03a81a40b2039,0xbc83e410207a03b81a40b2039,0xbc83e40f407703a81a40b2039,0xbc83e410207a03b81d40b2039,0xbc83e410207a03b81d40d2039,0xbc83e410207a03b81d40d2059,0xbc82040f407703a81a40b2039] else (if page<56 then [0x40a17a,0x41617a,0x42217a,0x42a17a,0x43217a,0x4001f80f8074,0x4001f80f806c,0x4001f80f805c,0x4001f80f803c,0x3f01f00e805c,0x3f01f00e803c,0x3f01f00d805c,0x3f01f00d803c,0xbd83ec0fe07c03981ac0b603b,0x7f03f00fc07c,0x41a17c] else [0x42217c,0x42a17c,0x7f02080fc07c,0x7f01f80f8076,0x7f01f80f806e,0x7f01f80f805e,0x7f01f80f803e,0x7f02080fc076,0x7f02080fc06e,0x7f02080fc05e,0x7f02080fc03e,0x7f01f80ec06e,0x7f01f80ec05e,0x7f01f80ec03e,0x7f01f80dc05e,0x7f01f80dc03e]))) else (if page<60 then (if page<58 then [0x7f01f80bc03e,0xbe82040fc07b03a81b40ba03d,0x40e17e,0x41a17e,0x42217e,0x42a17e,0x43217e,0x4001f00f0070,0x4001f00f0060,0x4001f00e0060,0x4001f00e0040,0x8002000f8060,0x8002000f8040,0x4001e00e0060,0x4001e00e0040,0x8002000f0070] else (if page<59 then [0x4001e00c0040,0x8002000f0060,0x4001c00c0040,0x8002000e0040,0x8002000c0040,0xbf83fc10007b03b81bc0be03f,0xbf83fc10208003b81bc0be03f,0xbf83fc10208003d81bc0be03f,0xbf83fc10208003d81dc0be03f,0xbf83fc10208003d81dc0de03f,0xbf83fc10208003d81dc0de05f,0xbf820410007b03b81bc0be03f,0x406180,0x422180,0x42a180,0x432180] else [0x4102000fc07a,0x4102000fc072,0x4102000fc062,0x4102000fc042,0x4101f80f4072,0x4101f80f4062,0x4101f80f4042,0x4101f80e4062,0x4101f80e4042,0x4101f80c4042,0x440218108004,0x520220108004,0x620220108004,0xc1830c146093045821c10a084,0x436184,0x43c21c])) else (if page<61 then [0x43e184,0x444220,0x446184,0x44c224,0x44e184,0x454228,0x456184,0x45c22c,0x45e184,0x464230,0x47022810c084,0x4b022810c084,0x53022810c084,0x63022810c084,0x4b023810c084,0x53023810c084] else (if page<62 then [0x63023810c084,0x53025810c084,0x63025810c084,0x63029810c084,0xc2831414a095046822410c005,0x480228110084,0x4c0228110084,0x540228110084,0x640228110084,0x4c0240110084,0x540240110084,0x640240110084,0x540260110084,0x640260110084,0x6402a0110084,0xc3831c14e0970478224110007] else [0x436188,0x442188,0x446188,0x45e188,0x4d0248114088,0x550248114088,0x650248114088,0x550268114088,0x650268114088,0x6502a8114088,0x4d0248114086,0x550248114086,0x650248114086,0x550268114086,0x650268114086,0x6502a8114086]))))) else (if page<73 then (if page<68 then (if page<65 then (if page<64 then [0x55026812408a,0x65026812408a,0x6502a812408a,0x55024811400a,0x6502a813408a,0x55026811400a,0x6502a811400a,0xc48324132091045021c10a009,0x51026812408a,0x75032815408a,0x43a18a,0x4e0238118084,0x4e0240118084,0x560270118084,0x660270118084,0x57024811c086] else [0x57027812408e,0x6702b812408e,0x57024811c00e,0x57027811c086,0x67027811c086,0x6702b811c086,0x6702b813c08e,0x57027811c00e,0x6702b811c00e,0xc6833413a091047022c10a00d,0xc682b413a091047022c10a00d,0x43a18e,0x44a18e,0x44e18e,0x45e18e,0x580248120088]) else (if page<66 then [0x680248120088,0x580280124090,0x6802c0124090,0x580248120010,0x580280120088,0x6802c0120088,0x6802c0140090,0x6802c0120010,0xc7833c13e091048022c10e00f,0x5902c0124090,0x780340160090,0x442190,0x51024812008e,0x510248120012,0x51024811c08a,0x51024811c012] else (if page<67 then [0x69024811c012,0x59028812408a,0x590288124012,0x690288124012,0xc883441620a1049023c11a089,0x710348144092,0x4e0258128084,0x4e0260128084,0x5a0270128084,0x6a0270128084,0x4f026812c086,0x5b0278134096,0x6b0278134096,0x5b026812c086,0x6b026812c086,0x6b02d8134096] else [0x5b026812c016,0x6b026812c016,0x6b027812c086,0x6b02d813c096,0x6b02d812c086,0x6b02d812c016,0xca835416a09d04b024c10a015,0xca835413a09904b024c10a015,0xca82d413a09904b024c10a015,0x5d02d8134096,0x6d0358134096,0x43a196,0x43e196,0x446196,0x452196,0x456196]))) else (if page<70 then (if page<69 then [0x45e196,0x5c0280134098,0x6c0280134098,0x5c0268130088,0x6c0268130088,0x4d0260110018,0x6c02e0134098,0x5c0268130018,0x6c0268130018,0x5c0280130088,0x6c02e0140098,0x6c02e0130088,0x6c02e0130018,0xcb835c16e09f04c024c10e017,0xcb835c16e09f04c8260126017,0xcb835c13e09904c024c10e017] else [0xcb82dc13e09904c024c10e017,0x5d02e0134098,0x6d0360134098,0x7c0360170098,0x442198,0x452198,0x456198,0x45e198,0x510268130096,0x4d026012c01a,0x51026813008a,0x5d0288134098,0x51026813001a,0x51026812c08a,0x5d0288134096,0x6d0288134096]) else (if page<71 then [0x51026812c01a,0x4d025811401a,0x51026811401a,0x5d028813401a,0x6d028813401a,0xcc83641720a104d0254112019,0xcc83641720a104d025c112019,0xcc836417209a04b8254112019,0xcc83641720a104d025c12a019,0xcc836414209a04b8254112019,0xcc82e414209a04b8254112019,0x71036814409a,0x43a19a,0x44219a,0x44619a,0x45219a] else (if page<72 then [0x45e19a,0x50027813801c,0x5e027813801c,0x6e027813801c,0x5e028013801c,0x6e028013801c,0xcd836c17609f04e827012608b,0x43619c,0x43e19c,0x44a19c,0x45219c,0x45619c,0x45e19c,0x510278138096,0x51027813808e,0x5f028813c09c] else [0x6f028813c09c,0x4f027012c08e,0xce837417a0a104f025411a01d,0x44a19e,0x45219e,0x510280138098,0x510280138090,0x60028814009c,0x70028814009c,0x600280138098,0x700280138098,0x700280138090,0x70030014009c,0xcf837c17e0a1050025c11e01f,0x4521a0,0x510280134092])))) else (if page<78 then (if page<75 then (if page<74 then [0x71028814009a,0x710288140092,0x510278134092,0x71028813c09a,0x71028813c092,0x710288134092,0x510268124022,0x710288134022,0x710288124022,0xd083841820a204f8274122021,0xd0830414409f04e8264122021,0x43a1a2,0x4421a2,0x44a1a2,0x4521a2,0x4561a2] else [0x720298148084,0x7202a0148084,0x7202b0148084,0x7202d0148084,0x5b02b81540a6,0x5702a814c086,0x7302b81540a6,0x5702a814c026,0x5b02a814c086,0x7302d81540a6,0x5b02a814c026,0x7302a814c086,0x7302a814c026,0x5b02b814c086,0x7302d815c0a6,0xd2839416a0ad053028c10a025]) else (if page<76 then [0x5902b81540a6,0x5d02d81540a6,0x43a1a6,0x5c02c01540a8,0x5802a8150088,0x7402c01540a8,0x5802a8150028,0x5c02a8150088,0x7402e01540a8,0x5c02c0150088,0x7402e01600a8,0xd3839c16e0af054028c10e027,0xd3839c16e0a9054028c10e027,0x5902c01540a8,0x5d02e01540a8,0x6002e01600a8] else (if page<77 then [0x4421a8,0x44e1a8,0x45a1a8,0x45e1a8,0x5d02a81500a6,0x5502a014c08a,0x7502a81500a6,0x5d02a815008a,0x7502a815008a,0x5d02a814c08a,0x7502e81540a6,0x7502a814c08a,0x5d02c815408a,0x7502c815408a,0x5d02a811402a,0xd483a41720b10550294112029] else [0xd483a41720b1055029c112029,0xd483a41720aa0538294112029,0xd483a41620aa0538294112029,0xd483a41720b1055029c14a029,0xd482e41620aa0538294112029,0x7d03a81740aa,0x43a1aa,0x4421aa,0x44e1aa,0x45a1aa,0x45e1aa,0x5e02c015c0ac,0x7602c015c0ac,0x5802b815802c,0x7602f015c0ac,0x7602f01600ac]))) else (if page<81 then (if page<79 then [0xd583ac1760af056028c11602b,0xd582ec15e0ad056028c11602b,0x5902c015c0ac,0x44a1ac,0x45a1ac,0x5f02b81580a6,0x5702b014c08e,0x7702b81580a6,0x5f02b815808e,0x7702b815808e,0x5f02b814c08e,0xd683b417a0b1057029411a02d,0xd683b417a0ae055829411a02d,0xd683b417a0b105702ac11a02d,0xd683b41620ae055829411a02d,0xd683b417a0b105702ac14a02d] else (if page<80 then [0xd682f41620ae055829411a02d,0x43a1ae,0x44e1ae,0x45e1ae,0x6002c01580a8,0x5802b0150090,0x7802c01580a8,0x6002c0158090,0x7803001600ac,0x7802c0158090,0x6002c0150090,0x7802c0150090,0xd783bc17e0b0055829c11e02f,0xd783bc17e0b1058029c11e02f,0xd783bc17e0b105802ac11e02f,0xd783bc1620b0055829c11e02f] else [0xd783bc17e0b105802ac14e02f,0xd782fc1620b0055829c11e02f,0x8003c01800b0,0x4421b0,0x45e1b0,0x5902c015c0aa,0x5902c015c092,0x7902c81600ae,0x5902c015c032,0x5902c0154092,0x7902c81600aa,0x5902c0154032,0x7902c8160092,0x5902b8154092,0x7902c815c0aa,0x5902b8154032])) else (if page<82 then [0x7902c815c092,0x5902a8124032,0x5e02e016c0b4,0x7a02e016c0b4,0x5c02d8168034,0x7a02f01700b4,0x5e02e0168034,0xd983cc1760b705a028c126033,0xd983cc1760b505a028c126033,0xd983cc16e0b505a028c126033,0xd982ec16e0b505a028c126033,0xd983cc1760b705a82d0146093,0x5d02e016c0b4,0x4361b4,0x4461b4,0x4521b4] else (if page<83 then [0x45a1b4,0x45e1b4,0x5f02d81680a6,0x5b02d014c096,0xda83d417a0b905b029412a035,0xda83d417a0b6059829412a035,0xda83d41720b6059829412a035,0xda83d417a0b905b02cc12a035,0xda83d417a0b905b02cc14a035,0xda82f41720b6059829412a035,0xda83d417a0b905b02cc14a095,0x43a1b6,0x43e1b6,0x4461b6,0x4521b6,0x45a1b6] else [0x45e1b6,0x5d02e0168098,0x6002e8170098,0x6002e01680a8,0x5c02d0150098,0x7c02e0168038,0x7c0300170098,0x7c0300170038,0x7c02e0150098,0x5c02a0130038,0x7c02e0130038,0xdb83dc17e0b8059829c12e037,0xdb83dc17e0b905c029c12e037,0xdb83dc1720b8059829c12e037,0xdb83dc17e0b905c02cc12e037,0xdb83dc17e0b905c02cc14e037]))))))) else (if page<126 then (if page<105 then (if page<94 then (if page<89 then (if page<86 then (if page<85 then [0xdb82fc1720b8059829c12e037,0x7d03e01740b8,0x8003e01800b8,0x4361b8,0x45a1b8,0x45e1b8,0x5d02e016c0aa,0x5d02e016c09a,0x7d02e81700b6,0x5d02e015409a,0x7d02e81700aa,0x5d02d815409a,0x7d02e816c0aa,0x5d02d815403a,0x7d02e815409a,0x5d02a813403a] else [0x7d02e815403a,0xdc83e41820ba05b82d4132039,0xdc83041740b705a82a4132039,0x43a1ba,0x4521ba,0x45a1ba,0x45e1ba,0x6002f817809c,0x6002f016809c,0x6002f015809c,0x5e02d015809c,0x7e02f016809c,0x7e02f015809c,0xdd83ec17e0bd05e02cc15603b,0x43e1bc,0x4521bc]) else (if page<87 then [0x7f02f81780b6,0x7f02f81780ae,0x7f02f816c0ae,0x7f02f816c09e,0x7f02f815c09e,0x6002f01700b0,0x8003001780b8,0x8003001780b0,0x6002e01600a0,0x8003001700b0,0x6002e0160040,0x8003001700a0,0x8003001600a0,0x800300160040,0xdf83fc1820c005d82dc13e03f,0x44a1c0] else (if page<88 then [0x720318188084,0x720320188084,0x720330188084,0x720350188084,0x6b03381940c6,0x7303381940c6,0x67032818c086,0x67032818c046,0x7303581940c6,0x6b032818c086,0x6b032818c046,0x73032818c086,0x73035819c0c6,0x6b033818c086,0x6b033818c046,0xe283941aa0cd063030c10a045] else [0xe283941aa0c9063030c10a045,0xe2839419a0c9063030c10a045,0x6903381940c6,0x6d03581940c6,0x43a1c6,0x43e1c6,0x44e1c6,0x4561c6,0x4621c6,0x6c03401940c8,0x7403401940c8,0x680328190088,0x680328190048,0x7403601940c8,0x6c0328190088,0x6c0328190048]))) else (if page<91 then (if page<90 then [0x740328190088,0x7403601a00c8,0x6c0340190088,0x6c0340190048,0x740340190088,0x740360190088,0xe3839c1ae0cf064030c10e047,0xe3839c1ae0c9064030c10e047,0xe3839c19e0c9064030c10e047,0x6903401940c8,0x6d03601940c8,0x7003601a00c8,0x4361c8,0x4421c8,0x4461c8,0x4561c8] else [0x4621c8,0x6903281900c6,0x7503281900c6,0x7503481940c8,0x69032819008a,0x7503481940c6,0x69032818c08a,0x69032818c04a,0x7503681940c6,0x75032818c08a,0x75032818c04a,0x65031811404a,0x75034819404a,0xe483a41b20d10650314112049,0xe483a41b20d1065031c112049,0xe483a41b20ca0638314112049]) else (if page<92 then [0xe483a41a20ca0638314112049,0xe483641a20ca0638314112049,0xe483a41b20d1065031c18a049,0x7d03a81b40ca,0x43a1ca,0x4421ca,0x44e1ca,0x4561ca,0x4621ca,0x6e034019c0cc,0x76034019c0cc,0x68033819804c,0x76037019c0cc,0x6e033819804c,0x76033819804c,0x7603701a00cc] else (if page<93 then [0x6e034019804c,0x76034019804c,0xe583ac1b60cf066030c11604b,0xe583ac1b60cd066030c11604b,0xe583ac19e0cd066030c11604b,0xe5836c19e0cd066030c11604b,0x69034019c0cc,0x44a1cc,0x44e1cc,0x4621cc,0x6903381980c6,0x69033819808e,0x67033018c08e,0x69033818c08e,0x69033818c04e,0x69033811c04e] else [0x67031811c04e,0xe683b41ba0d1067031411a04d,0xe683b41ba0ce065831411a04d,0xe683b41ba0d1067032c11a04d,0xe683b41ba0d1067032c18a04d,0x43e1ce,0x44e1ce,0x690340198090,0x7003481a0090,0x7003401980c8,0x7803401980c8,0x680330190090,0x7803801a00cc,0x700340198090,0x780340198050,0x7803801a00c8])))) else (if page<99 then (if page<96 then (if page<95 then [0x700340190090,0x780340190090,0xe783bc1be0d0065831c11e04f,0xe783bc1be0d1068031c11e04f,0xe783bc1be0d1068032c11e04f,0xe783bc1a20d0065831c11e04f,0xe7837c1a20d0065831c11e04f,0xe783bc1be0d1068032c18e04f,0x7103801a40d0,0x8003c01c00d0,0x4421d0,0x4621d0,0x69034019c0ca,0x7103481a00ce,0x7903481a00ce,0x69034019c092] else [0x7103481a00ca,0x7903481a00ca,0x690340194092,0x7903881a40d0,0x7103481a0092,0x7103481a0052,0x71034819c0ca,0x79034819c0ca,0x690338194092,0x7903881a40ce,0x71034819c092,0x79034819c092,0x7903881a40ca,0x710348194092,0x710348194052,0x7903881a4092]) else (if page<97 then [0x7903881a4052,0x710348124052,0xe883c41c20d20678334122051,0xe883c41a40cf0668324122051,0x43a1d2,0x4421d2,0x44a1d2,0x44e1d2,0x4561d2,0x4621d2,0x6e03601ac0d4,0x7a03601ac0d4,0x6c03581a8054,0x7a03701ac0d4,0x6e03581a8054,0x7a03581a8054] else (if page<98 then [0x7a03701b00d4,0x6e03601a8054,0x7a03601a8054,0xe983cc1b60d706a030c126053,0xe983cc1b60d506a030c126053,0xe983cc1ae0d506a030c126053,0xe9836c1ae0d506a030c126053,0x6d03601ac0d4,0x7c03d01b00d4,0x4361d4,0x4461d4,0x4521d4,0x4561d4,0x4621d4,0x6f03581a8096,0x7b03581a80c6] else [0x6b035018c096,0x6b035018c056,0x7b03581a8096,0x7b035818c096,0x6b031812c056,0xea83d41ba0d906b031412a055,0xea83d41ba0d6069831412a055,0xea83d41b20d6069831412a055,0xea83d41ba0d906b034c12a055,0xea83741b20d6069831412a055,0xea83d41ba0d906b034c18a055,0xea83d41ba0d906b034c18a095,0x4561d6,0x4621d6,0x7c03681b0098,0x7003601a80c8]))) else (if page<102 then (if page<100 then [0x7c03801b00d4,0x7003601a8098,0x7c03601a80c8,0x6c0350190098,0x7c03601a8098,0x7c03601a8058,0x7c03801b00c8,0x700360190098,0x7c03801b0098,0x7c03801b0058,0x700360130058,0x7c0360190098,0x7c0360190058,0x6c0320130058,0x7c0360130058,0xeb83dc1be0d8069831c12e057] else (if page<101 then [0xeb83dc1be0d906c031c12e057,0xeb83dc1b20d8069831c12e057,0xeb83dc1be0d906c034c12e057,0xeb837c1b20d8069831c12e057,0xeb83dc1be0d906c034c18e057,0xeb83dc1be0d906c034c18e097,0x7103801b40d8,0x7d03e01b40d8,0x8003e01c00d8,0x7103681b00d6,0x6d03601ac0ca,0x7d03681b00d6,0x6d03601ac09a,0x7103681b00ca,0x7d03881b40d8,0x7103681b009a] else [0x7103681b005a,0x7d03681b00ca,0x6d036019409a,0x7d03681b009a,0x7103681ac0ca,0x7d03881b40d6,0x7103681ac09a,0x7d03681ac0ca,0x6d035819409a,0x7d03681ac09a,0x7d03881b40ca,0x71036819409a,0x71036819405a,0x7d03881b409a,0x71036813405a,0x7d036819409a])) else (if page<103 then [0x6f03701a809c,0x7003701a809c,0x6e035019809c,0x7e03701a809c,0xed83ec1be0dd06e034c19605b,0x44a1dc,0x4521dc,0x4561dc,0x4621dc,0x7f03881bc0dc,0x7f03781b80d6,0x7f03781b80ce,0x7f03881bc0d6,0x7f03881bc0ce,0x7f03881bc09e,0x7f03781ac0ce] else (if page<104 then [0x7f03781ac09e,0x7f037819c09e,0x7103801b80d8,0x7103801b80d0,0x8003881c00dc,0x7103801b00d0,0x8003881c00d8,0x7103801b00a0,0x7103801b0060,0x8003881c00d0,0x7103801a00a0,0x7103801a0060,0x8003881c00a0,0x8003881c0060,0x7003701b00d0,0x8003801b80d8] else [0x8003801b80d0,0x8003801b00d0,0x7003601a00a0,0x7003601a0060,0x8003801b00a0,0x8003801b0060,0x8003801a0060,0xef83fc1c00db06b833c13e05f,0xef83fc1c20e006d833c13e05f,0x4621e0,0x7103801bc0a2,0x7103801bc062,0x7103801b40a2,0x7103801b4062,0x7103801a40a2,0x7103801a4062]))))) else (if page<115 then (if page<110 then (if page<107 then (if page<106 then [0x8103881c00a2,0x710380144062,0x7103781b40a2,0x7103781a4062,0x710378144062,0x7103681a40a2,0x7103681a4062,0x710368144062,0x8103881a4062,0x710348144062,0x810388144062,0xf084041c40dd06c8344142061,0xf084041c40df06c8344142061,0xf084041c40df06e8344142061,0xf084041c40df06e8364142061,0xf083881be0dd06c8344142061] else [0xf084041c40df06e83641a2061,0xf084041c40df06e83641a20a1,0x44a1e2,0x4521e2,0x4561e2,0x4621e2,0x7603981c8064,0x7603a01c8064,0x7a03a01c8064,0x7a03b01c8064,0xf183cc1d60e707283901860a3,0x4361e4,0x43e1e4,0x4461e4,0x44e1e4,0x45a1e4]) else (if page<108 then [0x4621e4,0x7b03a81cc0e4,0x7503981c80c6,0x7503981c80a6,0x73039018c0a6,0xf283d41da0e9073031414a065,0x43a1e6,0x44e1e6,0x45a1e6,0x4621e6,0x7803a81d00e4,0x7c03a81d00e4,0x7503a01c80c8,0x7c03c01d00e4,0x7803a01c80c8,0x7c03a01c80c8] else (if page<109 then [0x7c03a01c80a8,0x7403901900a8,0xf383dc1de0e9074031c14e067,0x45a1e8,0x4621e8,0x7d03c81d40e8,0x7903a81d00aa,0x7d03a81d00ca,0x7d03a81d00aa,0x7503a01940aa,0x7d03c81d40e6,0x7903a81cc0aa,0x7d03a81cc0ca,0x7d03a81cc0aa,0x7503981940aa,0x7d03c81d40ca] else [0x7d03c81d40aa,0x7903a81940aa,0x7903a819406a,0x7903a815406a,0x7d03a81940aa,0x7d03a819406a,0x7d03a815406a,0x75032815406a,0xf483e41e20ea0738394192069,0x4421ea,0x4621ea,0x7703b01c80cc,0x7803b01c80cc,0x7803b01c80ac,0x7e03b01c80ac,0x7603901980ac]))) else (if page<112 then (if page<111 then [0xf583ec1de0ed076032c15606b,0x43e1ec,0x44a1ec,0x45a1ec,0x4621ec,0x7f03c81dc0ec,0x7f03b81d80ce,0x7f03b81d80ae,0x7f03c81dc0ce,0x7f03c81dc0ae,0x7f03b81cc0ce,0x7f03b81cc0ae,0x7f03b819c0ae,0xf683c41dc0eb072833415a06d,0x44a1ee,0x8003c81e00ec] else [0x7903c01d80d0,0x7903c01d80b0,0x8003c81e00e8,0x7903c01d00d0,0x7903c01d00b0,0x8003c81e00d0,0x8003c81e00b0,0x7903c01a00b0,0x8003c01d80d0,0x8003c01d80b0,0x7803b01a00b0,0x8003c01d00d0,0x8003c01d00b0,0x7803a01a00b0,0x8003c01a00b0,0x8003c01a0070]) else (if page<113 then [0x8003c0160070,0x780340160070,0xf783c41e00eb073833c15e06f,0xf783fc1e20f0075839c19e06f,0x44a1f0,0x45a1f0,0x4621f0,0x7903c01d4072,0x7903b81d4072,0x7903a81a4072,0x7903a8164072,0xf884041e40ef07683a41a20b1,0x4621f2,0x7c03d81e80e4,0x7b03d01c80b4,0x7e03e01e80e4] else (if page<114 then [0x7c03d01c80d4,0x7c03d01c80b4,0x7e03d01c80d4,0x7e03d01c80b4,0x7a03901a80b4,0xf983ec1ee0f507a034c166073,0x43e1f4,0x4461f4,0x4521f4,0x4621f4,0x7f03e81ec0f4,0x7f03d81e80d6,0x7f03d81e80b6,0x7f03e81ec0e6,0x7f03e81ec0d6,0x7f03e81ec0b6] else [0x7f03d81cc0d6,0x7f03d81cc0b6,0x7f03d81ac0b6,0xfa83e41ec0f3072835416a075,0x43a1f6,0x8003e81f00f4,0x7d03e01e80d8,0x7d03e01e80b8,0x8003e81f00e8,0x8003e81f00d8,0x8003e81f00b8,0x8003e81f0078,0x7d03e01d00d8,0x7d03e01d00b8,0x7d03e01b00b8,0x7d03e01b0078])))) else (if page<120 then (if page<117 then (if page<116 then [0x7d03e0170078,0x8003e01e80d8,0x8003e01e80b8,0x7c03d01b00b8,0x8003e01d00d8,0x8003e01d00b8,0x8003e01b00b8,0x8003e01b0078,0x8003e0170078,0x7c03a01b00b8,0x7c0360170078,0xfb83fc1f00f3073835c16e077,0xfb83fc1f20f8073835c16e077,0xfb83e41f00f3073835c16e077,0xfb83fc1f20f8079835c16e077,0xfb83fc1f20f8079839c16e077] else [0xfb83fc1f20f8079839c1ae077,0x4421f8,0x4521f8,0x45a1f8,0x4621f8,0x7d03e01ec0ea,0x7d03e01ec0ba,0x8103e81f00ea,0x7d03e01d40da,0x7d03e01d40ba,0x7d03e01d407a,0x7d03e01b407a,0x7d03d81d407a,0xfc84041f40f50748364172079,0xfc84041f40f70748364172079,0xfc83e81ee0f50748364172079]) else (if page<118 then [0xfc84041f40f707a8364172079,0xfc84041f40f707a83a4172079,0xfc84041f40f707a83a41b2079,0xfc84041f40f707a83a41b20b9,0x4421fa,0x4521fa,0x4621fa,0x8003f81f80f4,0x8003f81f80ec,0x8003f81f80dc,0x8003f81f80bc,0x7f03f01e80dc,0x7f03f01e80bc,0x7f03f01d80dc,0x7f03f01d80bc,0xfd83fc1f80f3075836c17607b] else (if page<119 then [0x44a1fc,0x4521fc,0x45a1fc,0x4621fc,0x8103f81f807e,0x7f03f01ec07e,0x7f03f01dc07e,0x7f03f01bc07e,0x7f03f017c07e,0x8103f81ec07e,0x8103f81dc07e,0x8103f81bc07e,0x8103f817c07e,0x7f03d81dc07e,0x7f03d81bc07e,0x7f03d817c07e] else [0x7f03b81bc07e,0x7f03b817c07e,0x7f037817c07e,0xfe84041fc0fb07a83b41ba0bd,0x43a1fe,0x43e1fe,0x44a1fe,0x4521fe,0x45a1fe,0x4621fe,0x8003f01f00e0,0x8003f01f00c0,0x8003f01e00e0,0x8003e01e00e0,0x8003e01c00c0,0x8003e01c0080]))) else (if page<123 then (if page<121 then [0x8003e0180080,0xff84001f60f7077837c17e07f,0xff84042000f7077837c17e07f,0xff84042000fb077837c17e07f,0xff84042000fb07b837c17e07f,0xff84042000fb07b83bc17e07f,0xff84042000fb07b83bc1be07f,0xff84042000fb07b83bc1be0bf,0x436200,0x462200,0x8104001fc0fa,0x8104001fc0f2,0x8104001fc0e2,0x8103f81f40f2,0x8103f81f40e2,0x8103f81e40e2] else (if page<122 then [0x1578aa454e2a114f8a6452228f1448a1c50a28314089fc4fa27b13c89dc4ea27113789a44ce26513189844be25d12d89644ae255128892448e24512088fc47a239,0x474009,0x474089,0x47c00d,0x47c08d,0x48000f,0x48008f,0x484091,0x48c015,0x48c095,0x490017,0x490097,0x494019,0x494099,0x4a4021,0x4a40a1] else [0x4ac025,0x4ac0a5,0x4b0027,0x4b00a7,0x4b4029,0x4b802b,0x4b80ab,0x4bc02d,0x4c002f,0x4c40b1,0x4c8033,0x4c80b3,0x4cc0b5,0x4d00b7,0x4d4039,0x4d40b9])) else (if page<124 then [0x4e003f,0x4e00bf,0x4e4041,0x4e40c1,0x4ec045,0x4ec0c5,0x4f0047,0x4f00c7,0x4f4049,0x4f40c9,0x4f804b,0x4f80cb,0x4fc04d,0x4fc0cd,0x50004f,0x5000cf] else (if page<125 then [0x504051,0x508053,0x5080d3,0x50c055,0x50c0d5,0x510057,0x5100d7,0x5140d9,0x52005f,0x5200df,0x524061,0x5240e1,0x534069,0x5340e9,0x54006f,0x5400ef] else [0x5440f1,0x550077,0x5500f7,0x554079,0x5540f9,0x56007f,0x5600ff,0x7102280c400a,0x7902280e400a,0x7d02280f400a,0x5a023806800e,0x6802380a000e,0x7102380c400e,0x7902380e400e,0x80023810000e,0x490240024010])))))) else (if page<147 then (if page<136 then (if page<131 then (if page<128 then (if page<127 then [0x67024009c010,0x7102400c4010,0x800240100010,0x4b024802c012,0x4c0248030012,0x4d0248034012,0x53024804c012,0x57024805c012,0x580248060012,0x5b024806c012,0x63024808c012,0x640248090012,0x650248094012,0x660248098012,0x67024809c012,0x6802480a0012] else [0x6a02480a8012,0x6c02480b0012,0x7002480c0012,0x7102480c4012,0x7802480e0012,0x7902480e4012,0x7d02480f4012,0x800248100012,0x63025808c016,0x650258094016,0x67025809c016,0x7102580c4016,0x7902580e4016,0x7d02580f4016,0x800258100016,0x7102600c4018]) else (if page<129 then [0x7d02600f4018,0x800260100018,0x53026804c01a,0x54026805001a,0x55026805401a,0x57026805c01a,0x5b026806c01a,0x60026808001a,0x64026809001a,0x65026809401a,0x67026809c01a,0x6b02680ac01a,0x7002680c001a,0x7102680c401a,0x7502680d401a,0x7902680e401a] else (if page<130 then [0x7c02680f001a,0x7d02680f401a,0x80026810001a,0x6b02880ac022,0x7902880e4022,0x67029809c026,0x6a02980a8026,0x7102980c4026,0x7902980e4026,0x7d02980f4026,0x800298100026,0x7102a00c4028,0x7d02a00f4028,0x8002a0100028,0x5602a805802a,0x5b02a806c02a] else [0x6502a809402a,0x6a02a80a802a,0x7102a80c402a,0x7902a80e402a,0x7d02a80f402a,0x8002a810002a,0x7902b00e402c,0x8002b010002c,0x5b02b806c02e,0x6b02b80ac02e,0x7902b80e402e,0x7d02b80f402e,0x6502c0094030,0x6702c009c030,0x6b02c00ac030,0x7102c00c4030]))) else (if page<133 then (if page<132 then [0x7902c00e4030,0x7102c80c4032,0x7d02c80f4032,0x8002c8100032,0x6502d0094034,0x6a02d00a8034,0x6b02d00ac034,0x7102d00c4034,0x7902d00e4034,0x7d02d00f4034,0x8002d0100034,0x6702d809c036,0x6b02d80ac036,0x6c02d80b0036,0x7102d80c4036,0x7902d80e4036] else [0x7c02d80f0036,0x7d02d80f4036,0x8002d8100036,0x6402e0090038,0x6a02e00a8038,0x7902e00e4038,0x7d02e00f4038,0x8002e0100038,0x6a02e80a803a,0x6b02e80ac03a,0x7102e80c403a,0x7902e80e403a,0x67030009c040,0x6a03000a8040,0x6b03000ac040,0x7103000c4040]) else (if page<134 then [0x7903000e4040,0x7d03000f4040,0x6a03180a8046,0x7103180c4046,0x7903180e4046,0x7d03180f4046,0x800318100046,0x67032009c048,0x7103200c4048,0x7903200e4048,0x7d03200f4048,0x66032809804a,0x67032809c04a,0x6a03280a804a,0x6b03280ac04a,0x6c03280b004a] else (if page<135 then [0x7103280c404a,0x7903280e404a,0x7c03280f004a,0x7d03280f404a,0x80032810004a,0x6a03300a804c,0x6b03300ac04c,0x7103300c404c,0x7903300e404c,0x7d03300f404c,0x80033010004c,0x6a03380a804e,0x6b03380ac04e,0x7003380c004e,0x7103380c404e,0x7803380e004e] else [0x7903380e404e,0x7d03380f404e,0x80033810004e,0x6a03400a8050,0x6b03400ac050,0x6c03400b0050,0x7103400c4050,0x7903400e4050,0x7d03400f4050,0x800340100050,0x6b03480ac052,0x7d03480f4052,0x7103500c4054,0x7903500e4054,0x7d03500f4054,0x800350100054])))) else (if page<141 then (if page<138 then (if page<137 then [0x7003580c0056,0x7103580c4056,0x7503580d4056,0x7903580e4056,0x7d03580f4056,0x800358100056,0x7103600c4058,0x7903600e4058,0x7d03600f4058,0x800360100058,0x7103800c4060,0x7903800e4060,0x7d03800f4060,0x7503880d4062,0x7803880e0062,0x7903880e4062] else [0x7c03880f0062,0x7d03880f4062,0x800388100062,0x7d03c00f4070,0x7c03c80f0072,0x7d03c80f4072,0x8003c8100072,0x8003e810007a,0x2b411802d,0x2bc05e00c,0x2bc11802f,0x2dc06e00c,0x2dc118037,0x30408200c,0x304118041,0x324118049]) else (if page<139 then [0x33409a00c,0x3840c200c,0x3fc11807f,0x264032014,0x2bc05e014,0x2d406a014,0x2dc128037,0x304082014,0x304128041,0x3540aa014,0x354128055,0x608264082019,0x2a4148029,0x2b414802d,0x2bc05e024,0x2bc14802f] else (if page<140 then [0x2d406a024,0x2d4148035,0x2dc06e024,0x2dc148037,0x304082024,0x304148041,0x324092024,0x324148049,0x384148061,0x6082a4082029,0x6482a4092029,0x6b82a40ae029,0x7082a40c2029,0x7c82a40f2029,0x7f82a40fe029,0x6082b408202d] else [0x7082b40c202d,0x5b82bc06e02f,0x6082bc08202f,0x2bc08802f,0x6682bc09a02f,0x6782bc09e02f,0x7082bc0c202f,0x7f82bc0fe02f,0x6082d4082035,0x6a82d40aa035,0x6b82d40ae035,0x6082dc082037,0x2dc088037,0x31016e037,0x6482dc092037,0x6682dc09a037]))) else (if page<144 then (if page<142 then [0x6782dc09e037,0x6a82dc0aa037,0x6b82dc0ae037,0x7082dc0c2037,0x7f82dc0fe037,0x304088041,0x310182041,0x648304092041,0x66830409a041,0x67830409e041,0x6a83040aa041,0x6b83040ae041,0x7083040c2041,0x7c83040f2041,0x7f83040fe041,0x324092044] else (if page<143 then [0x324188049,0x33409a044,0x33418804d,0x33c18804f,0x3540aa044,0x354188055,0x35c0ae044,0x3840c2044,0x384188061,0x67832409e049,0x7083240c2049,0x7c83240f2049,0x7f83240fe049,0x6a83340aa04d,0x6b833c0ae04f,0x7f833c0fe04f] else [0x70835c0c2057,0x7c835c0f2057,0x7f835c0fe057,0x7f83e40fe079,0x23400c,0x26c00c,0x27000c,0x29400c,0x29c00c,0x2a000c,0x2ac00c,0x2c400c,0x2e400c,0x2f400c,0x30000c,0x33408c])) else (if page<145 then [0x35408c,0x35c08c,0x36008c,0x36c08c,0x39408c,0x3c408c,0x3e408c,0x3f408c,0x40008c,0x234014,0x26c014,0x270014,0x294014,0x2ac014,0x2b0014,0x2c4014] else (if page<146 then [0x2e4014,0x2f4014,0x300014,0x35c094,0x36c094,0x370094,0x394094,0x3ac094,0x3c4094,0x3f4094,0x400094,0x588132019,0x26c024,0x270024,0x294024,0x29c024] else [0x2ac024,0x2c4024,0x2e4024,0x2f4024,0x300024,0x3540a4,0x35c0a4,0x3600a4,0x36c0a4,0x3700a4,0x3c40a4,0x3f40a4,0x4000a4,0x5c8152029,0x5e8152029,0x7e8152029]))))) else (if page<158 then (if page<152 then (if page<149 then (if page<148 then [0x800152029,0x78815a02d,0x7e815a02d,0x52815e02f,0x5c815e02f,0x78815e02f,0x80015e02f,0x46816e037,0x58816e037,0x72816e037,0x73816e037,0x75816e037,0x80016e037,0x420182041,0x448182041,0x468182041] else [0x478182041,0x480182041,0x4b8182041,0x4d8182041,0x4e0182041,0x4f0182041,0x528182041,0x538182041,0x540182041,0x558182041,0x560182041,0x588182041,0x598182041,0x5a0182041,0x5b0182041,0x5c8182041]) else (if page<150 then [0x5d0182041,0x5e8182041,0x5f8182041,0x600182041,0x618182041,0x620182041,0x648182041,0x668182041,0x678182041,0x680182041,0x6a8182041,0x6b8182041,0x6c0182041,0x6d8182041,0x6e0182041,0x6f0182041] else (if page<151 then [0x728182041,0x738182041,0x740182041,0x758182041,0x760182041,0x770182041,0x788182041,0x798182041,0x7a0182041,0x7b0182041,0x7c8182041,0x7d0182041,0x7e8182041,0x7f8182041,0x800182041,0x234044] else [0x26c044,0x270044,0x294044,0x29c044,0x2a0044,0x2ac044,0x2b0044,0x2c4044,0x2e4044,0x2f4044,0x300044,0x3540c4,0x35c0c4,0x3600c4,0x36c0c4,0x3940c4]))) else (if page<155 then (if page<153 then [0x39c0c4,0x3a00c4,0x3ac0c4,0x3b00c4,0x3c40c4,0x3e40c4,0x3f40c4,0x4000c4,0x468192049,0x538192049,0x588192049,0x5c8192049,0x600192049,0x6a8192049,0x6c0192049,0x800192049] else (if page<154 then [0x58819a04d,0x6d819a04d,0x58819e04f,0x5e819e04f,0x66819e04f,0x5881aa055,0x6a81aa055,0x5881ae057,0x5c81ae057,0x6d81ae057,0x7881ae057,0x4681c2061,0x5081c2061,0x5e81c2061,0x6a81c2061,0x6b81c2061] else [0x6d81c2061,0x7e81c2061,0x5881f2079,0x5281fe07f,0x7c81fe07f,0xad410a005,0x6f62b6,0x73e37c,0x7863a0,0xaec11600b,0x7ce2bc,0xfa47882bc,0x8163e8,0x81a3ea,0xafc11e00f,0x85e40c])) else (if page<156 then [0x86240e,0x10cc81c2c0,0x8a6430,0x8aa432,0x8ae434,0xb0c126013,0x11e48a82c4,0x11ec8ac2c4,0x11f48b02c4,0x93a47a,0x93e47c,0x94247e,0xb1c12e017,0x98249e,0x9864a0,0x98a4a2] else (if page<157 then [0x13149402c8,0x9ca4c2,0x9ce4c4,0x9d24c6,0xa124e6,0xa164e8,0xa1a4ea,0xa5a50a,0xa5e50c,0xa6250e,0xb3c13e01f,0xaa252e,0xaaa532,0x1554a602d0,0xaea552,0xaf2556] else [0xb4c146023,0x166caec2d4,0x167caf42d4,0xb7e59c,0xb865a0,0xb5c14e027,0xbc65c0,0xbce5c4,0x17a4b882d8,0xc0e5e4,0xc165e8,0xc1a5ea,0xb6c15602b,0xc56608,0xc5e60c,0xc6260e])))) else (if page<163 then (if page<160 then (if page<159 then [0x18ccc1c2dc,0xc9e62c,0xca6630,0xcaa632,0xcae634,0xce6650,0xcee654,0xcf2656,0xcf6658,0xd2e674,0xd36678,0xd3a67a,0xd3e67c,0xb8c166033,0xd76698,0xd8269e] else [0x1b04d382e4,0xd866a0,0xdbe6bc,0xdca6c2,0xdce6c4,0xe066e0,0xe126e6,0xe166e8,0xba4172039,0x1ca4e082ea,0xe5a70a,0xe5e70c,0xbac17603b,0x1d3ce542ec,0x1d4ce5c2ec,0x1d54e602ec]) else (if page<161 then [0xbb417a03d,0x1dd4ea02ee,0xef2756,0x1de4ea82ee,0xbbc17e03f,0x1e6ceec2f0,0xf3a77a,0xbc4182041,0x1f04f382f2,0x1f0cf3c2f2,0xbcc186043,0x1f9cf842f4,0x1fa4f882f4,0x10167e8,0x101a7ea,0xbdc18e047] else (if page<162 then [0x106280e,0x20c50182f8,0x20cd01c2f8,0x10aa832,0x10ae834,0xbec19604b,0x10f2856,0x21f50b02fc,0x113a87a,0x114287e,0x118289e,0x118a8a2,0xc041a2051,0x11ca8c2,0x239d184302,0x23ad18c302] else [0xc0c1a6053,0x12128e6,0x12168e8,0x24351d0304,0x121e8ec,0x125a90a,0x125e90c,0x126290e,0x1266910,0x12a292e,0x12a6930,0x12aa932,0x12ae934,0xc241b2059,0x12ea952,0x12ee954]))) else (if page<166 then (if page<164 then [0x25dd2a430a,0x12f2956,0x12f6958,0xc2c1b605b,0x266d2ec30c,0x26752f030c,0x267d2f430c,0x26852f830c,0xc341ba05d,0x138299e,0x270533830e,0x270d33c30e,0x138a9a2,0x271534030e,0xc3c1be05f,0x13ca9c2] else (if page<165 then [0x13ce9c4,0x279d384310,0x13d29c6,0x14129e6,0x14169e8,0x141a9ea,0x145aa0a,0x145ea0c,0x1462a0e,0xc541ca065,0x14a6a30,0x294d45c316,0x14aaa32,0x2955460316,0x295d464316,0xc5c1ce067] else [0x14eea54,0x14f2a56,0x29e54a8318,0x14f6a58,0xc641d2069,0x1536a78,0x153aa7a,0x153ea7c,0x2a7d4f431a,0xc6c1d606b,0x1582a9e,0x2b0553831c,0x2b0d53c31c,0x2b1554031c,0xc741da06d,0x15caac2])) else (if page<167 then [0x15ceac4,0x2b9d58431e,0x15d2ac6,0x2ba558831e,0xc7c1de06f,0x1612ae6,0x1616ae8,0x161aaea,0x2c3d5d4320,0x165ab0a,0x165eb0c,0x1662b0e,0x1666b10,0xc8c1e6073,0x2d4d65c324,0x2d55660324] else (if page<168 then [0x16aeb34,0x2d5d664324,0xc941ea075,0x2de56a8326,0x16f6b58,0x2ded6ac326,0x2df56b0326,0xc9c1ee077,0x173eb7c,0x2e7d6f4328,0x1742b7e,0x2e856f8328,0x1786ba0,0x178aba2,0x17cebc4,0x17d2bc6] else [0x1816be8,0x181abea,0x185ec0c,0x1862c0e,0xcc4202081,0x18aac32,0x3155860332,0xc56]))))))))
    let code := pg[k]?.getD 0
    ((List.range 40).foldl (fun (st : Nat × Nat) _ =>
      if st.1 == 0 then st else (st.1 >>> 13, st.2 ||| (1 <<< ((st.1 &&& 8191) - 1)))) (code, 0)).2)

theorem coord (q : Word 6) (x : Nat) (b : x < 64) :
    pack q = x ↔ q = (fun i : Fin 6 => x.testBit i.val) := by
  constructor
  · intro e; funext i; rw [← e, pack_bit]
  intro e; obtain ⟨v, h⟩ := recover x b; rw [← h] at e ⊢; simp only [pack_bit] at e; rw [e]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg0 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 0 ≤ i) (hhi : i < 16) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (portPin h 0 0 (sub (by decide)) (by decide))
  · exact (portPin h 0 1 (sub (by decide)) (by decide))
  · exact (portPin h 12 0 (sub (by decide)) (by decide))
  · exact (portPin h 12 1 (sub (by decide)) (by decide))
  · exact (portPin h 48 0 (sub (by decide)) (by decide))
  · exact (portPin h 48 1 (sub (by decide)) (by decide))
  · exact (portPin h 61 0 (sub (by decide)) (by decide))
  · exact (portPin h 61 1 (sub (by decide)) (by decide))
  · exact (up h hv1 hv2 1 [2, 3, 65] (by decide))
  · exact (up h hv1 hv2 1 [2, 5, 65] (by decide))
  · exact (up h hv1 hv2 1 [3, 5, 65] (by decide))
  · exact (low h hv1 hv2 1 [2, 3, 5, 9, 17, 33] (by decide))
  · exact (cycle h hv1 hv2 [1, 2, 65, 66] (by decide))
  · exact (cycle h hv1 hv2 [1, 3, 65, 67] (by decide))
  · exact (bitC h hv1 hv2 0 0 0 (by decide))
  · exact (conC h hv1 hv2 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg1 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 16 ≤ i) (hhi : i < 32) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 0 0 1 (by decide))
  · exact (conC h hv1 hv2 1 (by decide))
  · exact (bitC h hv1 hv2 0 0 2 (by decide))
  · exact (conC h hv1 hv2 2 (by decide))
  · exact (bitC h hv1 hv2 0 0 3 (by decide))
  · exact (conC h hv1 hv2 3 (by decide))
  · exact (bitC h hv1 hv2 0 0 4 (by decide))
  · exact (conC h hv1 hv2 4 (by decide))
  · exact (bitC h hv1 hv2 0 0 5 (by decide))
  · exact (conC h hv1 hv2 5 (by decide))
  · exact (up h hv1 hv2 2 [1, 4, 6] (by decide))
  · exact (up h hv1 hv2 2 [1, 4, 10] (by decide))
  · exact (up h hv1 hv2 2 [1, 4, 18] (by decide))
  · exact (up h hv1 hv2 2 [1, 4, 34] (by decide))
  · exact (up h hv1 hv2 2 [1, 6, 10] (by decide))
  · exact (up h hv1 hv2 2 [1, 6, 18] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg2 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 32 ≤ i) (hhi : i < 48) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 32 ∨ i = 33 ∨ i = 34 ∨ i = 35 ∨ i = 36 ∨ i = 37 ∨ i = 38 ∨ i = 39 ∨ i = 40 ∨ i = 41 ∨ i = 42 ∨ i = 43 ∨ i = 44 ∨ i = 45 ∨ i = 46 ∨ i = 47 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 2 [1, 6, 34] (by decide))
  · exact (up h hv1 hv2 2 [1, 10, 18] (by decide))
  · exact (up h hv1 hv2 2 [1, 10, 34] (by decide))
  · exact (up h hv1 hv2 2 [1, 18, 34] (by decide))
  · exact (up h hv1 hv2 3 [4, 1, 7] (by decide))
  · exact (up h hv1 hv2 3 [4, 1, 11] (by decide))
  · exact (up h hv1 hv2 3 [4, 1, 35] (by decide))
  · exact (up h hv1 hv2 3 [1, 7, 11] (by decide))
  · exact (up h hv1 hv2 3 [1, 7, 19] (by decide))
  · exact (up h hv1 hv2 3 [1, 7, 35] (by decide))
  · exact (up h hv1 hv2 3 [1, 11, 19] (by decide))
  · exact (up h hv1 hv2 3 [1, 11, 35] (by decide))
  · exact (up h hv1 hv2 3 [1, 19, 35] (by decide))
  · exact (low h hv1 hv2 3 [4, 7, 11, 19, 35, 67] (by decide))
  · exact (bitC h hv1 hv2 2 0 1 (by decide))
  · exact (bitC h hv1 hv2 2 0 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg3 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 48 ≤ i) (hhi : i < 64) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 48 ∨ i = 49 ∨ i = 50 ∨ i = 51 ∨ i = 52 ∨ i = 53 ∨ i = 54 ∨ i = 55 ∨ i = 56 ∨ i = 57 ∨ i = 58 ∨ i = 59 ∨ i = 60 ∨ i = 61 ∨ i = 62 ∨ i = 63 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 4 [3, 8, 12] (by decide))
  · exact (up h hv1 hv2 4 [3, 8, 36] (by decide))
  · exact (up h hv1 hv2 4 [3, 12, 20] (by decide))
  · exact (up h hv1 hv2 4 [3, 12, 36] (by decide))
  · exact (up h hv1 hv2 4 [3, 20, 36] (by decide))
  · exact (up h hv1 hv2 4 [2, 8, 12] (by decide))
  · exact (up h hv1 hv2 4 [2, 8, 36] (by decide))
  · exact (up h hv1 hv2 4 [2, 12, 36] (by decide))
  · exact (up h hv1 hv2 4 [8, 12, 20] (by decide))
  · exact (up h hv1 hv2 4 [8, 12, 36] (by decide))
  · exact (up h hv1 hv2 4 [8, 12, 68] (by decide))
  · exact (up h hv1 hv2 4 [8, 20, 36] (by decide))
  · exact (up h hv1 hv2 4 [8, 36, 68] (by decide))
  · exact (up h hv1 hv2 4 [12, 20, 36] (by decide))
  · exact (up h hv1 hv2 4 [12, 20, 68] (by decide))
  · exact (up h hv1 hv2 4 [12, 36, 68] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg4 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 64 ≤ i) (hhi : i < 80) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 64 ∨ i = 65 ∨ i = 66 ∨ i = 67 ∨ i = 68 ∨ i = 69 ∨ i = 70 ∨ i = 71 ∨ i = 72 ∨ i = 73 ∨ i = 74 ∨ i = 75 ∨ i = 76 ∨ i = 77 ∨ i = 78 ∨ i = 79 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 4 [3, 2, 12, 20, 36, 68] (by decide))
  · exact (cycle h hv1 hv2 [4, 8, 12, 16] (by decide))
  · exact (bitC h hv1 hv2 3 0 0 (by decide))
  · exact (up h hv1 hv2 5 [6, 1, 13] (by decide))
  · exact (up h hv1 hv2 5 [7, 1, 13] (by decide))
  · exact (up h hv1 hv2 5 [1, 13, 21] (by decide))
  · exact (up h hv1 hv2 5 [1, 13, 37] (by decide))
  · exact (up h hv1 hv2 6 [8, 2, 14] (by decide))
  · exact (up h hv1 hv2 6 [8, 2, 22] (by decide))
  · exact (up h hv1 hv2 6 [8, 2, 38] (by decide))
  · exact (up h hv1 hv2 6 [8, 14, 38] (by decide))
  · exact (up h hv1 hv2 6 [8, 14, 70] (by decide))
  · exact (up h hv1 hv2 6 [8, 22, 38] (by decide))
  · exact (up h hv1 hv2 6 [8, 22, 70] (by decide))
  · exact (up h hv1 hv2 6 [8, 38, 70] (by decide))
  · exact (up h hv1 hv2 6 [2, 14, 38] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg5 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 80 ≤ i) (hhi : i < 96) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 80 ∨ i = 81 ∨ i = 82 ∨ i = 83 ∨ i = 84 ∨ i = 85 ∨ i = 86 ∨ i = 87 ∨ i = 88 ∨ i = 89 ∨ i = 90 ∨ i = 91 ∨ i = 92 ∨ i = 93 ∨ i = 94 ∨ i = 95 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 6 [14, 22, 38] (by decide))
  · exact (up h hv1 hv2 6 [22, 38, 70] (by decide))
  · exact (low h hv1 hv2 6 [5, 2, 14, 22, 38, 70] (by decide))
  · exact (cycle h hv1 hv2 [6, 8, 22, 24] (by decide))
  · exact (cycle h hv1 hv2 [6, 8, 70, 72] (by decide))
  · exact (bitC h hv1 hv2 5 0 0 (by decide))
  · exact (bitC h hv1 hv2 5 0 3 (by decide))
  · exact (up h hv1 hv2 7 [8, 3, 23] (by decide))
  · exact (up h hv1 hv2 7 [8, 3, 39] (by decide))
  · exact (up h hv1 hv2 7 [8, 15, 39] (by decide))
  · exact (up h hv1 hv2 7 [8, 23, 39] (by decide))
  · exact (up h hv1 hv2 7 [8, 39, 71] (by decide))
  · exact (up h hv1 hv2 7 [23, 39, 71] (by decide))
  · exact (low h hv1 hv2 7 [5, 3, 15, 23, 39, 71] (by decide))
  · exact (cycle h hv1 hv2 [7, 8, 23, 24] (by decide))
  · exact (bitC h hv1 hv2 6 0 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg6 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 96 ≤ i) (hhi : i < 112) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 96 ∨ i = 97 ∨ i = 98 ∨ i = 99 ∨ i = 100 ∨ i = 101 ∨ i = 102 ∨ i = 103 ∨ i = 104 ∨ i = 105 ∨ i = 106 ∨ i = 107 ∨ i = 108 ∨ i = 109 ∨ i = 110 ∨ i = 111 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 6 0 2 (by decide))
  · exact (up h hv1 hv2 8 [7, 6, 4] (by decide))
  · exact (up h hv1 hv2 8 [7, 6, 16] (by decide))
  · exact (up h hv1 hv2 8 [7, 6, 24] (by decide))
  · exact (up h hv1 hv2 8 [7, 4, 16] (by decide))
  · exact (up h hv1 hv2 8 [7, 4, 24] (by decide))
  · exact (up h hv1 hv2 8 [7, 4, 72] (by decide))
  · exact (up h hv1 hv2 8 [7, 16, 24] (by decide))
  · exact (up h hv1 hv2 8 [7, 24, 72] (by decide))
  · exact (up h hv1 hv2 8 [6, 4, 16] (by decide))
  · exact (up h hv1 hv2 8 [6, 4, 24] (by decide))
  · exact (up h hv1 hv2 8 [6, 4, 72] (by decide))
  · exact (up h hv1 hv2 8 [6, 16, 24] (by decide))
  · exact (up h hv1 hv2 8 [6, 16, 72] (by decide))
  · exact (up h hv1 hv2 8 [6, 24, 72] (by decide))
  · exact (up h hv1 hv2 8 [4, 16, 24] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg7 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 112 ≤ i) (hhi : i < 128) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 112 ∨ i = 113 ∨ i = 114 ∨ i = 115 ∨ i = 116 ∨ i = 117 ∨ i = 118 ∨ i = 119 ∨ i = 120 ∨ i = 121 ∨ i = 122 ∨ i = 123 ∨ i = 124 ∨ i = 125 ∨ i = 126 ∨ i = 127 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 8 [4, 24, 40] (by decide))
  · exact (up h hv1 hv2 8 [16, 24, 72] (by decide))
  · exact (low h hv1 hv2 8 [7, 6, 4, 16, 40, 72] (by decide))
  · exact (cycle h hv1 hv2 [8, 16, 40, 48] (by decide))
  · exact (cycle h hv1 hv2 [8, 24, 40, 56] (by decide))
  · exact (up h hv1 hv2 9 [10, 13, 1] (by decide))
  · exact (up h hv1 hv2 9 [11, 13, 1] (by decide))
  · exact (up h hv1 hv2 9 [13, 1, 25] (by decide))
  · exact (up h hv1 hv2 9 [13, 1, 41] (by decide))
  · exact (up h hv1 hv2 10 [12, 14, 26] (by decide))
  · exact (up h hv1 hv2 10 [12, 14, 42] (by decide))
  · exact (up h hv1 hv2 10 [12, 2, 26] (by decide))
  · exact (up h hv1 hv2 10 [12, 2, 42] (by decide))
  · exact (up h hv1 hv2 10 [12, 26, 42] (by decide))
  · exact (up h hv1 hv2 10 [12, 26, 74] (by decide))
  · exact (up h hv1 hv2 10 [12, 42, 74] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg8 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 128 ≤ i) (hhi : i < 144) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 128 ∨ i = 129 ∨ i = 130 ∨ i = 131 ∨ i = 132 ∨ i = 133 ∨ i = 134 ∨ i = 135 ∨ i = 136 ∨ i = 137 ∨ i = 138 ∨ i = 139 ∨ i = 140 ∨ i = 141 ∨ i = 142 ∨ i = 143 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 10 [14, 2, 26] (by decide))
  · exact (up h hv1 hv2 10 [14, 26, 42] (by decide))
  · exact (up h hv1 hv2 10 [14, 26, 74] (by decide))
  · exact (up h hv1 hv2 10 [2, 26, 42] (by decide))
  · exact (up h hv1 hv2 10 [26, 42, 74] (by decide))
  · exact (low h hv1 hv2 10 [9, 14, 2, 26, 42, 74] (by decide))
  · exact (low h hv1 hv2 10 [9, 12, 14, 2, 42, 74] (by decide))
  · exact (low h hv1 hv2 10 [9, 12, 14, 2, 26, 74] (by decide))
  · exact (cycle h hv1 hv2 [10, 12, 26, 28] (by decide))
  · exact (cycle h hv1 hv2 [10, 12, 42, 44] (by decide))
  · exact (bitC h hv1 hv2 9 0 0 (by decide))
  · exact (bitC h hv1 hv2 9 0 2 (by decide))
  · exact (bitC h hv1 hv2 9 0 3 (by decide))
  · exact (bitC h hv1 hv2 9 0 4 (by decide))
  · exact (bitC h hv1 hv2 9 0 5 (by decide))
  · exact (up h hv1 hv2 11 [12, 15, 3] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg9 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 144 ≤ i) (hhi : i < 160) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 144 ∨ i = 145 ∨ i = 146 ∨ i = 147 ∨ i = 148 ∨ i = 149 ∨ i = 150 ∨ i = 151 ∨ i = 152 ∨ i = 153 ∨ i = 154 ∨ i = 155 ∨ i = 156 ∨ i = 157 ∨ i = 158 ∨ i = 159 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 11 [12, 15, 27] (by decide))
  · exact (up h hv1 hv2 11 [12, 15, 43] (by decide))
  · exact (up h hv1 hv2 11 [12, 3, 27] (by decide))
  · exact (up h hv1 hv2 11 [12, 3, 43] (by decide))
  · exact (up h hv1 hv2 11 [12, 27, 43] (by decide))
  · exact (up h hv1 hv2 11 [12, 27, 75] (by decide))
  · exact (up h hv1 hv2 11 [12, 43, 75] (by decide))
  · exact (up h hv1 hv2 11 [15, 3, 27] (by decide))
  · exact (up h hv1 hv2 11 [15, 27, 43] (by decide))
  · exact (up h hv1 hv2 11 [3, 27, 43] (by decide))
  · exact (up h hv1 hv2 11 [27, 43, 75] (by decide))
  · exact (low h hv1 hv2 11 [9, 15, 3, 27, 43, 75] (by decide))
  · exact (low h hv1 hv2 11 [12, 9, 15, 3, 43, 75] (by decide))
  · exact (cycle h hv1 hv2 [11, 12, 27, 28] (by decide))
  · exact (cycle h hv1 hv2 [11, 12, 43, 44] (by decide))
  · exact (cycle h hv1 hv2 [11, 27, 43, 59] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg10 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 160 ≤ i) (hhi : i < 176) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 160 ∨ i = 161 ∨ i = 162 ∨ i = 163 ∨ i = 164 ∨ i = 165 ∨ i = 166 ∨ i = 167 ∨ i = 168 ∨ i = 169 ∨ i = 170 ∨ i = 171 ∨ i = 172 ∨ i = 173 ∨ i = 174 ∨ i = 175 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 10 0 1 (by decide))
  · exact (bitC h hv1 hv2 10 0 3 (by decide))
  · exact (bitC h hv1 hv2 10 0 4 (by decide))
  · exact (bitC h hv1 hv2 10 0 5 (by decide))
  · exact (up h hv1 hv2 12 [11, 10, 16] (by decide))
  · exact (up h hv1 hv2 12 [11, 10, 28] (by decide))
  · exact (up h hv1 hv2 12 [11, 10, 44] (by decide))
  · exact (up h hv1 hv2 12 [11, 16, 44] (by decide))
  · exact (up h hv1 hv2 12 [11, 4, 44] (by decide))
  · exact (up h hv1 hv2 12 [11, 44, 76] (by decide))
  · exact (up h hv1 hv2 12 [10, 16, 28] (by decide))
  · exact (up h hv1 hv2 12 [10, 16, 44] (by decide))
  · exact (up h hv1 hv2 12 [10, 4, 44] (by decide))
  · exact (up h hv1 hv2 12 [16, 44, 76] (by decide))
  · exact (low h hv1 hv2 12 [10, 16, 4, 28, 44, 76] (by decide))
  · exact (low h hv1 hv2 12 [11, 16, 4, 28, 44, 76] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg11 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 176 ≤ i) (hhi : i < 192) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 176 ∨ i = 177 ∨ i = 178 ∨ i = 179 ∨ i = 180 ∨ i = 181 ∨ i = 182 ∨ i = 183 ∨ i = 184 ∨ i = 185 ∨ i = 186 ∨ i = 187 ∨ i = 188 ∨ i = 189 ∨ i = 190 ∨ i = 191 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 12 [11, 10, 4, 28, 44, 76] (by decide))
  · exact (low h hv1 hv2 12 [11, 10, 16, 28, 44, 76] (by decide))
  · exact (low h hv1 hv2 12 [11, 10, 16, 4, 44, 76] (by decide))
  · exact (low h hv1 hv2 12 [11, 10, 16, 4, 28, 76] (by decide))
  · exact (low h hv1 hv2 12 [11, 10, 16, 4, 28, 44] (by decide))
  · exact (cycle h hv1 hv2 [12, 16, 44, 48] (by decide))
  · exact (cycle h hv1 hv2 [12, 16, 76, 80] (by decide))
  · exact (cycle h hv1 hv2 [12, 28, 44, 60] (by decide))
  · exact (bitC h hv1 hv2 11 0 3 (by decide))
  · exact (bitC h hv1 hv2 11 0 4 (by decide))
  · exact (bitC h hv1 hv2 11 0 5 (by decide))
  · exact (up h hv1 hv2 13 [14, 15, 77] (by decide))
  · exact (up h hv1 hv2 13 [14, 29, 77] (by decide))
  · exact (up h hv1 hv2 13 [14, 45, 77] (by decide))
  · exact (up h hv1 hv2 13 [15, 29, 77] (by decide))
  · exact (up h hv1 hv2 13 [15, 45, 77] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg12 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 192 ≤ i) (hhi : i < 208) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 192 ∨ i = 193 ∨ i = 194 ∨ i = 195 ∨ i = 196 ∨ i = 197 ∨ i = 198 ∨ i = 199 ∨ i = 200 ∨ i = 201 ∨ i = 202 ∨ i = 203 ∨ i = 204 ∨ i = 205 ∨ i = 206 ∨ i = 207 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 13 [9, 29, 77] (by decide))
  · exact (up h hv1 hv2 13 [5, 29, 77] (by decide))
  · exact (low h hv1 hv2 13 [14, 15, 9, 5, 29, 45] (by decide))
  · exact (cycle h hv1 hv2 [13, 14, 77, 78] (by decide))
  · exact (cycle h hv1 hv2 [13, 15, 77, 79] (by decide))
  · exact (cycle h hv1 hv2 [13, 29, 77, 93] (by decide))
  · exact (cycle h hv1 hv2 [13, 45, 77, 109] (by decide))
  · exact (bitC h hv1 hv2 12 0 0 (by decide))
  · exact (bitC h hv1 hv2 12 0 1 (by decide))
  · exact (bitC h hv1 hv2 12 0 2 (by decide))
  · exact (bitC h hv1 hv2 12 0 3 (by decide))
  · exact (bitC h hv1 hv2 12 0 4 (by decide))
  · exact (bitC h hv1 hv2 12 0 5 (by decide))
  · exact (up h hv1 hv2 14 [13, 16, 10] (by decide))
  · exact (up h hv1 hv2 14 [13, 16, 6] (by decide))
  · exact (up h hv1 hv2 14 [13, 16, 46] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg13 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 208 ≤ i) (hhi : i < 224) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 208 ∨ i = 209 ∨ i = 210 ∨ i = 211 ∨ i = 212 ∨ i = 213 ∨ i = 214 ∨ i = 215 ∨ i = 216 ∨ i = 217 ∨ i = 218 ∨ i = 219 ∨ i = 220 ∨ i = 221 ∨ i = 222 ∨ i = 223 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 14 [13, 10, 6] (by decide))
  · exact (up h hv1 hv2 14 [13, 6, 30] (by decide))
  · exact (low h hv1 hv2 14 [16, 10, 6, 30, 46, 78] (by decide))
  · exact (bitC h hv1 hv2 13 0 0 (by decide))
  · exact (bitC h hv1 hv2 13 0 1 (by decide))
  · exact (bitC h hv1 hv2 13 0 2 (by decide))
  · exact (bitC h hv1 hv2 13 0 3 (by decide))
  · exact (bitC h hv1 hv2 13 0 4 (by decide))
  · exact (bitC h hv1 hv2 13 0 5 (by decide))
  · exact (up h hv1 hv2 15 [16, 13, 11] (by decide))
  · exact (up h hv1 hv2 15 [16, 13, 31] (by decide))
  · exact (up h hv1 hv2 15 [16, 13, 47] (by decide))
  · exact (up h hv1 hv2 15 [13, 11, 31] (by decide))
  · exact (up h hv1 hv2 15 [13, 11, 47] (by decide))
  · exact (up h hv1 hv2 15 [13, 7, 31] (by decide))
  · exact (up h hv1 hv2 15 [13, 7, 47] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg14 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 224 ≤ i) (hhi : i < 240) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 224 ∨ i = 225 ∨ i = 226 ∨ i = 227 ∨ i = 228 ∨ i = 229 ∨ i = 230 ∨ i = 231 ∨ i = 232 ∨ i = 233 ∨ i = 234 ∨ i = 235 ∨ i = 236 ∨ i = 237 ∨ i = 238 ∨ i = 239 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 15 [13, 31, 47] (by decide))
  · exact (low h hv1 hv2 15 [16, 11, 7, 31, 47, 79] (by decide))
  · exact (bitC h hv1 hv2 14 0 1 (by decide))
  · exact (bitC h hv1 hv2 14 0 2 (by decide))
  · exact (bitC h hv1 hv2 14 0 4 (by decide))
  · exact (bitC h hv1 hv2 14 0 5 (by decide))
  · exact (up h hv1 hv2 16 [15, 12, 8] (by decide))
  · exact (up h hv1 hv2 16 [15, 12, 32] (by decide))
  · exact (up h hv1 hv2 16 [15, 8, 48] (by decide))
  · exact (up h hv1 hv2 16 [14, 12, 8] (by decide))
  · exact (up h hv1 hv2 16 [14, 12, 32] (by decide))
  · exact (up h hv1 hv2 16 [14, 8, 48] (by decide))
  · exact (up h hv1 hv2 16 [14, 8, 80] (by decide))
  · exact (up h hv1 hv2 16 [12, 8, 32] (by decide))
  · exact (up h hv1 hv2 16 [12, 8, 48] (by decide))
  · exact (up h hv1 hv2 16 [12, 8, 80] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg15 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 240 ≤ i) (hhi : i < 256) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 240 ∨ i = 241 ∨ i = 242 ∨ i = 243 ∨ i = 244 ∨ i = 245 ∨ i = 246 ∨ i = 247 ∨ i = 248 ∨ i = 249 ∨ i = 250 ∨ i = 251 ∨ i = 252 ∨ i = 253 ∨ i = 254 ∨ i = 255 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 16 [12, 32, 48] (by decide))
  · exact (up h hv1 hv2 16 [8, 32, 48] (by decide))
  · exact (up h hv1 hv2 16 [8, 32, 80] (by decide))
  · exact (up h hv1 hv2 16 [8, 48, 80] (by decide))
  · exact (cycle h hv1 hv2 [16, 48, 80, 112] (by decide))
  · exact (up h hv1 hv2 17 [18, 1, 49] (by decide))
  · exact (up h hv1 hv2 17 [19, 1, 49] (by decide))
  · exact (up h hv1 hv2 17 [21, 1, 49] (by decide))
  · exact (up h hv1 hv2 17 [25, 1, 49] (by decide))
  · exact (up h hv1 hv2 18 [26, 2, 50] (by decide))
  · exact (up h hv1 hv2 18 [26, 50, 82] (by decide))
  · exact (low h hv1 hv2 18 [17, 20, 26, 2, 50, 82] (by decide))
  · exact (low h hv1 hv2 18 [17, 20, 22, 2, 50, 82] (by decide))
  · exact (bitC h hv1 hv2 17 0 0 (by decide))
  · exact (bitC h hv1 hv2 17 0 2 (by decide))
  · exact (bitC h hv1 hv2 17 0 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg16 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 256 ≤ i) (hhi : i < 272) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 256 ∨ i = 257 ∨ i = 258 ∨ i = 259 ∨ i = 260 ∨ i = 261 ∨ i = 262 ∨ i = 263 ∨ i = 264 ∨ i = 265 ∨ i = 266 ∨ i = 267 ∨ i = 268 ∨ i = 269 ∨ i = 270 ∨ i = 271 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 17 0 4 (by decide))
  · exact (bitC h hv1 hv2 17 0 5 (by decide))
  · exact (up h hv1 hv2 19 [20, 23, 27] (by decide))
  · exact (up h hv1 hv2 19 [20, 27, 3] (by decide))
  · exact (up h hv1 hv2 19 [20, 27, 83] (by decide))
  · exact (up h hv1 hv2 19 [23, 27, 83] (by decide))
  · exact (up h hv1 hv2 19 [27, 3, 83] (by decide))
  · exact (low h hv1 hv2 19 [20, 17, 23, 3, 51, 83] (by decide))
  · exact (low h hv1 hv2 19 [20, 17, 23, 27, 3, 83] (by decide))
  · exact (cycle h hv1 hv2 [19, 23, 27, 31] (by decide))
  · exact (bitC h hv1 hv2 18 0 1 (by decide))
  · exact (bitC h hv1 hv2 18 0 2 (by decide))
  · exact (bitC h hv1 hv2 18 0 4 (by decide))
  · exact (bitC h hv1 hv2 18 0 5 (by decide))
  · exact (up h hv1 hv2 20 [19, 52, 84] (by decide))
  · exact (up h hv1 hv2 20 [18, 24, 4] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg17 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 272 ≤ i) (hhi : i < 288) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 272 ∨ i = 273 ∨ i = 274 ∨ i = 275 ∨ i = 276 ∨ i = 277 ∨ i = 278 ∨ i = 279 ∨ i = 280 ∨ i = 281 ∨ i = 282 ∨ i = 283 ∨ i = 284 ∨ i = 285 ∨ i = 286 ∨ i = 287 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 20 [18, 52, 84] (by decide))
  · exact (up h hv1 hv2 20 [24, 4, 84] (by decide))
  · exact (up h hv1 hv2 20 [24, 52, 84] (by decide))
  · exact (cycle h hv1 hv2 [20, 24, 52, 56] (by decide))
  · exact (cycle h hv1 hv2 [20, 28, 52, 60] (by decide))
  · exact (low h hv1 hv2 21 [22, 23, 17, 5, 53, 85] (by decide))
  · exact (low h hv1 hv2 21 [22, 23, 17, 29, 5, 85] (by decide))
  · exact (bitC h hv1 hv2 20 0 2 (by decide))
  · exact (bitC h hv1 hv2 20 0 3 (by decide))
  · exact (bitC h hv1 hv2 20 0 4 (by decide))
  · exact (bitC h hv1 hv2 20 0 5 (by decide))
  · exact (low h hv1 hv2 22 [21, 18, 30, 6, 54, 86] (by decide))
  · exact (up h hv1 hv2 23 [19, 55, 87] (by decide))
  · exact (up h hv1 hv2 23 [31, 55, 87] (by decide))
  · exact (cycle h hv1 hv2 [23, 24, 55, 56] (by decide))
  · exact (cycle h hv1 hv2 [23, 31, 55, 63] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg18 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 288 ≤ i) (hhi : i < 304) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 288 ∨ i = 289 ∨ i = 290 ∨ i = 291 ∨ i = 292 ∨ i = 293 ∨ i = 294 ∨ i = 295 ∨ i = 296 ∨ i = 297 ∨ i = 298 ∨ i = 299 ∨ i = 300 ∨ i = 301 ∨ i = 302 ∨ i = 303 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 24 [23, 22, 8] (by decide))
  · exact (up h hv1 hv2 24 [23, 22, 56] (by decide))
  · exact (up h hv1 hv2 24 [23, 20, 56] (by decide))
  · exact (up h hv1 hv2 24 [23, 32, 8] (by decide))
  · exact (up h hv1 hv2 24 [23, 32, 56] (by decide))
  · exact (up h hv1 hv2 24 [23, 8, 56] (by decide))
  · exact (up h hv1 hv2 24 [22, 20, 8] (by decide))
  · exact (up h hv1 hv2 24 [22, 20, 56] (by decide))
  · exact (up h hv1 hv2 24 [22, 32, 56] (by decide))
  · exact (up h hv1 hv2 24 [22, 8, 56] (by decide))
  · exact (up h hv1 hv2 24 [20, 32, 8] (by decide))
  · exact (up h hv1 hv2 24 [20, 32, 56] (by decide))
  · exact (up h hv1 hv2 24 [20, 8, 56] (by decide))
  · exact (up h hv1 hv2 24 [32, 8, 56] (by decide))
  · exact (up h hv1 hv2 24 [8, 56, 88] (by decide))
  · exact (cycle h hv1 hv2 [24, 56, 88, 120] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg19 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 304 ≤ i) (hhi : i < 320) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 304 ∨ i = 305 ∨ i = 306 ∨ i = 307 ∨ i = 308 ∨ i = 309 ∨ i = 310 ∨ i = 311 ∨ i = 312 ∨ i = 313 ∨ i = 314 ∨ i = 315 ∨ i = 316 ∨ i = 317 ∨ i = 318 ∨ i = 319 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 25 [26, 27, 29] (by decide))
  · exact (up h hv1 hv2 25 [26, 27, 57] (by decide))
  · exact (up h hv1 hv2 25 [26, 27, 89] (by decide))
  · exact (up h hv1 hv2 25 [26, 29, 57] (by decide))
  · exact (up h hv1 hv2 25 [26, 29, 89] (by decide))
  · exact (up h hv1 hv2 25 [26, 57, 89] (by decide))
  · exact (up h hv1 hv2 25 [27, 29, 57] (by decide))
  · exact (up h hv1 hv2 25 [27, 29, 89] (by decide))
  · exact (up h hv1 hv2 25 [27, 57, 89] (by decide))
  · exact (low h hv1 hv2 25 [27, 29, 17, 9, 57, 89] (by decide))
  · exact (low h hv1 hv2 25 [26, 29, 17, 9, 57, 89] (by decide))
  · exact (cycle h hv1 hv2 [25, 26, 27, 28] (by decide))
  · exact (bitC h hv1 hv2 24 0 4 (by decide))
  · exact (bitC h hv1 hv2 24 0 5 (by decide))
  · exact (up h hv1 hv2 26 [25, 30, 10] (by decide))
  · exact (up h hv1 hv2 26 [25, 18, 10] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg20 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 320 ≤ i) (hhi : i < 336) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 320 ∨ i = 321 ∨ i = 322 ∨ i = 323 ∨ i = 324 ∨ i = 325 ∨ i = 326 ∨ i = 327 ∨ i = 328 ∨ i = 329 ∨ i = 330 ∨ i = 331 ∨ i = 332 ∨ i = 333 ∨ i = 334 ∨ i = 335 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 26 [25, 18, 90] (by decide))
  · exact (up h hv1 hv2 26 [25, 10, 58] (by decide))
  · exact (up h hv1 hv2 26 [25, 10, 90] (by decide))
  · exact (up h hv1 hv2 26 [25, 58, 90] (by decide))
  · exact (up h hv1 hv2 26 [28, 18, 10] (by decide))
  · exact (up h hv1 hv2 26 [30, 18, 10] (by decide))
  · exact (low h hv1 hv2 26 [28, 30, 18, 10, 58, 90] (by decide))
  · exact (low h hv1 hv2 26 [25, 30, 18, 10, 58, 90] (by decide))
  · exact (low h hv1 hv2 26 [25, 28, 18, 10, 58, 90] (by decide))
  · exact (low h hv1 hv2 26 [25, 28, 30, 10, 58, 90] (by decide))
  · exact (low h hv1 hv2 26 [25, 28, 30, 18, 58, 90] (by decide))
  · exact (low h hv1 hv2 26 [25, 28, 30, 18, 10, 90] (by decide))
  · exact (low h hv1 hv2 26 [25, 28, 30, 18, 10, 58] (by decide))
  · exact (bitC h hv1 hv2 25 0 3 (by decide))
  · exact (bitC h hv1 hv2 25 0 4 (by decide))
  · exact (bitC h hv1 hv2 25 0 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg21 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 336 ≤ i) (hhi : i < 352) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 336 ∨ i = 337 ∨ i = 338 ∨ i = 339 ∨ i = 340 ∨ i = 341 ∨ i = 342 ∨ i = 343 ∨ i = 344 ∨ i = 345 ∨ i = 346 ∨ i = 347 ∨ i = 348 ∨ i = 349 ∨ i = 350 ∨ i = 351 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 27 [28, 31, 11] (by decide))
  · exact (up h hv1 hv2 27 [25, 31, 19] (by decide))
  · exact (up h hv1 hv2 27 [25, 31, 11] (by decide))
  · exact (up h hv1 hv2 27 [25, 11, 59] (by decide))
  · exact (low h hv1 hv2 27 [25, 31, 19, 11, 59, 91] (by decide))
  · exact (low h hv1 hv2 27 [28, 31, 19, 11, 59, 91] (by decide))
  · exact (low h hv1 hv2 27 [28, 25, 19, 11, 59, 91] (by decide))
  · exact (low h hv1 hv2 27 [28, 25, 31, 11, 59, 91] (by decide))
  · exact (low h hv1 hv2 27 [28, 25, 31, 19, 59, 91] (by decide))
  · exact (low h hv1 hv2 27 [28, 25, 31, 19, 11, 91] (by decide))
  · exact (cycle h hv1 hv2 [27, 28, 59, 60] (by decide))
  · exact (cycle h hv1 hv2 [27, 31, 59, 63] (by decide))
  · exact (bitC h hv1 hv2 26 0 2 (by decide))
  · exact (bitC h hv1 hv2 26 0 4 (by decide))
  · exact (up h hv1 hv2 28 [27, 26, 32] (by decide))
  · exact (up h hv1 hv2 28 [27, 26, 12] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg22 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 352 ≤ i) (hhi : i < 368) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 352 ∨ i = 353 ∨ i = 354 ∨ i = 355 ∨ i = 356 ∨ i = 357 ∨ i = 358 ∨ i = 359 ∨ i = 360 ∨ i = 361 ∨ i = 362 ∨ i = 363 ∨ i = 364 ∨ i = 365 ∨ i = 366 ∨ i = 367 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 28 [27, 26, 60] (by decide))
  · exact (up h hv1 hv2 28 [27, 32, 12] (by decide))
  · exact (up h hv1 hv2 28 [27, 20, 12] (by decide))
  · exact (up h hv1 hv2 28 [27, 20, 60] (by decide))
  · exact (up h hv1 hv2 28 [27, 12, 60] (by decide))
  · exact (up h hv1 hv2 28 [27, 12, 92] (by decide))
  · exact (up h hv1 hv2 28 [26, 20, 12] (by decide))
  · exact (up h hv1 hv2 28 [26, 20, 60] (by decide))
  · exact (up h hv1 hv2 28 [26, 12, 60] (by decide))
  · exact (up h hv1 hv2 28 [26, 60, 92] (by decide))
  · exact (up h hv1 hv2 28 [32, 12, 60] (by decide))
  · exact (up h hv1 hv2 28 [20, 12, 60] (by decide))
  · exact (up h hv1 hv2 28 [12, 60, 92] (by decide))
  · exact (low h hv1 hv2 28 [26, 32, 20, 12, 60, 92] (by decide))
  · exact (low h hv1 hv2 28 [27, 32, 20, 12, 60, 92] (by decide))
  · exact (low h hv1 hv2 28 [27, 26, 32, 20, 60, 92] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg23 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 368 ≤ i) (hhi : i < 384) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 368 ∨ i = 369 ∨ i = 370 ∨ i = 371 ∨ i = 372 ∨ i = 373 ∨ i = 374 ∨ i = 375 ∨ i = 376 ∨ i = 377 ∨ i = 378 ∨ i = 379 ∨ i = 380 ∨ i = 381 ∨ i = 382 ∨ i = 383 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 28 [27, 26, 32, 20, 12, 92] (by decide))
  · exact (bitC h hv1 hv2 27 0 0 (by decide))
  · exact (bitC h hv1 hv2 27 0 3 (by decide))
  · exact (bitC h hv1 hv2 27 0 4 (by decide))
  · exact (bitC h hv1 hv2 27 0 5 (by decide))
  · exact (up h hv1 hv2 29 [30, 31, 13] (by decide))
  · exact (up h hv1 hv2 29 [31, 25, 13] (by decide))
  · exact (up h hv1 hv2 29 [31, 21, 13] (by decide))
  · exact (low h hv1 hv2 29 [30, 31, 25, 21, 61, 93] (by decide))
  · exact (bitC h hv1 hv2 28 0 2 (by decide))
  · exact (bitC h hv1 hv2 28 0 3 (by decide))
  · exact (bitC h hv1 hv2 28 0 5 (by decide))
  · exact (up h hv1 hv2 30 [29, 26, 62] (by decide))
  · exact (up h hv1 hv2 30 [32, 26, 62] (by decide))
  · exact (up h hv1 hv2 30 [26, 22, 62] (by decide))
  · exact (up h hv1 hv2 30 [26, 14, 62] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg24 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 384 ≤ i) (hhi : i < 400) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 384 ∨ i = 385 ∨ i = 386 ∨ i = 387 ∨ i = 388 ∨ i = 389 ∨ i = 390 ∨ i = 391 ∨ i = 392 ∨ i = 393 ∨ i = 394 ∨ i = 395 ∨ i = 396 ∨ i = 397 ∨ i = 398 ∨ i = 399 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (cycle h hv1 hv2 [30, 62, 94, 126] (by decide))
  · exact (up h hv1 hv2 31 [32, 27, 63] (by decide))
  · exact (up h hv1 hv2 31 [32, 23, 63] (by decide))
  · exact (up h hv1 hv2 31 [29, 27, 63] (by decide))
  · exact (up h hv1 hv2 31 [29, 23, 63] (by decide))
  · exact (up h hv1 hv2 31 [27, 23, 63] (by decide))
  · exact (up h hv1 hv2 31 [27, 15, 63] (by decide))
  · exact (up h hv1 hv2 31 [27, 63, 95] (by decide))
  · exact (up h hv1 hv2 31 [23, 15, 63] (by decide))
  · exact (low h hv1 hv2 31 [32, 29, 23, 15, 63, 95] (by decide))
  · exact (low h hv1 hv2 31 [32, 29, 27, 23, 15, 95] (by decide))
  · exact (bitC h hv1 hv2 30 0 0 (by decide))
  · exact (bitC h hv1 hv2 30 0 1 (by decide))
  · exact (bitC h hv1 hv2 30 0 2 (by decide))
  · exact (bitC h hv1 hv2 30 0 3 (by decide))
  · exact (bitC h hv1 hv2 30 0 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg25 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 400 ≤ i) (hhi : i < 416) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 400 ∨ i = 401 ∨ i = 402 ∨ i = 403 ∨ i = 404 ∨ i = 405 ∨ i = 406 ∨ i = 407 ∨ i = 408 ∨ i = 409 ∨ i = 410 ∨ i = 411 ∨ i = 412 ∨ i = 413 ∨ i = 414 ∨ i = 415 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 30 0 5 (by decide))
  · exact (low h hv1 hv2 32 [31, 30, 28, 16, 64, 96] (by decide))
  · exact (bitC h hv1 hv2 31 0 5 (by decide))
  · exact (up h hv1 hv2 33 [34, 49, 1] (by decide))
  · exact (up h hv1 hv2 33 [35, 49, 1] (by decide))
  · exact (up h hv1 hv2 33 [37, 49, 1] (by decide))
  · exact (up h hv1 hv2 33 [41, 49, 1] (by decide))
  · exact (up h hv1 hv2 34 [36, 38, 42] (by decide))
  · exact (up h hv1 hv2 34 [36, 38, 50] (by decide))
  · exact (up h hv1 hv2 34 [36, 38, 2] (by decide))
  · exact (up h hv1 hv2 34 [36, 38, 98] (by decide))
  · exact (up h hv1 hv2 34 [36, 42, 50] (by decide))
  · exact (up h hv1 hv2 34 [36, 42, 2] (by decide))
  · exact (up h hv1 hv2 34 [36, 42, 98] (by decide))
  · exact (up h hv1 hv2 34 [36, 50, 2] (by decide))
  · exact (up h hv1 hv2 34 [36, 50, 98] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg26 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 416 ≤ i) (hhi : i < 432) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 416 ∨ i = 417 ∨ i = 418 ∨ i = 419 ∨ i = 420 ∨ i = 421 ∨ i = 422 ∨ i = 423 ∨ i = 424 ∨ i = 425 ∨ i = 426 ∨ i = 427 ∨ i = 428 ∨ i = 429 ∨ i = 430 ∨ i = 431 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 34 [38, 42, 50] (by decide))
  · exact (up h hv1 hv2 34 [38, 42, 2] (by decide))
  · exact (up h hv1 hv2 34 [38, 42, 98] (by decide))
  · exact (up h hv1 hv2 34 [38, 50, 2] (by decide))
  · exact (low h hv1 hv2 34 [33, 38, 42, 50, 2, 98] (by decide))
  · exact (low h hv1 hv2 34 [33, 36, 42, 50, 2, 98] (by decide))
  · exact (low h hv1 hv2 34 [33, 36, 38, 50, 2, 98] (by decide))
  · exact (cycle h hv1 hv2 [34, 36, 38, 40] (by decide))
  · exact (cycle h hv1 hv2 [34, 36, 42, 44] (by decide))
  · exact (bitC h hv1 hv2 33 0 0 (by decide))
  · exact (bitC h hv1 hv2 33 0 3 (by decide))
  · exact (bitC h hv1 hv2 33 0 4 (by decide))
  · exact (bitC h hv1 hv2 33 0 5 (by decide))
  · exact (up h hv1 hv2 35 [36, 39, 43] (by decide))
  · exact (up h hv1 hv2 35 [36, 39, 51] (by decide))
  · exact (up h hv1 hv2 35 [36, 39, 3] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg27 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 432 ≤ i) (hhi : i < 448) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 432 ∨ i = 433 ∨ i = 434 ∨ i = 435 ∨ i = 436 ∨ i = 437 ∨ i = 438 ∨ i = 439 ∨ i = 440 ∨ i = 441 ∨ i = 442 ∨ i = 443 ∨ i = 444 ∨ i = 445 ∨ i = 446 ∨ i = 447 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 35 [36, 39, 99] (by decide))
  · exact (up h hv1 hv2 35 [36, 43, 51] (by decide))
  · exact (up h hv1 hv2 35 [36, 43, 3] (by decide))
  · exact (up h hv1 hv2 35 [36, 43, 99] (by decide))
  · exact (up h hv1 hv2 35 [36, 51, 3] (by decide))
  · exact (up h hv1 hv2 35 [39, 43, 51] (by decide))
  · exact (up h hv1 hv2 35 [39, 43, 3] (by decide))
  · exact (up h hv1 hv2 35 [39, 43, 99] (by decide))
  · exact (low h hv1 hv2 35 [33, 39, 43, 51, 3, 99] (by decide))
  · exact (low h hv1 hv2 35 [36, 33, 43, 51, 3, 99] (by decide))
  · exact (low h hv1 hv2 35 [36, 33, 39, 51, 3, 99] (by decide))
  · exact (low h hv1 hv2 35 [36, 33, 39, 43, 51, 99] (by decide))
  · exact (cycle h hv1 hv2 [35, 36, 39, 40] (by decide))
  · exact (cycle h hv1 hv2 [35, 36, 43, 44] (by decide))
  · exact (cycle h hv1 hv2 [35, 39, 43, 47] (by decide))
  · exact (bitC h hv1 hv2 34 0 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg28 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 448 ≤ i) (hhi : i < 464) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 448 ∨ i = 449 ∨ i = 450 ∨ i = 451 ∨ i = 452 ∨ i = 453 ∨ i = 454 ∨ i = 455 ∨ i = 456 ∨ i = 457 ∨ i = 458 ∨ i = 459 ∨ i = 460 ∨ i = 461 ∨ i = 462 ∨ i = 463 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 34 0 1 (by decide))
  · exact (bitC h hv1 hv2 34 0 3 (by decide))
  · exact (bitC h hv1 hv2 34 0 4 (by decide))
  · exact (bitC h hv1 hv2 34 0 5 (by decide))
  · exact (up h hv1 hv2 36 [35, 34, 44] (by decide))
  · exact (up h hv1 hv2 36 [35, 34, 52] (by decide))
  · exact (up h hv1 hv2 36 [35, 44, 52] (by decide))
  · exact (up h hv1 hv2 36 [35, 52, 4] (by decide))
  · exact (up h hv1 hv2 36 [35, 52, 100] (by decide))
  · exact (up h hv1 hv2 36 [35, 4, 100] (by decide))
  · exact (up h hv1 hv2 36 [34, 44, 52] (by decide))
  · exact (up h hv1 hv2 36 [34, 44, 4] (by decide))
  · exact (up h hv1 hv2 36 [34, 44, 100] (by decide))
  · exact (up h hv1 hv2 36 [34, 52, 4] (by decide))
  · exact (up h hv1 hv2 36 [34, 52, 100] (by decide))
  · exact (up h hv1 hv2 36 [34, 4, 100] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg29 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 464 ≤ i) (hhi : i < 480) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 464 ∨ i = 465 ∨ i = 466 ∨ i = 467 ∨ i = 468 ∨ i = 469 ∨ i = 470 ∨ i = 471 ∨ i = 472 ∨ i = 473 ∨ i = 474 ∨ i = 475 ∨ i = 476 ∨ i = 477 ∨ i = 478 ∨ i = 479 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 36 [40, 52, 100] (by decide))
  · exact (up h hv1 hv2 36 [44, 52, 100] (by decide))
  · exact (low h hv1 hv2 36 [34, 40, 44, 52, 4, 100] (by decide))
  · exact (low h hv1 hv2 36 [35, 40, 44, 52, 4, 100] (by decide))
  · exact (low h hv1 hv2 36 [35, 34, 44, 52, 4, 100] (by decide))
  · exact (low h hv1 hv2 36 [35, 34, 40, 52, 4, 100] (by decide))
  · exact (low h hv1 hv2 36 [35, 34, 40, 44, 4, 100] (by decide))
  · exact (low h hv1 hv2 36 [35, 34, 40, 44, 52, 100] (by decide))
  · exact (low h hv1 hv2 36 [35, 34, 40, 44, 52, 4] (by decide))
  · exact (cycle h hv1 hv2 [36, 40, 52, 56] (by decide))
  · exact (cycle h hv1 hv2 [36, 44, 52, 60] (by decide))
  · exact (bitC h hv1 hv2 35 0 1 (by decide))
  · exact (bitC h hv1 hv2 35 0 3 (by decide))
  · exact (bitC h hv1 hv2 35 0 4 (by decide))
  · exact (bitC h hv1 hv2 35 0 5 (by decide))
  · exact (up h hv1 hv2 37 [38, 39, 45] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg30 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 480 ≤ i) (hhi : i < 496) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 480 ∨ i = 481 ∨ i = 482 ∨ i = 483 ∨ i = 484 ∨ i = 485 ∨ i = 486 ∨ i = 487 ∨ i = 488 ∨ i = 489 ∨ i = 490 ∨ i = 491 ∨ i = 492 ∨ i = 493 ∨ i = 494 ∨ i = 495 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 37 [38, 39, 53] (by decide))
  · exact (up h hv1 hv2 37 [38, 39, 101] (by decide))
  · exact (up h hv1 hv2 37 [38, 45, 101] (by decide))
  · exact (up h hv1 hv2 37 [38, 53, 101] (by decide))
  · exact (up h hv1 hv2 37 [39, 45, 53] (by decide))
  · exact (up h hv1 hv2 37 [39, 53, 101] (by decide))
  · exact (low h hv1 hv2 37 [39, 33, 45, 53, 5, 101] (by decide))
  · exact (low h hv1 hv2 37 [38, 33, 45, 53, 5, 101] (by decide))
  · exact (cycle h hv1 hv2 [37, 38, 39, 40] (by decide))
  · exact (bitC h hv1 hv2 36 0 2 (by decide))
  · exact (bitC h hv1 hv2 36 0 3 (by decide))
  · exact (bitC h hv1 hv2 36 0 5 (by decide))
  · exact (up h hv1 hv2 38 [37, 34, 6] (by decide))
  · exact (up h hv1 hv2 38 [37, 34, 102] (by decide))
  · exact (up h hv1 hv2 38 [37, 46, 6] (by decide))
  · exact (up h hv1 hv2 38 [34, 6, 102] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg31 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 496 ≤ i) (hhi : i < 512) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 496 ∨ i = 497 ∨ i = 498 ∨ i = 499 ∨ i = 500 ∨ i = 501 ∨ i = 502 ∨ i = 503 ∨ i = 504 ∨ i = 505 ∨ i = 506 ∨ i = 507 ∨ i = 508 ∨ i = 509 ∨ i = 510 ∨ i = 511 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 38 [40, 34, 46, 54, 6, 102] (by decide))
  · exact (low h hv1 hv2 38 [37, 34, 46, 54, 6, 102] (by decide))
  · exact (low h hv1 hv2 38 [37, 40, 46, 54, 6, 102] (by decide))
  · exact (low h hv1 hv2 38 [37, 40, 34, 54, 6, 102] (by decide))
  · exact (low h hv1 hv2 38 [37, 40, 34, 46, 6, 102] (by decide))
  · exact (low h hv1 hv2 38 [37, 40, 34, 46, 54, 102] (by decide))
  · exact (low h hv1 hv2 38 [37, 40, 34, 46, 54, 6] (by decide))
  · exact (bitC h hv1 hv2 37 0 0 (by decide))
  · exact (bitC h hv1 hv2 37 0 1 (by decide))
  · exact (bitC h hv1 hv2 37 0 2 (by decide))
  · exact (bitC h hv1 hv2 37 0 3 (by decide))
  · exact (bitC h hv1 hv2 37 0 4 (by decide))
  · exact (bitC h hv1 hv2 37 0 5 (by decide))
  · exact (up h hv1 hv2 39 [37, 35, 47] (by decide))
  · exact (up h hv1 hv2 39 [37, 35, 55] (by decide))
  · exact (up h hv1 hv2 39 [37, 35, 7] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg32 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 512 ≤ i) (hhi : i < 528) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 512 ∨ i = 513 ∨ i = 514 ∨ i = 515 ∨ i = 516 ∨ i = 517 ∨ i = 518 ∨ i = 519 ∨ i = 520 ∨ i = 521 ∨ i = 522 ∨ i = 523 ∨ i = 524 ∨ i = 525 ∨ i = 526 ∨ i = 527 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 39 [37, 47, 55] (by decide))
  · exact (up h hv1 hv2 39 [37, 47, 7] (by decide))
  · exact (up h hv1 hv2 39 [37, 55, 7] (by decide))
  · exact (up h hv1 hv2 39 [37, 55, 103] (by decide))
  · exact (up h hv1 hv2 39 [37, 7, 103] (by decide))
  · exact (up h hv1 hv2 39 [35, 47, 55] (by decide))
  · exact (up h hv1 hv2 39 [35, 47, 7] (by decide))
  · exact (up h hv1 hv2 39 [47, 55, 7] (by decide))
  · exact (up h hv1 hv2 39 [47, 55, 103] (by decide))
  · exact (low h hv1 hv2 39 [37, 35, 47, 55, 7, 103] (by decide))
  · exact (low h hv1 hv2 39 [40, 35, 47, 55, 7, 103] (by decide))
  · exact (low h hv1 hv2 39 [40, 37, 47, 55, 7, 103] (by decide))
  · exact (low h hv1 hv2 39 [40, 37, 35, 55, 7, 103] (by decide))
  · exact (low h hv1 hv2 39 [40, 37, 35, 47, 7, 103] (by decide))
  · exact (low h hv1 hv2 39 [40, 37, 35, 47, 55, 103] (by decide))
  · exact (cycle h hv1 hv2 [39, 40, 47, 48] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg33 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 528 ≤ i) (hhi : i < 544) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 528 ∨ i = 529 ∨ i = 530 ∨ i = 531 ∨ i = 532 ∨ i = 533 ∨ i = 534 ∨ i = 535 ∨ i = 536 ∨ i = 537 ∨ i = 538 ∨ i = 539 ∨ i = 540 ∨ i = 541 ∨ i = 542 ∨ i = 543 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (cycle h hv1 hv2 [39, 47, 55, 63] (by decide))
  · exact (up h hv1 hv2 40 [39, 38, 36] (by decide))
  · exact (up h hv1 hv2 40 [39, 38, 48] (by decide))
  · exact (up h hv1 hv2 40 [39, 38, 56] (by decide))
  · exact (up h hv1 hv2 40 [39, 38, 8] (by decide))
  · exact (up h hv1 hv2 40 [39, 36, 48] (by decide))
  · exact (up h hv1 hv2 40 [39, 36, 56] (by decide))
  · exact (up h hv1 hv2 40 [39, 36, 8] (by decide))
  · exact (up h hv1 hv2 40 [39, 48, 56] (by decide))
  · exact (up h hv1 hv2 40 [39, 48, 8] (by decide))
  · exact (up h hv1 hv2 40 [39, 56, 8] (by decide))
  · exact (up h hv1 hv2 40 [38, 36, 48] (by decide))
  · exact (up h hv1 hv2 40 [38, 36, 56] (by decide))
  · exact (up h hv1 hv2 40 [38, 36, 8] (by decide))
  · exact (up h hv1 hv2 40 [38, 48, 56] (by decide))
  · exact (up h hv1 hv2 40 [38, 48, 8] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg34 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 544 ≤ i) (hhi : i < 560) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 544 ∨ i = 545 ∨ i = 546 ∨ i = 547 ∨ i = 548 ∨ i = 549 ∨ i = 550 ∨ i = 551 ∨ i = 552 ∨ i = 553 ∨ i = 554 ∨ i = 555 ∨ i = 556 ∨ i = 557 ∨ i = 558 ∨ i = 559 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 40 [38, 56, 8] (by decide))
  · exact (up h hv1 hv2 40 [36, 48, 56] (by decide))
  · exact (up h hv1 hv2 40 [36, 48, 8] (by decide))
  · exact (up h hv1 hv2 40 [36, 56, 8] (by decide))
  · exact (up h hv1 hv2 40 [36, 8, 104] (by decide))
  · exact (up h hv1 hv2 40 [48, 56, 8] (by decide))
  · exact (cycle h hv1 hv2 [40, 48, 104, 112] (by decide))
  · exact (up h hv1 hv2 41 [42, 43, 45] (by decide))
  · exact (up h hv1 hv2 41 [42, 43, 57] (by decide))
  · exact (up h hv1 hv2 41 [42, 43, 105] (by decide))
  · exact (up h hv1 hv2 41 [42, 45, 57] (by decide))
  · exact (up h hv1 hv2 41 [42, 57, 105] (by decide))
  · exact (up h hv1 hv2 41 [43, 45, 105] (by decide))
  · exact (up h hv1 hv2 41 [43, 57, 105] (by decide))
  · exact (low h hv1 hv2 41 [43, 45, 33, 57, 9, 105] (by decide))
  · exact (low h hv1 hv2 41 [42, 45, 33, 57, 9, 105] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg35 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 560 ≤ i) (hhi : i < 576) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 560 ∨ i = 561 ∨ i = 562 ∨ i = 563 ∨ i = 564 ∨ i = 565 ∨ i = 566 ∨ i = 567 ∨ i = 568 ∨ i = 569 ∨ i = 570 ∨ i = 571 ∨ i = 572 ∨ i = 573 ∨ i = 574 ∨ i = 575 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 41 [42, 43, 33, 57, 9, 105] (by decide))
  · exact (low h hv1 hv2 41 [42, 43, 45, 33, 9, 105] (by decide))
  · exact (cycle h hv1 hv2 [41, 42, 43, 44] (by decide))
  · exact (bitC h hv1 hv2 40 0 0 (by decide))
  · exact (bitC h hv1 hv2 40 0 2 (by decide))
  · exact (bitC h hv1 hv2 40 0 3 (by decide))
  · exact (bitC h hv1 hv2 40 0 4 (by decide))
  · exact (bitC h hv1 hv2 40 0 5 (by decide))
  · exact (up h hv1 hv2 42 [41, 44, 34] (by decide))
  · exact (up h hv1 hv2 42 [41, 44, 10] (by decide))
  · exact (up h hv1 hv2 42 [41, 44, 106] (by decide))
  · exact (up h hv1 hv2 42 [41, 46, 34] (by decide))
  · exact (up h hv1 hv2 42 [41, 34, 10] (by decide))
  · exact (up h hv1 hv2 42 [41, 34, 106] (by decide))
  · exact (up h hv1 hv2 42 [44, 34, 106] (by decide))
  · exact (up h hv1 hv2 42 [44, 10, 106] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg36 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 576 ≤ i) (hhi : i < 592) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 576 ∨ i = 577 ∨ i = 578 ∨ i = 579 ∨ i = 580 ∨ i = 581 ∨ i = 582 ∨ i = 583 ∨ i = 584 ∨ i = 585 ∨ i = 586 ∨ i = 587 ∨ i = 588 ∨ i = 589 ∨ i = 590 ∨ i = 591 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 42 [34, 10, 106] (by decide))
  · exact (low h hv1 hv2 42 [44, 46, 34, 58, 10, 106] (by decide))
  · exact (low h hv1 hv2 42 [41, 46, 34, 58, 10, 106] (by decide))
  · exact (low h hv1 hv2 42 [41, 44, 34, 58, 10, 106] (by decide))
  · exact (low h hv1 hv2 42 [41, 44, 46, 58, 10, 106] (by decide))
  · exact (low h hv1 hv2 42 [41, 44, 46, 34, 10, 106] (by decide))
  · exact (low h hv1 hv2 42 [41, 44, 46, 34, 58, 106] (by decide))
  · exact (bitC h hv1 hv2 41 0 1 (by decide))
  · exact (bitC h hv1 hv2 41 0 5 (by decide))
  · exact (up h hv1 hv2 43 [44, 41, 35] (by decide))
  · exact (up h hv1 hv2 43 [44, 41, 11] (by decide))
  · exact (up h hv1 hv2 43 [44, 47, 11] (by decide))
  · exact (up h hv1 hv2 43 [44, 47, 107] (by decide))
  · exact (up h hv1 hv2 43 [44, 35, 107] (by decide))
  · exact (up h hv1 hv2 43 [44, 11, 107] (by decide))
  · exact (up h hv1 hv2 43 [41, 47, 35] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg37 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 592 ≤ i) (hhi : i < 608) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 592 ∨ i = 593 ∨ i = 594 ∨ i = 595 ∨ i = 596 ∨ i = 597 ∨ i = 598 ∨ i = 599 ∨ i = 600 ∨ i = 601 ∨ i = 602 ∨ i = 603 ∨ i = 604 ∨ i = 605 ∨ i = 606 ∨ i = 607 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 43 [41, 47, 59] (by decide))
  · exact (up h hv1 hv2 43 [41, 47, 11] (by decide))
  · exact (up h hv1 hv2 43 [41, 35, 59] (by decide))
  · exact (up h hv1 hv2 43 [41, 35, 11] (by decide))
  · exact (up h hv1 hv2 43 [41, 59, 11] (by decide))
  · exact (up h hv1 hv2 43 [47, 35, 59] (by decide))
  · exact (up h hv1 hv2 43 [47, 35, 11] (by decide))
  · exact (up h hv1 hv2 43 [47, 35, 107] (by decide))
  · exact (up h hv1 hv2 43 [47, 59, 11] (by decide))
  · exact (up h hv1 hv2 43 [35, 59, 11] (by decide))
  · exact (up h hv1 hv2 43 [35, 11, 107] (by decide))
  · exact (low h hv1 hv2 43 [41, 47, 35, 59, 11, 107] (by decide))
  · exact (low h hv1 hv2 43 [44, 47, 35, 59, 11, 107] (by decide))
  · exact (low h hv1 hv2 43 [44, 41, 35, 59, 11, 107] (by decide))
  · exact (low h hv1 hv2 43 [44, 41, 47, 59, 11, 107] (by decide))
  · exact (low h hv1 hv2 43 [44, 41, 47, 35, 11, 107] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg38 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 608 ≤ i) (hhi : i < 624) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 608 ∨ i = 609 ∨ i = 610 ∨ i = 611 ∨ i = 612 ∨ i = 613 ∨ i = 614 ∨ i = 615 ∨ i = 616 ∨ i = 617 ∨ i = 618 ∨ i = 619 ∨ i = 620 ∨ i = 621 ∨ i = 622 ∨ i = 623 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 43 [44, 41, 47, 35, 59, 107] (by decide))
  · exact (cycle h hv1 hv2 [43, 44, 47, 48] (by decide))
  · exact (cycle h hv1 hv2 [43, 44, 59, 60] (by decide))
  · exact (cycle h hv1 hv2 [43, 47, 59, 63] (by decide))
  · exact (up h hv1 hv2 44 [43, 42, 48] (by decide))
  · exact (up h hv1 hv2 44 [43, 42, 36] (by decide))
  · exact (up h hv1 hv2 44 [43, 42, 60] (by decide))
  · exact (up h hv1 hv2 44 [43, 42, 12] (by decide))
  · exact (up h hv1 hv2 44 [43, 48, 36] (by decide))
  · exact (up h hv1 hv2 44 [43, 48, 60] (by decide))
  · exact (up h hv1 hv2 44 [43, 48, 12] (by decide))
  · exact (up h hv1 hv2 44 [43, 36, 60] (by decide))
  · exact (up h hv1 hv2 44 [43, 36, 12] (by decide))
  · exact (up h hv1 hv2 44 [43, 60, 12] (by decide))
  · exact (up h hv1 hv2 44 [43, 12, 108] (by decide))
  · exact (up h hv1 hv2 44 [42, 48, 36] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg39 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 624 ≤ i) (hhi : i < 640) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 624 ∨ i = 625 ∨ i = 626 ∨ i = 627 ∨ i = 628 ∨ i = 629 ∨ i = 630 ∨ i = 631 ∨ i = 632 ∨ i = 633 ∨ i = 634 ∨ i = 635 ∨ i = 636 ∨ i = 637 ∨ i = 638 ∨ i = 639 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 44 [42, 48, 60] (by decide))
  · exact (up h hv1 hv2 44 [42, 48, 12] (by decide))
  · exact (up h hv1 hv2 44 [42, 36, 60] (by decide))
  · exact (up h hv1 hv2 44 [42, 36, 12] (by decide))
  · exact (up h hv1 hv2 44 [42, 60, 12] (by decide))
  · exact (up h hv1 hv2 44 [42, 12, 108] (by decide))
  · exact (up h hv1 hv2 44 [48, 36, 60] (by decide))
  · exact (up h hv1 hv2 44 [48, 36, 12] (by decide))
  · exact (up h hv1 hv2 44 [48, 60, 12] (by decide))
  · exact (up h hv1 hv2 44 [48, 12, 108] (by decide))
  · exact (up h hv1 hv2 44 [36, 60, 12] (by decide))
  · exact (up h hv1 hv2 44 [60, 12, 108] (by decide))
  · exact (low h hv1 hv2 44 [43, 42, 48, 36, 12, 108] (by decide))
  · exact (low h hv1 hv2 44 [43, 42, 48, 36, 60, 108] (by decide))
  · exact (bitC h hv1 hv2 43 0 0 (by decide))
  · exact (bitC h hv1 hv2 43 0 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg40 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 640 ≤ i) (hhi : i < 656) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 640 ∨ i = 641 ∨ i = 642 ∨ i = 643 ∨ i = 644 ∨ i = 645 ∨ i = 646 ∨ i = 647 ∨ i = 648 ∨ i = 649 ∨ i = 650 ∨ i = 651 ∨ i = 652 ∨ i = 653 ∨ i = 654 ∨ i = 655 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 43 0 3 (by decide))
  · exact (bitC h hv1 hv2 43 0 4 (by decide))
  · exact (bitC h hv1 hv2 43 0 5 (by decide))
  · exact (up h hv1 hv2 45 [47, 41, 13] (by decide))
  · exact (up h hv1 hv2 45 [47, 37, 13] (by decide))
  · exact (up h hv1 hv2 45 [41, 37, 13] (by decide))
  · exact (low h hv1 hv2 45 [46, 47, 41, 37, 61, 109] (by decide))
  · exact (bitC h hv1 hv2 44 0 4 (by decide))
  · exact (bitC h hv1 hv2 44 0 5 (by decide))
  · exact (up h hv1 hv2 46 [45, 48, 62] (by decide))
  · exact (up h hv1 hv2 46 [45, 42, 62] (by decide))
  · exact (up h hv1 hv2 46 [45, 38, 62] (by decide))
  · exact (up h hv1 hv2 46 [48, 42, 62] (by decide))
  · exact (up h hv1 hv2 46 [48, 38, 62] (by decide))
  · exact (up h hv1 hv2 46 [48, 62, 14] (by decide))
  · exact (up h hv1 hv2 46 [42, 38, 62] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg41 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 656 ≤ i) (hhi : i < 672) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 656 ∨ i = 657 ∨ i = 658 ∨ i = 659 ∨ i = 660 ∨ i = 661 ∨ i = 662 ∨ i = 663 ∨ i = 664 ∨ i = 665 ∨ i = 666 ∨ i = 667 ∨ i = 668 ∨ i = 669 ∨ i = 670 ∨ i = 671 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 46 [42, 62, 14] (by decide))
  · exact (up h hv1 hv2 46 [38, 62, 14] (by decide))
  · exact (cycle h hv1 hv2 [46, 62, 110, 126] (by decide))
  · exact (up h hv1 hv2 47 [48, 45, 43] (by decide))
  · exact (up h hv1 hv2 47 [48, 45, 39] (by decide))
  · exact (up h hv1 hv2 47 [48, 45, 63] (by decide))
  · exact (up h hv1 hv2 47 [48, 43, 39] (by decide))
  · exact (up h hv1 hv2 47 [48, 43, 63] (by decide))
  · exact (up h hv1 hv2 47 [48, 43, 15] (by decide))
  · exact (up h hv1 hv2 47 [48, 43, 111] (by decide))
  · exact (up h hv1 hv2 47 [48, 39, 63] (by decide))
  · exact (up h hv1 hv2 47 [48, 39, 15] (by decide))
  · exact (up h hv1 hv2 47 [48, 39, 111] (by decide))
  · exact (up h hv1 hv2 47 [48, 63, 15] (by decide))
  · exact (up h hv1 hv2 47 [48, 63, 111] (by decide))
  · exact (up h hv1 hv2 47 [45, 43, 39] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg42 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 672 ≤ i) (hhi : i < 688) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 672 ∨ i = 673 ∨ i = 674 ∨ i = 675 ∨ i = 676 ∨ i = 677 ∨ i = 678 ∨ i = 679 ∨ i = 680 ∨ i = 681 ∨ i = 682 ∨ i = 683 ∨ i = 684 ∨ i = 685 ∨ i = 686 ∨ i = 687 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 47 [45, 43, 63] (by decide))
  · exact (up h hv1 hv2 47 [45, 39, 63] (by decide))
  · exact (up h hv1 hv2 47 [43, 39, 63] (by decide))
  · exact (up h hv1 hv2 47 [43, 39, 15] (by decide))
  · exact (up h hv1 hv2 47 [43, 39, 111] (by decide))
  · exact (up h hv1 hv2 47 [43, 63, 15] (by decide))
  · exact (up h hv1 hv2 47 [43, 63, 111] (by decide))
  · exact (up h hv1 hv2 47 [39, 63, 15] (by decide))
  · exact (up h hv1 hv2 47 [39, 63, 111] (by decide))
  · exact (low h hv1 hv2 47 [45, 43, 39, 63, 15, 111] (by decide))
  · exact (low h hv1 hv2 47 [48, 45, 43, 39, 15, 111] (by decide))
  · exact (bitC h hv1 hv2 46 0 1 (by decide))
  · exact (bitC h hv1 hv2 46 0 3 (by decide))
  · exact (bitC h hv1 hv2 46 0 4 (by decide))
  · exact (bitC h hv1 hv2 46 0 5 (by decide))
  · exact (up h hv1 hv2 48 [47, 44, 16] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg43 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 688 ≤ i) (hhi : i < 704) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 688 ∨ i = 689 ∨ i = 690 ∨ i = 691 ∨ i = 692 ∨ i = 693 ∨ i = 694 ∨ i = 695 ∨ i = 696 ∨ i = 697 ∨ i = 698 ∨ i = 699 ∨ i = 700 ∨ i = 701 ∨ i = 702 ∨ i = 703 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 48 [47, 44, 112] (by decide))
  · exact (up h hv1 hv2 48 [47, 16, 112] (by decide))
  · exact (up h hv1 hv2 48 [46, 44, 112] (by decide))
  · exact (up h hv1 hv2 48 [46, 16, 112] (by decide))
  · exact (up h hv1 hv2 48 [44, 40, 112] (by decide))
  · exact (up h hv1 hv2 48 [44, 16, 112] (by decide))
  · exact (up h hv1 hv2 48 [64, 16, 112] (by decide))
  · exact (low h hv1 hv2 48 [46, 44, 40, 64, 16, 112] (by decide))
  · exact (low h hv1 hv2 48 [47, 44, 40, 64, 16, 112] (by decide))
  · exact (low h hv1 hv2 48 [47, 46, 40, 64, 16, 112] (by decide))
  · exact (low h hv1 hv2 48 [47, 46, 44, 64, 16, 112] (by decide))
  · exact (low h hv1 hv2 48 [47, 46, 44, 40, 16, 112] (by decide))
  · exact (low h hv1 hv2 48 [47, 46, 44, 40, 64, 112] (by decide))
  · exact (low h hv1 hv2 48 [47, 46, 44, 40, 64, 16] (by decide))
  · exact (bitC h hv1 hv2 47 0 2 (by decide))
  · exact (bitC h hv1 hv2 47 0 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg44 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 704 ≤ i) (hhi : i < 720) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 704 ∨ i = 705 ∨ i = 706 ∨ i = 707 ∨ i = 708 ∨ i = 709 ∨ i = 710 ∨ i = 711 ∨ i = 712 ∨ i = 713 ∨ i = 714 ∨ i = 715 ∨ i = 716 ∨ i = 717 ∨ i = 718 ∨ i = 719 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 47 0 5 (by decide))
  · exact (up h hv1 hv2 49 [50, 51, 113] (by decide))
  · exact (up h hv1 hv2 49 [50, 53, 113] (by decide))
  · exact (up h hv1 hv2 49 [50, 57, 113] (by decide))
  · exact (up h hv1 hv2 49 [51, 53, 113] (by decide))
  · exact (up h hv1 hv2 49 [51, 57, 113] (by decide))
  · exact (up h hv1 hv2 49 [53, 57, 113] (by decide))
  · exact (low h hv1 hv2 49 [50, 51, 53, 57, 33, 17] (by decide))
  · exact (cycle h hv1 hv2 [49, 50, 113, 114] (by decide))
  · exact (cycle h hv1 hv2 [49, 51, 113, 115] (by decide))
  · exact (cycle h hv1 hv2 [49, 53, 113, 117] (by decide))
  · exact (cycle h hv1 hv2 [49, 57, 113, 121] (by decide))
  · exact (bitC h hv1 hv2 48 0 0 (by decide))
  · exact (bitC h hv1 hv2 48 0 1 (by decide))
  · exact (bitC h hv1 hv2 48 0 2 (by decide))
  · exact (bitC h hv1 hv2 48 0 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg45 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 720 ≤ i) (hhi : i < 736) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 720 ∨ i = 721 ∨ i = 722 ∨ i = 723 ∨ i = 724 ∨ i = 725 ∨ i = 726 ∨ i = 727 ∨ i = 728 ∨ i = 729 ∨ i = 730 ∨ i = 731 ∨ i = 732 ∨ i = 733 ∨ i = 734 ∨ i = 735 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 48 0 4 (by decide))
  · exact (bitC h hv1 hv2 48 0 5 (by decide))
  · exact (up h hv1 hv2 50 [49, 52, 58] (by decide))
  · exact (up h hv1 hv2 50 [49, 52, 34] (by decide))
  · exact (up h hv1 hv2 50 [49, 52, 18] (by decide))
  · exact (up h hv1 hv2 50 [49, 58, 34] (by decide))
  · exact (up h hv1 hv2 50 [49, 34, 18] (by decide))
  · exact (low h hv1 hv2 50 [52, 54, 58, 34, 18, 114] (by decide))
  · exact (bitC h hv1 hv2 49 0 4 (by decide))
  · exact (bitC h hv1 hv2 49 0 5 (by decide))
  · exact (up h hv1 hv2 51 [52, 49, 55] (by decide))
  · exact (up h hv1 hv2 51 [52, 49, 59] (by decide))
  · exact (up h hv1 hv2 51 [52, 49, 35] (by decide))
  · exact (up h hv1 hv2 51 [52, 49, 19] (by decide))
  · exact (up h hv1 hv2 51 [49, 55, 59] (by decide))
  · exact (up h hv1 hv2 51 [49, 55, 35] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg46 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 736 ≤ i) (hhi : i < 752) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 736 ∨ i = 737 ∨ i = 738 ∨ i = 739 ∨ i = 740 ∨ i = 741 ∨ i = 742 ∨ i = 743 ∨ i = 744 ∨ i = 745 ∨ i = 746 ∨ i = 747 ∨ i = 748 ∨ i = 749 ∨ i = 750 ∨ i = 751 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 51 [49, 55, 19] (by decide))
  · exact (up h hv1 hv2 51 [49, 59, 35] (by decide))
  · exact (up h hv1 hv2 51 [49, 35, 19] (by decide))
  · exact (low h hv1 hv2 51 [52, 55, 59, 35, 19, 115] (by decide))
  · exact (up h hv1 hv2 52 [51, 56, 60] (by decide))
  · exact (up h hv1 hv2 52 [51, 56, 36] (by decide))
  · exact (up h hv1 hv2 52 [51, 56, 20] (by decide))
  · exact (up h hv1 hv2 52 [51, 60, 36] (by decide))
  · exact (up h hv1 hv2 52 [50, 56, 60] (by decide))
  · exact (up h hv1 hv2 52 [50, 56, 36] (by decide))
  · exact (up h hv1 hv2 52 [50, 56, 20] (by decide))
  · exact (up h hv1 hv2 52 [50, 60, 36] (by decide))
  · exact (up h hv1 hv2 52 [56, 60, 36] (by decide))
  · exact (up h hv1 hv2 52 [56, 60, 20] (by decide))
  · exact (up h hv1 hv2 52 [56, 60, 116] (by decide))
  · exact (up h hv1 hv2 52 [56, 36, 20] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg47 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 752 ≤ i) (hhi : i < 768) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 752 ∨ i = 753 ∨ i = 754 ∨ i = 755 ∨ i = 756 ∨ i = 757 ∨ i = 758 ∨ i = 759 ∨ i = 760 ∨ i = 761 ∨ i = 762 ∨ i = 763 ∨ i = 764 ∨ i = 765 ∨ i = 766 ∨ i = 767 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 52 [56, 36, 116] (by decide))
  · exact (up h hv1 hv2 52 [56, 20, 116] (by decide))
  · exact (up h hv1 hv2 52 [60, 36, 20] (by decide))
  · exact (up h hv1 hv2 52 [60, 36, 116] (by decide))
  · exact (up h hv1 hv2 52 [60, 20, 116] (by decide))
  · exact (up h hv1 hv2 52 [36, 20, 116] (by decide))
  · exact (low h hv1 hv2 52 [51, 50, 60, 36, 20, 116] (by decide))
  · exact (bitC h hv1 hv2 51 0 1 (by decide))
  · exact (bitC h hv1 hv2 51 0 4 (by decide))
  · exact (bitC h hv1 hv2 51 0 5 (by decide))
  · exact (up h hv1 hv2 53 [55, 49, 37] (by decide))
  · exact (up h hv1 hv2 53 [49, 61, 37] (by decide))
  · exact (up h hv1 hv2 53 [49, 37, 21] (by decide))
  · exact (low h hv1 hv2 53 [54, 55, 61, 37, 21, 117] (by decide))
  · exact (bitC h hv1 hv2 52 0 4 (by decide))
  · exact (bitC h hv1 hv2 52 0 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg48 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 768 ≤ i) (hhi : i < 784) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 768 ∨ i = 769 ∨ i = 770 ∨ i = 771 ∨ i = 772 ∨ i = 773 ∨ i = 774 ∨ i = 775 ∨ i = 776 ∨ i = 777 ∨ i = 778 ∨ i = 779 ∨ i = 780 ∨ i = 781 ∨ i = 782 ∨ i = 783 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 54 [53, 56, 62] (by decide))
  · exact (up h hv1 hv2 54 [53, 62, 38] (by decide))
  · exact (up h hv1 hv2 54 [56, 50, 62] (by decide))
  · exact (up h hv1 hv2 54 [56, 62, 38] (by decide))
  · exact (up h hv1 hv2 54 [56, 62, 22] (by decide))
  · exact (up h hv1 hv2 54 [50, 62, 38] (by decide))
  · exact (up h hv1 hv2 54 [62, 38, 22] (by decide))
  · exact (cycle h hv1 hv2 [54, 62, 118, 126] (by decide))
  · exact (up h hv1 hv2 55 [56, 53, 63] (by decide))
  · exact (up h hv1 hv2 55 [56, 53, 39] (by decide))
  · exact (up h hv1 hv2 55 [56, 51, 63] (by decide))
  · exact (up h hv1 hv2 55 [56, 51, 39] (by decide))
  · exact (up h hv1 hv2 55 [56, 63, 39] (by decide))
  · exact (up h hv1 hv2 55 [56, 63, 23] (by decide))
  · exact (up h hv1 hv2 55 [56, 63, 119] (by decide))
  · exact (up h hv1 hv2 55 [56, 39, 23] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg49 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 784 ≤ i) (hhi : i < 800) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 784 ∨ i = 785 ∨ i = 786 ∨ i = 787 ∨ i = 788 ∨ i = 789 ∨ i = 790 ∨ i = 791 ∨ i = 792 ∨ i = 793 ∨ i = 794 ∨ i = 795 ∨ i = 796 ∨ i = 797 ∨ i = 798 ∨ i = 799 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 55 [56, 39, 119] (by decide))
  · exact (up h hv1 hv2 55 [56, 23, 119] (by decide))
  · exact (up h hv1 hv2 55 [53, 63, 39] (by decide))
  · exact (up h hv1 hv2 55 [53, 39, 23] (by decide))
  · exact (up h hv1 hv2 55 [63, 39, 23] (by decide))
  · exact (low h hv1 hv2 55 [53, 51, 63, 39, 23, 119] (by decide))
  · exact (bitC h hv1 hv2 54 0 1 (by decide))
  · exact (bitC h hv1 hv2 54 0 2 (by decide))
  · exact (bitC h hv1 hv2 54 0 4 (by decide))
  · exact (bitC h hv1 hv2 54 0 5 (by decide))
  · exact (up h hv1 hv2 56 [55, 54, 52] (by decide))
  · exact (up h hv1 hv2 56 [55, 54, 24] (by decide))
  · exact (up h hv1 hv2 56 [55, 54, 120] (by decide))
  · exact (up h hv1 hv2 56 [55, 52, 40] (by decide))
  · exact (up h hv1 hv2 56 [55, 52, 24] (by decide))
  · exact (up h hv1 hv2 56 [55, 52, 120] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg50 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 800 ≤ i) (hhi : i < 816) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 800 ∨ i = 801 ∨ i = 802 ∨ i = 803 ∨ i = 804 ∨ i = 805 ∨ i = 806 ∨ i = 807 ∨ i = 808 ∨ i = 809 ∨ i = 810 ∨ i = 811 ∨ i = 812 ∨ i = 813 ∨ i = 814 ∨ i = 815 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 56 [55, 64, 24] (by decide))
  · exact (up h hv1 hv2 56 [55, 24, 120] (by decide))
  · exact (up h hv1 hv2 56 [54, 52, 24] (by decide))
  · exact (up h hv1 hv2 56 [54, 52, 120] (by decide))
  · exact (up h hv1 hv2 56 [52, 64, 24] (by decide))
  · exact (up h hv1 hv2 56 [52, 40, 120] (by decide))
  · exact (up h hv1 hv2 56 [52, 24, 120] (by decide))
  · exact (low h hv1 hv2 56 [55, 54, 52, 64, 40, 120] (by decide))
  · exact (bitC h hv1 hv2 55 0 2 (by decide))
  · exact (bitC h hv1 hv2 55 0 4 (by decide))
  · exact (bitC h hv1 hv2 55 0 5 (by decide))
  · exact (up h hv1 hv2 57 [58, 59, 49] (by decide))
  · exact (up h hv1 hv2 57 [59, 61, 49] (by decide))
  · exact (up h hv1 hv2 57 [59, 49, 41] (by decide))
  · exact (up h hv1 hv2 57 [59, 49, 25] (by decide))
  · exact (up h hv1 hv2 57 [61, 49, 41] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg51 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 816 ≤ i) (hhi : i < 832) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 816 ∨ i = 817 ∨ i = 818 ∨ i = 819 ∨ i = 820 ∨ i = 821 ∨ i = 822 ∨ i = 823 ∨ i = 824 ∨ i = 825 ∨ i = 826 ∨ i = 827 ∨ i = 828 ∨ i = 829 ∨ i = 830 ∨ i = 831 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 57 [61, 49, 25] (by decide))
  · exact (up h hv1 hv2 57 [49, 41, 25] (by decide))
  · exact (low h hv1 hv2 57 [58, 59, 61, 41, 25, 121] (by decide))
  · exact (bitC h hv1 hv2 56 0 0 (by decide))
  · exact (bitC h hv1 hv2 56 0 2 (by decide))
  · exact (bitC h hv1 hv2 56 0 3 (by decide))
  · exact (bitC h hv1 hv2 56 0 4 (by decide))
  · exact (bitC h hv1 hv2 56 0 5 (by decide))
  · exact (up h hv1 hv2 58 [57, 60, 62] (by decide))
  · exact (up h hv1 hv2 58 [57, 62, 42] (by decide))
  · exact (up h hv1 hv2 58 [57, 62, 26] (by decide))
  · exact (up h hv1 hv2 58 [60, 62, 50] (by decide))
  · exact (up h hv1 hv2 58 [60, 62, 42] (by decide))
  · exact (up h hv1 hv2 58 [60, 62, 26] (by decide))
  · exact (up h hv1 hv2 58 [62, 50, 42] (by decide))
  · exact (up h hv1 hv2 58 [62, 50, 26] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg52 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 832 ≤ i) (hhi : i < 848) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 832 ∨ i = 833 ∨ i = 834 ∨ i = 835 ∨ i = 836 ∨ i = 837 ∨ i = 838 ∨ i = 839 ∨ i = 840 ∨ i = 841 ∨ i = 842 ∨ i = 843 ∨ i = 844 ∨ i = 845 ∨ i = 846 ∨ i = 847 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 58 [62, 42, 26] (by decide))
  · exact (cycle h hv1 hv2 [58, 62, 122, 126] (by decide))
  · exact (up h hv1 hv2 59 [60, 57, 63] (by decide))
  · exact (up h hv1 hv2 59 [60, 57, 43] (by decide))
  · exact (up h hv1 hv2 59 [60, 57, 27] (by decide))
  · exact (up h hv1 hv2 59 [60, 63, 51] (by decide))
  · exact (up h hv1 hv2 59 [60, 63, 43] (by decide))
  · exact (up h hv1 hv2 59 [60, 63, 27] (by decide))
  · exact (up h hv1 hv2 59 [60, 63, 123] (by decide))
  · exact (up h hv1 hv2 59 [60, 51, 43] (by decide))
  · exact (up h hv1 hv2 59 [60, 51, 27] (by decide))
  · exact (up h hv1 hv2 59 [60, 43, 27] (by decide))
  · exact (up h hv1 hv2 59 [60, 43, 123] (by decide))
  · exact (up h hv1 hv2 59 [60, 27, 123] (by decide))
  · exact (up h hv1 hv2 59 [57, 63, 43] (by decide))
  · exact (up h hv1 hv2 59 [57, 63, 27] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg53 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 848 ≤ i) (hhi : i < 864) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 848 ∨ i = 849 ∨ i = 850 ∨ i = 851 ∨ i = 852 ∨ i = 853 ∨ i = 854 ∨ i = 855 ∨ i = 856 ∨ i = 857 ∨ i = 858 ∨ i = 859 ∨ i = 860 ∨ i = 861 ∨ i = 862 ∨ i = 863 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 59 [57, 43, 27] (by decide))
  · exact (up h hv1 hv2 59 [63, 51, 43] (by decide))
  · exact (up h hv1 hv2 59 [63, 51, 27] (by decide))
  · exact (up h hv1 hv2 59 [63, 43, 27] (by decide))
  · exact (up h hv1 hv2 59 [63, 43, 123] (by decide))
  · exact (up h hv1 hv2 59 [63, 27, 123] (by decide))
  · exact (up h hv1 hv2 59 [43, 27, 123] (by decide))
  · exact (low h hv1 hv2 59 [57, 63, 51, 43, 27, 123] (by decide))
  · exact (low h hv1 hv2 59 [60, 57, 63, 51, 27, 123] (by decide))
  · exact (bitC h hv1 hv2 58 0 1 (by decide))
  · exact (bitC h hv1 hv2 58 0 4 (by decide))
  · exact (bitC h hv1 hv2 58 0 5 (by decide))
  · exact (up h hv1 hv2 60 [59, 52, 44] (by decide))
  · exact (up h hv1 hv2 60 [59, 52, 28] (by decide))
  · exact (up h hv1 hv2 60 [59, 52, 124] (by decide))
  · exact (up h hv1 hv2 60 [59, 44, 28] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg54 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 864 ≤ i) (hhi : i < 880) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 864 ∨ i = 865 ∨ i = 866 ∨ i = 867 ∨ i = 868 ∨ i = 869 ∨ i = 870 ∨ i = 871 ∨ i = 872 ∨ i = 873 ∨ i = 874 ∨ i = 875 ∨ i = 876 ∨ i = 877 ∨ i = 878 ∨ i = 879 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 60 [59, 44, 124] (by decide))
  · exact (up h hv1 hv2 60 [59, 28, 124] (by decide))
  · exact (up h hv1 hv2 60 [58, 52, 44] (by decide))
  · exact (up h hv1 hv2 60 [58, 52, 28] (by decide))
  · exact (up h hv1 hv2 60 [58, 44, 124] (by decide))
  · exact (up h hv1 hv2 60 [64, 44, 124] (by decide))
  · exact (up h hv1 hv2 60 [52, 44, 28] (by decide))
  · exact (up h hv1 hv2 60 [52, 44, 124] (by decide))
  · exact (up h hv1 hv2 60 [52, 28, 124] (by decide))
  · exact (low h hv1 hv2 60 [58, 64, 52, 44, 28, 124] (by decide))
  · exact (low h hv1 hv2 60 [59, 64, 52, 44, 28, 124] (by decide))
  · exact (low h hv1 hv2 60 [59, 58, 52, 44, 28, 124] (by decide))
  · exact (low h hv1 hv2 60 [59, 58, 64, 44, 28, 124] (by decide))
  · exact (low h hv1 hv2 60 [59, 58, 64, 52, 28, 124] (by decide))
  · exact (low h hv1 hv2 60 [59, 58, 64, 52, 44, 124] (by decide))
  · exact (low h hv1 hv2 60 [59, 58, 64, 52, 44, 28] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg55 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 880 ≤ i) (hhi : i < 896) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 880 ∨ i = 881 ∨ i = 882 ∨ i = 883 ∨ i = 884 ∨ i = 885 ∨ i = 886 ∨ i = 887 ∨ i = 888 ∨ i = 889 ∨ i = 890 ∨ i = 891 ∨ i = 892 ∨ i = 893 ∨ i = 894 ∨ i = 895 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 59 0 0 (by decide))
  · exact (bitC h hv1 hv2 59 0 2 (by decide))
  · exact (bitC h hv1 hv2 59 0 3 (by decide))
  · exact (bitC h hv1 hv2 59 0 4 (by decide))
  · exact (bitC h hv1 hv2 59 0 5 (by decide))
  · exact (up h hv1 hv2 61 [62, 63, 57] (by decide))
  · exact (up h hv1 hv2 61 [62, 63, 53] (by decide))
  · exact (up h hv1 hv2 61 [62, 63, 45] (by decide))
  · exact (up h hv1 hv2 61 [62, 63, 29] (by decide))
  · exact (up h hv1 hv2 61 [62, 57, 45] (by decide))
  · exact (up h hv1 hv2 61 [62, 57, 29] (by decide))
  · exact (up h hv1 hv2 61 [62, 53, 45] (by decide))
  · exact (up h hv1 hv2 61 [62, 53, 29] (by decide))
  · exact (low h hv1 hv2 61 [63, 57, 53, 45, 29, 125] (by decide))
  · exact (cycle h hv1 hv2 [61, 62, 125, 126] (by decide))
  · exact (bitC h hv1 hv2 60 0 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg56 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 896 ≤ i) (hhi : i < 912) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 896 ∨ i = 897 ∨ i = 898 ∨ i = 899 ∨ i = 900 ∨ i = 901 ∨ i = 902 ∨ i = 903 ∨ i = 904 ∨ i = 905 ∨ i = 906 ∨ i = 907 ∨ i = 908 ∨ i = 909 ∨ i = 910 ∨ i = 911 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 60 0 3 (by decide))
  · exact (bitC h hv1 hv2 60 0 4 (by decide))
  · exact (up h hv1 hv2 62 [61, 64, 126] (by decide))
  · exact (up h hv1 hv2 62 [61, 58, 126] (by decide))
  · exact (up h hv1 hv2 62 [61, 54, 126] (by decide))
  · exact (up h hv1 hv2 62 [61, 46, 126] (by decide))
  · exact (up h hv1 hv2 62 [61, 30, 126] (by decide))
  · exact (up h hv1 hv2 62 [64, 58, 126] (by decide))
  · exact (up h hv1 hv2 62 [64, 54, 126] (by decide))
  · exact (up h hv1 hv2 62 [64, 46, 126] (by decide))
  · exact (up h hv1 hv2 62 [64, 30, 126] (by decide))
  · exact (up h hv1 hv2 62 [58, 54, 126] (by decide))
  · exact (up h hv1 hv2 62 [58, 46, 126] (by decide))
  · exact (up h hv1 hv2 62 [58, 30, 126] (by decide))
  · exact (up h hv1 hv2 62 [54, 46, 126] (by decide))
  · exact (up h hv1 hv2 62 [54, 30, 126] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg57 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 912 ≤ i) (hhi : i < 928) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 912 ∨ i = 913 ∨ i = 914 ∨ i = 915 ∨ i = 916 ∨ i = 917 ∨ i = 918 ∨ i = 919 ∨ i = 920 ∨ i = 921 ∨ i = 922 ∨ i = 923 ∨ i = 924 ∨ i = 925 ∨ i = 926 ∨ i = 927 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 62 [46, 30, 126] (by decide))
  · exact (low h hv1 hv2 62 [61, 64, 58, 54, 46, 30] (by decide))
  · exact (bitC h hv1 hv2 61 0 1 (by decide))
  · exact (bitC h hv1 hv2 61 0 2 (by decide))
  · exact (bitC h hv1 hv2 61 0 3 (by decide))
  · exact (bitC h hv1 hv2 61 0 4 (by decide))
  · exact (bitC h hv1 hv2 61 0 5 (by decide))
  · exact (up h hv1 hv2 63 [61, 59, 55] (by decide))
  · exact (up h hv1 hv2 63 [61, 59, 47] (by decide))
  · exact (up h hv1 hv2 63 [61, 55, 47] (by decide))
  · exact (up h hv1 hv2 63 [61, 55, 31] (by decide))
  · exact (up h hv1 hv2 63 [61, 47, 127] (by decide))
  · exact (up h hv1 hv2 63 [61, 31, 127] (by decide))
  · exact (up h hv1 hv2 63 [59, 55, 47] (by decide))
  · exact (up h hv1 hv2 63 [59, 55, 31] (by decide))
  · exact (up h hv1 hv2 63 [59, 55, 127] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg58 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 928 ≤ i) (hhi : i < 944) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 928 ∨ i = 929 ∨ i = 930 ∨ i = 931 ∨ i = 932 ∨ i = 933 ∨ i = 934 ∨ i = 935 ∨ i = 936 ∨ i = 937 ∨ i = 938 ∨ i = 939 ∨ i = 940 ∨ i = 941 ∨ i = 942 ∨ i = 943 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 63 [59, 47, 31] (by decide))
  · exact (up h hv1 hv2 63 [59, 47, 127] (by decide))
  · exact (up h hv1 hv2 63 [55, 47, 31] (by decide))
  · exact (up h hv1 hv2 63 [55, 31, 127] (by decide))
  · exact (up h hv1 hv2 63 [47, 31, 127] (by decide))
  · exact (low h hv1 hv2 63 [61, 59, 55, 47, 31, 127] (by decide))
  · exact (low h hv1 hv2 63 [64, 59, 55, 47, 31, 127] (by decide))
  · exact (low h hv1 hv2 63 [64, 61, 55, 47, 31, 127] (by decide))
  · exact (low h hv1 hv2 63 [64, 61, 59, 47, 31, 127] (by decide))
  · exact (low h hv1 hv2 63 [64, 61, 59, 55, 31, 127] (by decide))
  · exact (low h hv1 hv2 63 [64, 61, 59, 55, 47, 127] (by decide))
  · exact (low h hv1 hv2 63 [64, 61, 59, 55, 47, 31] (by decide))
  · exact (bitC h hv1 hv2 62 0 0 (by decide))
  · exact (bitC h hv1 hv2 62 0 3 (by decide))
  · exact (bitC h hv1 hv2 62 0 4 (by decide))
  · exact (bitC h hv1 hv2 62 0 5 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg59 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 944 ≤ i) (hhi : i < 960) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 944 ∨ i = 945 ∨ i = 946 ∨ i = 947 ∨ i = 948 ∨ i = 949 ∨ i = 950 ∨ i = 951 ∨ i = 952 ∨ i = 953 ∨ i = 954 ∨ i = 955 ∨ i = 956 ∨ i = 957 ∨ i = 958 ∨ i = 959 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 64 [63, 62, 60] (by decide))
  · exact (up h hv1 hv2 64 [63, 62, 56] (by decide))
  · exact (up h hv1 hv2 64 [63, 62, 48] (by decide))
  · exact (up h hv1 hv2 64 [63, 62, 32] (by decide))
  · exact (up h hv1 hv2 64 [62, 60, 56] (by decide))
  · exact (up h hv1 hv2 64 [62, 60, 48] (by decide))
  · exact (up h hv1 hv2 64 [62, 60, 32] (by decide))
  · exact (up h hv1 hv2 64 [62, 56, 48] (by decide))
  · exact (up h hv1 hv2 64 [62, 56, 32] (by decide))
  · exact (up h hv1 hv2 64 [62, 48, 32] (by decide))
  · exact (up h hv1 hv2 65 [66, 67, 1] (by decide))
  · exact (up h hv1 hv2 65 [67, 81, 1] (by decide))
  · exact (up h hv1 hv2 65 [67, 97, 1] (by decide))
  · exact (low h hv1 hv2 65 [66, 67, 69, 73, 81, 97] (by decide))
  · exact (bitC h hv1 hv2 0 1 0 (by decide))
  · exact (conC h hv1 hv2 6 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg60 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 960 ≤ i) (hhi : i < 976) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 960 ∨ i = 961 ∨ i = 962 ∨ i = 963 ∨ i = 964 ∨ i = 965 ∨ i = 966 ∨ i = 967 ∨ i = 968 ∨ i = 969 ∨ i = 970 ∨ i = 971 ∨ i = 972 ∨ i = 973 ∨ i = 974 ∨ i = 975 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 0 1 1 (by decide))
  · exact (conC h hv1 hv2 7 (by decide))
  · exact (bitC h hv1 hv2 0 1 2 (by decide))
  · exact (conC h hv1 hv2 8 (by decide))
  · exact (bitC h hv1 hv2 0 1 3 (by decide))
  · exact (conC h hv1 hv2 9 (by decide))
  · exact (bitC h hv1 hv2 0 1 4 (by decide))
  · exact (conC h hv1 hv2 10 (by decide))
  · exact (bitC h hv1 hv2 0 1 5 (by decide))
  · exact (conC h hv1 hv2 11 (by decide))
  · exact (up h hv1 hv2 66 [65, 68, 70] (by decide))
  · exact (up h hv1 hv2 66 [65, 68, 74] (by decide))
  · exact (up h hv1 hv2 66 [65, 68, 82] (by decide))
  · exact (up h hv1 hv2 66 [65, 68, 98] (by decide))
  · exact (up h hv1 hv2 66 [65, 70, 74] (by decide))
  · exact (up h hv1 hv2 66 [65, 70, 82] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg61 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 976 ≤ i) (hhi : i < 992) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 976 ∨ i = 977 ∨ i = 978 ∨ i = 979 ∨ i = 980 ∨ i = 981 ∨ i = 982 ∨ i = 983 ∨ i = 984 ∨ i = 985 ∨ i = 986 ∨ i = 987 ∨ i = 988 ∨ i = 989 ∨ i = 990 ∨ i = 991 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 66 [65, 70, 98] (by decide))
  · exact (up h hv1 hv2 66 [65, 74, 82] (by decide))
  · exact (up h hv1 hv2 66 [65, 74, 98] (by decide))
  · exact (up h hv1 hv2 66 [65, 82, 98] (by decide))
  · exact (low h hv1 hv2 66 [68, 70, 74, 82, 98, 2] (by decide))
  · exact (up h hv1 hv2 67 [68, 65, 71] (by decide))
  · exact (up h hv1 hv2 67 [68, 65, 75] (by decide))
  · exact (up h hv1 hv2 67 [68, 65, 83] (by decide))
  · exact (up h hv1 hv2 67 [68, 65, 99] (by decide))
  · exact (up h hv1 hv2 67 [65, 71, 75] (by decide))
  · exact (up h hv1 hv2 67 [65, 71, 83] (by decide))
  · exact (up h hv1 hv2 67 [65, 71, 99] (by decide))
  · exact (up h hv1 hv2 67 [65, 75, 83] (by decide))
  · exact (up h hv1 hv2 67 [65, 75, 99] (by decide))
  · exact (up h hv1 hv2 67 [65, 83, 99] (by decide))
  · exact (low h hv1 hv2 67 [68, 71, 75, 83, 99, 3] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg62 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 992 ≤ i) (hhi : i < 1008) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 992 ∨ i = 993 ∨ i = 994 ∨ i = 995 ∨ i = 996 ∨ i = 997 ∨ i = 998 ∨ i = 999 ∨ i = 1000 ∨ i = 1001 ∨ i = 1002 ∨ i = 1003 ∨ i = 1004 ∨ i = 1005 ∨ i = 1006 ∨ i = 1007 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 2 1 0 (by decide))
  · exact (bitC h hv1 hv2 2 1 1 (by decide))
  · exact (bitC h hv1 hv2 2 1 2 (by decide))
  · exact (bitC h hv1 hv2 2 1 5 (by decide))
  · exact (up h hv1 hv2 68 [67, 72, 76] (by decide))
  · exact (up h hv1 hv2 68 [67, 72, 84] (by decide))
  · exact (up h hv1 hv2 68 [67, 72, 100] (by decide))
  · exact (up h hv1 hv2 68 [67, 76, 84] (by decide))
  · exact (up h hv1 hv2 68 [67, 76, 100] (by decide))
  · exact (up h hv1 hv2 68 [67, 84, 100] (by decide))
  · exact (up h hv1 hv2 68 [66, 72, 76] (by decide))
  · exact (up h hv1 hv2 68 [66, 72, 84] (by decide))
  · exact (up h hv1 hv2 68 [66, 72, 100] (by decide))
  · exact (up h hv1 hv2 68 [66, 76, 84] (by decide))
  · exact (up h hv1 hv2 68 [66, 76, 100] (by decide))
  · exact (up h hv1 hv2 68 [66, 84, 100] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg63 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1008 ≤ i) (hhi : i < 1024) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1008 ∨ i = 1009 ∨ i = 1010 ∨ i = 1011 ∨ i = 1012 ∨ i = 1013 ∨ i = 1014 ∨ i = 1015 ∨ i = 1016 ∨ i = 1017 ∨ i = 1018 ∨ i = 1019 ∨ i = 1020 ∨ i = 1021 ∨ i = 1022 ∨ i = 1023 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 68 [72, 76, 84] (by decide))
  · exact (up h hv1 hv2 68 [72, 76, 100] (by decide))
  · exact (up h hv1 hv2 68 [72, 84, 100] (by decide))
  · exact (up h hv1 hv2 68 [72, 84, 4] (by decide))
  · exact (up h hv1 hv2 68 [76, 84, 100] (by decide))
  · exact (up h hv1 hv2 68 [76, 84, 4] (by decide))
  · exact (up h hv1 hv2 68 [84, 100, 4] (by decide))
  · exact (low h hv1 hv2 68 [67, 66, 72, 76, 100, 4] (by decide))
  · exact (cycle h hv1 hv2 [68, 72, 76, 80] (by decide))
  · exact (cycle h hv1 hv2 [68, 84, 100, 116] (by decide))
  · exact (bitC h hv1 hv2 3 1 0 (by decide))
  · exact (up h hv1 hv2 69 [70, 65, 77] (by decide))
  · exact (up h hv1 hv2 69 [71, 65, 77] (by decide))
  · exact (up h hv1 hv2 69 [65, 77, 85] (by decide))
  · exact (up h hv1 hv2 69 [65, 77, 101] (by decide))
  · exact (up h hv1 hv2 70 [72, 66, 86] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg64 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1024 ≤ i) (hhi : i < 1040) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1024 ∨ i = 1025 ∨ i = 1026 ∨ i = 1027 ∨ i = 1028 ∨ i = 1029 ∨ i = 1030 ∨ i = 1031 ∨ i = 1032 ∨ i = 1033 ∨ i = 1034 ∨ i = 1035 ∨ i = 1036 ∨ i = 1037 ∨ i = 1038 ∨ i = 1039 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 70 [72, 78, 86] (by decide))
  · exact (up h hv1 hv2 70 [72, 86, 102] (by decide))
  · exact (up h hv1 hv2 70 [72, 86, 6] (by decide))
  · exact (up h hv1 hv2 70 [66, 78, 86] (by decide))
  · exact (up h hv1 hv2 70 [66, 78, 102] (by decide))
  · exact (up h hv1 hv2 70 [66, 86, 102] (by decide))
  · exact (up h hv1 hv2 70 [78, 86, 102] (by decide))
  · exact (up h hv1 hv2 70 [78, 86, 6] (by decide))
  · exact (up h hv1 hv2 70 [86, 102, 6] (by decide))
  · exact (low h hv1 hv2 70 [69, 72, 66, 78, 102, 6] (by decide))
  · exact (low h hv1 hv2 70 [69, 72, 66, 78, 86, 6] (by decide))
  · exact (bitC h hv1 hv2 5 1 0 (by decide))
  · exact (bitC h hv1 hv2 5 1 2 (by decide))
  · exact (bitC h hv1 hv2 5 1 3 (by decide))
  · exact (bitC h hv1 hv2 5 1 5 (by decide))
  · exact (up h hv1 hv2 71 [72, 67, 87] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg65 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1040 ≤ i) (hhi : i < 1056) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1040 ∨ i = 1041 ∨ i = 1042 ∨ i = 1043 ∨ i = 1044 ∨ i = 1045 ∨ i = 1046 ∨ i = 1047 ∨ i = 1048 ∨ i = 1049 ∨ i = 1050 ∨ i = 1051 ∨ i = 1052 ∨ i = 1053 ∨ i = 1054 ∨ i = 1055 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 71 [72, 67, 103] (by decide))
  · exact (up h hv1 hv2 71 [72, 79, 87] (by decide))
  · exact (up h hv1 hv2 71 [72, 87, 103] (by decide))
  · exact (up h hv1 hv2 71 [72, 87, 7] (by decide))
  · exact (up h hv1 hv2 71 [67, 79, 87] (by decide))
  · exact (up h hv1 hv2 71 [67, 87, 103] (by decide))
  · exact (up h hv1 hv2 71 [79, 87, 103] (by decide))
  · exact (up h hv1 hv2 71 [87, 103, 7] (by decide))
  · exact (low h hv1 hv2 71 [72, 69, 67, 79, 103, 7] (by decide))
  · exact (cycle h hv1 hv2 [71, 72, 87, 88] (by decide))
  · exact (cycle h hv1 hv2 [71, 87, 103, 119] (by decide))
  · exact (bitC h hv1 hv2 6 1 1 (by decide))
  · exact (up h hv1 hv2 72 [71, 70, 80] (by decide))
  · exact (up h hv1 hv2 72 [71, 80, 8] (by decide))
  · exact (up h hv1 hv2 72 [70, 68, 80] (by decide))
  · exact (up h hv1 hv2 72 [70, 80, 8] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg66 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1056 ≤ i) (hhi : i < 1072) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1056 ∨ i = 1057 ∨ i = 1058 ∨ i = 1059 ∨ i = 1060 ∨ i = 1061 ∨ i = 1062 ∨ i = 1063 ∨ i = 1064 ∨ i = 1065 ∨ i = 1066 ∨ i = 1067 ∨ i = 1068 ∨ i = 1069 ∨ i = 1070 ∨ i = 1071 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 72 [70, 104, 8] (by decide))
  · exact (up h hv1 hv2 72 [68, 80, 88] (by decide))
  · exact (up h hv1 hv2 72 [80, 88, 8] (by decide))
  · exact (up h hv1 hv2 72 [80, 104, 8] (by decide))
  · exact (low h hv1 hv2 72 [71, 70, 68, 80, 88, 104] (by decide))
  · exact (cycle h hv1 hv2 [72, 80, 104, 112] (by decide))
  · exact (up h hv1 hv2 73 [74, 77, 65] (by decide))
  · exact (up h hv1 hv2 73 [75, 77, 65] (by decide))
  · exact (up h hv1 hv2 73 [77, 65, 89] (by decide))
  · exact (up h hv1 hv2 73 [77, 65, 105] (by decide))
  · exact (up h hv1 hv2 74 [76, 78, 66] (by decide))
  · exact (up h hv1 hv2 74 [76, 78, 90] (by decide))
  · exact (up h hv1 hv2 74 [76, 78, 106] (by decide))
  · exact (up h hv1 hv2 74 [76, 66, 90] (by decide))
  · exact (up h hv1 hv2 74 [76, 66, 106] (by decide))
  · exact (up h hv1 hv2 74 [76, 90, 106] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg67 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1072 ≤ i) (hhi : i < 1088) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1072 ∨ i = 1073 ∨ i = 1074 ∨ i = 1075 ∨ i = 1076 ∨ i = 1077 ∨ i = 1078 ∨ i = 1079 ∨ i = 1080 ∨ i = 1081 ∨ i = 1082 ∨ i = 1083 ∨ i = 1084 ∨ i = 1085 ∨ i = 1086 ∨ i = 1087 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 74 [76, 90, 10] (by decide))
  · exact (up h hv1 hv2 74 [76, 106, 10] (by decide))
  · exact (up h hv1 hv2 74 [78, 66, 106] (by decide))
  · exact (up h hv1 hv2 74 [78, 90, 106] (by decide))
  · exact (up h hv1 hv2 74 [66, 90, 106] (by decide))
  · exact (up h hv1 hv2 74 [90, 106, 10] (by decide))
  · exact (low h hv1 hv2 74 [73, 78, 66, 90, 106, 10] (by decide))
  · exact (low h hv1 hv2 74 [73, 76, 78, 66, 106, 10] (by decide))
  · exact (low h hv1 hv2 74 [73, 76, 78, 66, 90, 10] (by decide))
  · exact (cycle h hv1 hv2 [74, 76, 90, 92] (by decide))
  · exact (cycle h hv1 hv2 [74, 76, 106, 108] (by decide))
  · exact (bitC h hv1 hv2 9 1 0 (by decide))
  · exact (bitC h hv1 hv2 9 1 1 (by decide))
  · exact (bitC h hv1 hv2 9 1 2 (by decide))
  · exact (bitC h hv1 hv2 9 1 3 (by decide))
  · exact (bitC h hv1 hv2 9 1 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg68 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1088 ≤ i) (hhi : i < 1104) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1088 ∨ i = 1089 ∨ i = 1090 ∨ i = 1091 ∨ i = 1092 ∨ i = 1093 ∨ i = 1094 ∨ i = 1095 ∨ i = 1096 ∨ i = 1097 ∨ i = 1098 ∨ i = 1099 ∨ i = 1100 ∨ i = 1101 ∨ i = 1102 ∨ i = 1103 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 9 1 5 (by decide))
  · exact (up h hv1 hv2 75 [76, 79, 91] (by decide))
  · exact (up h hv1 hv2 75 [76, 79, 107] (by decide))
  · exact (up h hv1 hv2 75 [76, 67, 91] (by decide))
  · exact (up h hv1 hv2 75 [76, 67, 107] (by decide))
  · exact (up h hv1 hv2 75 [76, 67, 11] (by decide))
  · exact (up h hv1 hv2 75 [76, 91, 107] (by decide))
  · exact (up h hv1 hv2 75 [76, 91, 11] (by decide))
  · exact (up h hv1 hv2 75 [76, 107, 11] (by decide))
  · exact (up h hv1 hv2 75 [79, 67, 91] (by decide))
  · exact (up h hv1 hv2 75 [79, 91, 107] (by decide))
  · exact (up h hv1 hv2 75 [67, 91, 107] (by decide))
  · exact (up h hv1 hv2 75 [91, 107, 11] (by decide))
  · exact (low h hv1 hv2 75 [73, 79, 67, 91, 107, 11] (by decide))
  · exact (low h hv1 hv2 75 [76, 73, 79, 91, 107, 11] (by decide))
  · exact (low h hv1 hv2 75 [76, 73, 79, 67, 107, 11] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg69 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1104 ≤ i) (hhi : i < 1120) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1104 ∨ i = 1105 ∨ i = 1106 ∨ i = 1107 ∨ i = 1108 ∨ i = 1109 ∨ i = 1110 ∨ i = 1111 ∨ i = 1112 ∨ i = 1113 ∨ i = 1114 ∨ i = 1115 ∨ i = 1116 ∨ i = 1117 ∨ i = 1118 ∨ i = 1119 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 75 [76, 73, 79, 67, 91, 11] (by decide))
  · exact (cycle h hv1 hv2 [75, 76, 91, 92] (by decide))
  · exact (cycle h hv1 hv2 [75, 76, 107, 108] (by decide))
  · exact (cycle h hv1 hv2 [75, 91, 107, 123] (by decide))
  · exact (bitC h hv1 hv2 10 1 1 (by decide))
  · exact (bitC h hv1 hv2 10 1 3 (by decide))
  · exact (bitC h hv1 hv2 10 1 4 (by decide))
  · exact (bitC h hv1 hv2 10 1 5 (by decide))
  · exact (up h hv1 hv2 76 [75, 74, 80] (by decide))
  · exact (up h hv1 hv2 76 [75, 74, 12] (by decide))
  · exact (up h hv1 hv2 76 [75, 80, 68] (by decide))
  · exact (up h hv1 hv2 76 [75, 80, 92] (by decide))
  · exact (up h hv1 hv2 76 [75, 80, 12] (by decide))
  · exact (up h hv1 hv2 76 [74, 80, 68] (by decide))
  · exact (up h hv1 hv2 76 [74, 80, 92] (by decide))
  · exact (up h hv1 hv2 76 [74, 80, 108] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg70 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1120 ≤ i) (hhi : i < 1136) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1120 ∨ i = 1121 ∨ i = 1122 ∨ i = 1123 ∨ i = 1124 ∨ i = 1125 ∨ i = 1126 ∨ i = 1127 ∨ i = 1128 ∨ i = 1129 ∨ i = 1130 ∨ i = 1131 ∨ i = 1132 ∨ i = 1133 ∨ i = 1134 ∨ i = 1135 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 76 [74, 80, 12] (by decide))
  · exact (up h hv1 hv2 76 [74, 68, 12] (by decide))
  · exact (up h hv1 hv2 76 [80, 68, 12] (by decide))
  · exact (up h hv1 hv2 76 [80, 92, 12] (by decide))
  · exact (up h hv1 hv2 76 [80, 108, 12] (by decide))
  · exact (low h hv1 hv2 76 [74, 80, 68, 92, 108, 12] (by decide))
  · exact (low h hv1 hv2 76 [75, 80, 68, 92, 108, 12] (by decide))
  · exact (low h hv1 hv2 76 [75, 74, 68, 92, 108, 12] (by decide))
  · exact (low h hv1 hv2 76 [75, 74, 80, 92, 108, 12] (by decide))
  · exact (low h hv1 hv2 76 [75, 74, 80, 68, 108, 12] (by decide))
  · exact (low h hv1 hv2 76 [75, 74, 80, 68, 92, 12] (by decide))
  · exact (cycle h hv1 hv2 [76, 80, 108, 112] (by decide))
  · exact (bitC h hv1 hv2 11 1 0 (by decide))
  · exact (bitC h hv1 hv2 11 1 1 (by decide))
  · exact (bitC h hv1 hv2 11 1 2 (by decide))
  · exact (bitC h hv1 hv2 11 1 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg71 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1136 ≤ i) (hhi : i < 1152) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1136 ∨ i = 1137 ∨ i = 1138 ∨ i = 1139 ∨ i = 1140 ∨ i = 1141 ∨ i = 1142 ∨ i = 1143 ∨ i = 1144 ∨ i = 1145 ∨ i = 1146 ∨ i = 1147 ∨ i = 1148 ∨ i = 1149 ∨ i = 1150 ∨ i = 1151 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 11 1 5 (by decide))
  · exact (up h hv1 hv2 77 [78, 79, 13] (by decide))
  · exact (up h hv1 hv2 77 [78, 93, 13] (by decide))
  · exact (up h hv1 hv2 77 [78, 109, 13] (by decide))
  · exact (up h hv1 hv2 77 [79, 93, 13] (by decide))
  · exact (up h hv1 hv2 77 [79, 109, 13] (by decide))
  · exact (low h hv1 hv2 77 [78, 79, 73, 69, 93, 109] (by decide))
  · exact (bitC h hv1 hv2 12 1 0 (by decide))
  · exact (bitC h hv1 hv2 12 1 1 (by decide))
  · exact (bitC h hv1 hv2 12 1 2 (by decide))
  · exact (bitC h hv1 hv2 12 1 3 (by decide))
  · exact (bitC h hv1 hv2 12 1 4 (by decide))
  · exact (bitC h hv1 hv2 12 1 5 (by decide))
  · exact (up h hv1 hv2 78 [77, 80, 74] (by decide))
  · exact (up h hv1 hv2 78 [77, 80, 70] (by decide))
  · exact (up h hv1 hv2 78 [77, 80, 94] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg72 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1152 ≤ i) (hhi : i < 1168) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1152 ∨ i = 1153 ∨ i = 1154 ∨ i = 1155 ∨ i = 1156 ∨ i = 1157 ∨ i = 1158 ∨ i = 1159 ∨ i = 1160 ∨ i = 1161 ∨ i = 1162 ∨ i = 1163 ∨ i = 1164 ∨ i = 1165 ∨ i = 1166 ∨ i = 1167 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 78 [77, 80, 110] (by decide))
  · exact (up h hv1 hv2 78 [77, 74, 70] (by decide))
  · exact (low h hv1 hv2 78 [80, 74, 70, 94, 110, 14] (by decide))
  · exact (bitC h hv1 hv2 13 1 2 (by decide))
  · exact (bitC h hv1 hv2 13 1 3 (by decide))
  · exact (up h hv1 hv2 79 [80, 77, 75] (by decide))
  · exact (up h hv1 hv2 79 [80, 77, 71] (by decide))
  · exact (up h hv1 hv2 79 [80, 77, 95] (by decide))
  · exact (up h hv1 hv2 79 [80, 77, 111] (by decide))
  · exact (up h hv1 hv2 79 [77, 75, 95] (by decide))
  · exact (up h hv1 hv2 79 [77, 75, 111] (by decide))
  · exact (up h hv1 hv2 79 [77, 71, 111] (by decide))
  · exact (up h hv1 hv2 79 [77, 95, 111] (by decide))
  · exact (low h hv1 hv2 79 [80, 75, 71, 95, 111, 15] (by decide))
  · exact (bitC h hv1 hv2 14 1 3 (by decide))
  · exact (up h hv1 hv2 80 [79, 76, 72] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg73 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1168 ≤ i) (hhi : i < 1184) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1168 ∨ i = 1169 ∨ i = 1170 ∨ i = 1171 ∨ i = 1172 ∨ i = 1173 ∨ i = 1174 ∨ i = 1175 ∨ i = 1176 ∨ i = 1177 ∨ i = 1178 ∨ i = 1179 ∨ i = 1180 ∨ i = 1181 ∨ i = 1182 ∨ i = 1183 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 80 [79, 76, 112] (by decide))
  · exact (up h hv1 hv2 80 [79, 72, 112] (by decide))
  · exact (up h hv1 hv2 80 [78, 76, 72] (by decide))
  · exact (up h hv1 hv2 80 [78, 76, 112] (by decide))
  · exact (up h hv1 hv2 80 [78, 72, 112] (by decide))
  · exact (up h hv1 hv2 80 [76, 72, 112] (by decide))
  · exact (up h hv1 hv2 80 [76, 72, 16] (by decide))
  · exact (up h hv1 hv2 80 [76, 112, 16] (by decide))
  · exact (up h hv1 hv2 80 [72, 112, 16] (by decide))
  · exact (low h hv1 hv2 80 [79, 78, 72, 96, 112, 16] (by decide))
  · exact (low h hv1 hv2 80 [79, 78, 76, 72, 96, 16] (by decide))
  · exact (bitC h hv1 hv2 15 1 0 (by decide))
  · exact (bitC h hv1 hv2 15 1 1 (by decide))
  · exact (bitC h hv1 hv2 15 1 2 (by decide))
  · exact (bitC h hv1 hv2 15 1 3 (by decide))
  · exact (bitC h hv1 hv2 15 1 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg74 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1184 ≤ i) (hhi : i < 1200) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1184 ∨ i = 1185 ∨ i = 1186 ∨ i = 1187 ∨ i = 1188 ∨ i = 1189 ∨ i = 1190 ∨ i = 1191 ∨ i = 1192 ∨ i = 1193 ∨ i = 1194 ∨ i = 1195 ∨ i = 1196 ∨ i = 1197 ∨ i = 1198 ∨ i = 1199 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 81 [82, 65, 113] (by decide))
  · exact (up h hv1 hv2 81 [83, 65, 113] (by decide))
  · exact (up h hv1 hv2 81 [85, 65, 113] (by decide))
  · exact (up h hv1 hv2 81 [89, 65, 113] (by decide))
  · exact (up h hv1 hv2 82 [84, 86, 90] (by decide))
  · exact (up h hv1 hv2 82 [84, 86, 66] (by decide))
  · exact (up h hv1 hv2 82 [84, 86, 114] (by decide))
  · exact (up h hv1 hv2 82 [84, 86, 18] (by decide))
  · exact (up h hv1 hv2 82 [84, 90, 66] (by decide))
  · exact (up h hv1 hv2 82 [84, 90, 114] (by decide))
  · exact (up h hv1 hv2 82 [84, 90, 18] (by decide))
  · exact (up h hv1 hv2 82 [84, 66, 114] (by decide))
  · exact (up h hv1 hv2 82 [84, 114, 18] (by decide))
  · exact (up h hv1 hv2 82 [86, 90, 66] (by decide))
  · exact (up h hv1 hv2 82 [86, 90, 114] (by decide))
  · exact (low h hv1 hv2 82 [81, 86, 90, 66, 114, 18] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg75 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1200 ≤ i) (hhi : i < 1216) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1200 ∨ i = 1201 ∨ i = 1202 ∨ i = 1203 ∨ i = 1204 ∨ i = 1205 ∨ i = 1206 ∨ i = 1207 ∨ i = 1208 ∨ i = 1209 ∨ i = 1210 ∨ i = 1211 ∨ i = 1212 ∨ i = 1213 ∨ i = 1214 ∨ i = 1215 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (cycle h hv1 hv2 [82, 84, 86, 88] (by decide))
  · exact (cycle h hv1 hv2 [82, 84, 90, 92] (by decide))
  · exact (bitC h hv1 hv2 17 1 0 (by decide))
  · exact (up h hv1 hv2 83 [84, 87, 91] (by decide))
  · exact (up h hv1 hv2 83 [84, 87, 67] (by decide))
  · exact (up h hv1 hv2 83 [84, 87, 115] (by decide))
  · exact (up h hv1 hv2 83 [84, 87, 19] (by decide))
  · exact (up h hv1 hv2 83 [84, 91, 67] (by decide))
  · exact (up h hv1 hv2 83 [84, 91, 115] (by decide))
  · exact (up h hv1 hv2 83 [87, 91, 67] (by decide))
  · exact (up h hv1 hv2 83 [87, 91, 115] (by decide))
  · exact (low h hv1 hv2 83 [81, 87, 91, 67, 115, 19] (by decide))
  · exact (low h hv1 hv2 83 [84, 81, 91, 67, 115, 19] (by decide))
  · exact (cycle h hv1 hv2 [83, 84, 87, 88] (by decide))
  · exact (cycle h hv1 hv2 [83, 84, 91, 92] (by decide))
  · exact (cycle h hv1 hv2 [83, 87, 91, 95] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg76 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1216 ≤ i) (hhi : i < 1232) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1216 ∨ i = 1217 ∨ i = 1218 ∨ i = 1219 ∨ i = 1220 ∨ i = 1221 ∨ i = 1222 ∨ i = 1223 ∨ i = 1224 ∨ i = 1225 ∨ i = 1226 ∨ i = 1227 ∨ i = 1228 ∨ i = 1229 ∨ i = 1230 ∨ i = 1231 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 18 1 1 (by decide))
  · exact (bitC h hv1 hv2 18 1 3 (by decide))
  · exact (bitC h hv1 hv2 18 1 4 (by decide))
  · exact (bitC h hv1 hv2 18 1 5 (by decide))
  · exact (up h hv1 hv2 84 [83, 82, 92] (by decide))
  · exact (up h hv1 hv2 84 [83, 82, 68] (by decide))
  · exact (up h hv1 hv2 84 [83, 82, 116] (by decide))
  · exact (up h hv1 hv2 84 [83, 92, 68] (by decide))
  · exact (up h hv1 hv2 84 [83, 68, 116] (by decide))
  · exact (up h hv1 hv2 84 [82, 92, 68] (by decide))
  · exact (up h hv1 hv2 84 [82, 92, 116] (by decide))
  · exact (up h hv1 hv2 84 [82, 68, 116] (by decide))
  · exact (up h hv1 hv2 84 [88, 92, 68] (by decide))
  · exact (up h hv1 hv2 84 [88, 68, 116] (by decide))
  · exact (up h hv1 hv2 84 [92, 68, 20] (by decide))
  · exact (low h hv1 hv2 84 [82, 88, 92, 68, 116, 20] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg77 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1232 ≤ i) (hhi : i < 1248) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1232 ∨ i = 1233 ∨ i = 1234 ∨ i = 1235 ∨ i = 1236 ∨ i = 1237 ∨ i = 1238 ∨ i = 1239 ∨ i = 1240 ∨ i = 1241 ∨ i = 1242 ∨ i = 1243 ∨ i = 1244 ∨ i = 1245 ∨ i = 1246 ∨ i = 1247 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 84 [83, 88, 92, 68, 116, 20] (by decide))
  · exact (low h hv1 hv2 84 [83, 82, 92, 68, 116, 20] (by decide))
  · exact (low h hv1 hv2 84 [83, 82, 88, 68, 116, 20] (by decide))
  · exact (low h hv1 hv2 84 [83, 82, 88, 92, 116, 20] (by decide))
  · exact (low h hv1 hv2 84 [83, 82, 88, 92, 68, 20] (by decide))
  · exact (cycle h hv1 hv2 [84, 92, 116, 124] (by decide))
  · exact (bitC h hv1 hv2 19 1 0 (by decide))
  · exact (bitC h hv1 hv2 19 1 1 (by decide))
  · exact (bitC h hv1 hv2 19 1 3 (by decide))
  · exact (bitC h hv1 hv2 19 1 4 (by decide))
  · exact (bitC h hv1 hv2 19 1 5 (by decide))
  · exact (up h hv1 hv2 85 [86, 87, 93] (by decide))
  · exact (up h hv1 hv2 85 [86, 87, 117] (by decide))
  · exact (up h hv1 hv2 85 [86, 87, 21] (by decide))
  · exact (up h hv1 hv2 85 [86, 93, 117] (by decide))
  · exact (up h hv1 hv2 85 [87, 93, 117] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg78 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1248 ≤ i) (hhi : i < 1264) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1248 ∨ i = 1249 ∨ i = 1250 ∨ i = 1251 ∨ i = 1252 ∨ i = 1253 ∨ i = 1254 ∨ i = 1255 ∨ i = 1256 ∨ i = 1257 ∨ i = 1258 ∨ i = 1259 ∨ i = 1260 ∨ i = 1261 ∨ i = 1262 ∨ i = 1263 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 85 [87, 81, 93, 69, 117, 21] (by decide))
  · exact (low h hv1 hv2 85 [86, 87, 81, 93, 69, 21] (by decide))
  · exact (cycle h hv1 hv2 [85, 86, 87, 88] (by decide))
  · exact (bitC h hv1 hv2 20 1 2 (by decide))
  · exact (bitC h hv1 hv2 20 1 4 (by decide))
  · exact (up h hv1 hv2 86 [85, 82, 94] (by decide))
  · exact (up h hv1 hv2 86 [85, 82, 70] (by decide))
  · exact (up h hv1 hv2 86 [85, 82, 118] (by decide))
  · exact (up h hv1 hv2 86 [85, 94, 70] (by decide))
  · exact (up h hv1 hv2 86 [85, 70, 118] (by decide))
  · exact (up h hv1 hv2 86 [82, 94, 70] (by decide))
  · exact (low h hv1 hv2 86 [88, 82, 94, 70, 118, 22] (by decide))
  · exact (low h hv1 hv2 86 [85, 82, 94, 70, 118, 22] (by decide))
  · exact (low h hv1 hv2 86 [85, 88, 94, 70, 118, 22] (by decide))
  · exact (low h hv1 hv2 86 [85, 88, 82, 70, 118, 22] (by decide))
  · exact (low h hv1 hv2 86 [85, 88, 82, 94, 118, 22] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg79 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1264 ≤ i) (hhi : i < 1280) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1264 ∨ i = 1265 ∨ i = 1266 ∨ i = 1267 ∨ i = 1268 ∨ i = 1269 ∨ i = 1270 ∨ i = 1271 ∨ i = 1272 ∨ i = 1273 ∨ i = 1274 ∨ i = 1275 ∨ i = 1276 ∨ i = 1277 ∨ i = 1278 ∨ i = 1279 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 86 [85, 88, 82, 94, 70, 22] (by decide))
  · exact (bitC h hv1 hv2 21 1 0 (by decide))
  · exact (bitC h hv1 hv2 21 1 3 (by decide))
  · exact (bitC h hv1 hv2 21 1 5 (by decide))
  · exact (up h hv1 hv2 87 [85, 83, 95] (by decide))
  · exact (up h hv1 hv2 87 [85, 83, 71] (by decide))
  · exact (up h hv1 hv2 87 [85, 83, 119] (by decide))
  · exact (up h hv1 hv2 87 [85, 95, 71] (by decide))
  · exact (up h hv1 hv2 87 [85, 95, 119] (by decide))
  · exact (up h hv1 hv2 87 [85, 71, 119] (by decide))
  · exact (up h hv1 hv2 87 [83, 95, 71] (by decide))
  · exact (up h hv1 hv2 87 [83, 71, 119] (by decide))
  · exact (low h hv1 hv2 87 [85, 83, 95, 71, 119, 23] (by decide))
  · exact (low h hv1 hv2 87 [88, 83, 95, 71, 119, 23] (by decide))
  · exact (low h hv1 hv2 87 [88, 85, 95, 71, 119, 23] (by decide))
  · exact (low h hv1 hv2 87 [88, 85, 83, 71, 119, 23] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg80 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1280 ≤ i) (hhi : i < 1296) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1280 ∨ i = 1281 ∨ i = 1282 ∨ i = 1283 ∨ i = 1284 ∨ i = 1285 ∨ i = 1286 ∨ i = 1287 ∨ i = 1288 ∨ i = 1289 ∨ i = 1290 ∨ i = 1291 ∨ i = 1292 ∨ i = 1293 ∨ i = 1294 ∨ i = 1295 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 87 [88, 85, 83, 95, 119, 23] (by decide))
  · exact (low h hv1 hv2 87 [88, 85, 83, 95, 71, 23] (by decide))
  · exact (cycle h hv1 hv2 [87, 95, 119, 127] (by decide))
  · exact (bitC h hv1 hv2 22 1 1 (by decide))
  · exact (bitC h hv1 hv2 22 1 5 (by decide))
  · exact (up h hv1 hv2 88 [87, 86, 84] (by decide))
  · exact (up h hv1 hv2 88 [87, 86, 72] (by decide))
  · exact (up h hv1 hv2 88 [87, 86, 120] (by decide))
  · exact (up h hv1 hv2 88 [87, 86, 24] (by decide))
  · exact (up h hv1 hv2 88 [87, 84, 72] (by decide))
  · exact (up h hv1 hv2 88 [87, 84, 120] (by decide))
  · exact (up h hv1 hv2 88 [87, 84, 24] (by decide))
  · exact (up h hv1 hv2 88 [87, 72, 120] (by decide))
  · exact (up h hv1 hv2 88 [86, 84, 72] (by decide))
  · exact (up h hv1 hv2 88 [86, 84, 120] (by decide))
  · exact (up h hv1 hv2 88 [86, 84, 24] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg81 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1296 ≤ i) (hhi : i < 1312) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1296 ∨ i = 1297 ∨ i = 1298 ∨ i = 1299 ∨ i = 1300 ∨ i = 1301 ∨ i = 1302 ∨ i = 1303 ∨ i = 1304 ∨ i = 1305 ∨ i = 1306 ∨ i = 1307 ∨ i = 1308 ∨ i = 1309 ∨ i = 1310 ∨ i = 1311 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 88 [86, 72, 120] (by decide))
  · exact (up h hv1 hv2 88 [84, 72, 24] (by decide))
  · exact (up h hv1 hv2 89 [90, 91, 93] (by decide))
  · exact (up h hv1 hv2 89 [90, 91, 121] (by decide))
  · exact (up h hv1 hv2 89 [90, 91, 25] (by decide))
  · exact (up h hv1 hv2 89 [91, 93, 121] (by decide))
  · exact (up h hv1 hv2 89 [91, 93, 25] (by decide))
  · exact (low h hv1 hv2 89 [91, 93, 81, 73, 121, 25] (by decide))
  · exact (low h hv1 hv2 89 [90, 93, 81, 73, 121, 25] (by decide))
  · exact (low h hv1 hv2 89 [90, 91, 81, 73, 121, 25] (by decide))
  · exact (low h hv1 hv2 89 [90, 91, 93, 81, 73, 25] (by decide))
  · exact (low h hv1 hv2 89 [90, 91, 93, 81, 73, 121] (by decide))
  · exact (cycle h hv1 hv2 [89, 90, 91, 92] (by decide))
  · exact (bitC h hv1 hv2 24 1 0 (by decide))
  · exact (bitC h hv1 hv2 24 1 2 (by decide))
  · exact (bitC h hv1 hv2 24 1 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg82 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1312 ≤ i) (hhi : i < 1328) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1312 ∨ i = 1313 ∨ i = 1314 ∨ i = 1315 ∨ i = 1316 ∨ i = 1317 ∨ i = 1318 ∨ i = 1319 ∨ i = 1320 ∨ i = 1321 ∨ i = 1322 ∨ i = 1323 ∨ i = 1324 ∨ i = 1325 ∨ i = 1326 ∨ i = 1327 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 24 1 4 (by decide))
  · exact (bitC h hv1 hv2 24 1 5 (by decide))
  · exact (up h hv1 hv2 90 [89, 94, 82] (by decide))
  · exact (up h hv1 hv2 90 [89, 82, 74] (by decide))
  · exact (low h hv1 hv2 90 [92, 94, 82, 74, 122, 26] (by decide))
  · exact (low h hv1 hv2 90 [89, 94, 82, 74, 122, 26] (by decide))
  · exact (low h hv1 hv2 90 [89, 92, 82, 74, 122, 26] (by decide))
  · exact (low h hv1 hv2 90 [89, 92, 94, 74, 122, 26] (by decide))
  · exact (low h hv1 hv2 90 [89, 92, 94, 82, 122, 26] (by decide))
  · exact (low h hv1 hv2 90 [89, 92, 94, 82, 74, 26] (by decide))
  · exact (low h hv1 hv2 90 [89, 92, 94, 82, 74, 122] (by decide))
  · exact (bitC h hv1 hv2 25 1 0 (by decide))
  · exact (bitC h hv1 hv2 25 1 1 (by decide))
  · exact (bitC h hv1 hv2 25 1 2 (by decide))
  · exact (bitC h hv1 hv2 25 1 3 (by decide))
  · exact (bitC h hv1 hv2 25 1 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg83 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1328 ≤ i) (hhi : i < 1344) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1328 ∨ i = 1329 ∨ i = 1330 ∨ i = 1331 ∨ i = 1332 ∨ i = 1333 ∨ i = 1334 ∨ i = 1335 ∨ i = 1336 ∨ i = 1337 ∨ i = 1338 ∨ i = 1339 ∨ i = 1340 ∨ i = 1341 ∨ i = 1342 ∨ i = 1343 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 25 1 5 (by decide))
  · exact (up h hv1 hv2 91 [92, 89, 75] (by decide))
  · exact (up h hv1 hv2 91 [92, 95, 75] (by decide))
  · exact (up h hv1 hv2 91 [89, 95, 83] (by decide))
  · exact (up h hv1 hv2 91 [89, 83, 75] (by decide))
  · exact (up h hv1 hv2 91 [89, 123, 27] (by decide))
  · exact (up h hv1 hv2 91 [95, 75, 123] (by decide))
  · exact (up h hv1 hv2 91 [95, 123, 27] (by decide))
  · exact (up h hv1 hv2 91 [83, 75, 123] (by decide))
  · exact (up h hv1 hv2 91 [83, 75, 27] (by decide))
  · exact (up h hv1 hv2 91 [75, 123, 27] (by decide))
  · exact (low h hv1 hv2 91 [89, 95, 83, 75, 123, 27] (by decide))
  · exact (low h hv1 hv2 91 [92, 95, 83, 75, 123, 27] (by decide))
  · exact (low h hv1 hv2 91 [92, 89, 83, 75, 123, 27] (by decide))
  · exact (low h hv1 hv2 91 [92, 89, 95, 75, 123, 27] (by decide))
  · exact (low h hv1 hv2 91 [92, 89, 95, 83, 123, 27] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg84 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1344 ≤ i) (hhi : i < 1360) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1344 ∨ i = 1345 ∨ i = 1346 ∨ i = 1347 ∨ i = 1348 ∨ i = 1349 ∨ i = 1350 ∨ i = 1351 ∨ i = 1352 ∨ i = 1353 ∨ i = 1354 ∨ i = 1355 ∨ i = 1356 ∨ i = 1357 ∨ i = 1358 ∨ i = 1359 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 91 [92, 89, 95, 83, 75, 27] (by decide))
  · exact (cycle h hv1 hv2 [91, 92, 123, 124] (by decide))
  · exact (cycle h hv1 hv2 [91, 95, 123, 127] (by decide))
  · exact (bitC h hv1 hv2 26 1 0 (by decide))
  · exact (bitC h hv1 hv2 26 1 4 (by decide))
  · exact (bitC h hv1 hv2 26 1 5 (by decide))
  · exact (up h hv1 hv2 92 [91, 90, 84] (by decide))
  · exact (up h hv1 hv2 92 [91, 90, 76] (by decide))
  · exact (up h hv1 hv2 92 [91, 90, 124] (by decide))
  · exact (up h hv1 hv2 92 [91, 84, 76] (by decide))
  · exact (up h hv1 hv2 92 [91, 84, 124] (by decide))
  · exact (up h hv1 hv2 92 [90, 84, 76] (by decide))
  · exact (up h hv1 hv2 92 [90, 84, 124] (by decide))
  · exact (up h hv1 hv2 92 [90, 84, 28] (by decide))
  · exact (up h hv1 hv2 92 [84, 76, 124] (by decide))
  · exact (up h hv1 hv2 92 [84, 76, 28] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg85 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1360 ≤ i) (hhi : i < 1376) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1360 ∨ i = 1361 ∨ i = 1362 ∨ i = 1363 ∨ i = 1364 ∨ i = 1365 ∨ i = 1366 ∨ i = 1367 ∨ i = 1368 ∨ i = 1369 ∨ i = 1370 ∨ i = 1371 ∨ i = 1372 ∨ i = 1373 ∨ i = 1374 ∨ i = 1375 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 92 [84, 124, 28] (by decide))
  · exact (low h hv1 hv2 92 [91, 90, 96, 76, 124, 28] (by decide))
  · exact (low h hv1 hv2 92 [91, 90, 96, 84, 76, 28] (by decide))
  · exact (bitC h hv1 hv2 27 1 0 (by decide))
  · exact (bitC h hv1 hv2 27 1 3 (by decide))
  · exact (bitC h hv1 hv2 27 1 4 (by decide))
  · exact (bitC h hv1 hv2 27 1 5 (by decide))
  · exact (up h hv1 hv2 93 [94, 95, 77] (by decide))
  · exact (up h hv1 hv2 93 [95, 89, 77] (by decide))
  · exact (up h hv1 hv2 93 [95, 85, 77] (by decide))
  · exact (up h hv1 hv2 93 [89, 85, 77] (by decide))
  · exact (up h hv1 hv2 93 [89, 77, 125] (by decide))
  · exact (up h hv1 hv2 93 [85, 77, 125] (by decide))
  · exact (low h hv1 hv2 93 [94, 95, 89, 85, 125, 29] (by decide))
  · exact (bitC h hv1 hv2 28 1 1 (by decide))
  · exact (bitC h hv1 hv2 28 1 3 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg86 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1376 ≤ i) (hhi : i < 1392) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1376 ∨ i = 1377 ∨ i = 1378 ∨ i = 1379 ∨ i = 1380 ∨ i = 1381 ∨ i = 1382 ∨ i = 1383 ∨ i = 1384 ∨ i = 1385 ∨ i = 1386 ∨ i = 1387 ∨ i = 1388 ∨ i = 1389 ∨ i = 1390 ∨ i = 1391 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 94 [93, 90, 126] (by decide))
  · exact (up h hv1 hv2 94 [93, 86, 126] (by decide))
  · exact (up h hv1 hv2 94 [90, 86, 126] (by decide))
  · exact (up h hv1 hv2 94 [90, 78, 126] (by decide))
  · exact (up h hv1 hv2 94 [86, 78, 126] (by decide))
  · exact (up h hv1 hv2 95 [93, 91, 87] (by decide))
  · exact (up h hv1 hv2 95 [93, 91, 127] (by decide))
  · exact (up h hv1 hv2 95 [93, 87, 127] (by decide))
  · exact (up h hv1 hv2 95 [91, 87, 79] (by decide))
  · exact (up h hv1 hv2 95 [91, 87, 127] (by decide))
  · exact (up h hv1 hv2 95 [91, 87, 31] (by decide))
  · exact (up h hv1 hv2 95 [91, 79, 127] (by decide))
  · exact (up h hv1 hv2 95 [87, 79, 127] (by decide))
  · exact (up h hv1 hv2 95 [87, 127, 31] (by decide))
  · exact (low h hv1 hv2 95 [96, 93, 91, 79, 127, 31] (by decide))
  · exact (bitC h hv1 hv2 30 1 2 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg87 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1392 ≤ i) (hhi : i < 1408) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1392 ∨ i = 1393 ∨ i = 1394 ∨ i = 1395 ∨ i = 1396 ∨ i = 1397 ∨ i = 1398 ∨ i = 1399 ∨ i = 1400 ∨ i = 1401 ∨ i = 1402 ∨ i = 1403 ∨ i = 1404 ∨ i = 1405 ∨ i = 1406 ∨ i = 1407 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 97 [98, 113, 65] (by decide))
  · exact (up h hv1 hv2 97 [99, 113, 65] (by decide))
  · exact (up h hv1 hv2 97 [101, 113, 65] (by decide))
  · exact (up h hv1 hv2 97 [105, 113, 65] (by decide))
  · exact (up h hv1 hv2 98 [100, 102, 106] (by decide))
  · exact (up h hv1 hv2 98 [100, 102, 114] (by decide))
  · exact (up h hv1 hv2 98 [100, 102, 66] (by decide))
  · exact (up h hv1 hv2 98 [100, 102, 34] (by decide))
  · exact (up h hv1 hv2 98 [100, 106, 114] (by decide))
  · exact (up h hv1 hv2 98 [100, 106, 66] (by decide))
  · exact (up h hv1 hv2 98 [100, 106, 34] (by decide))
  · exact (up h hv1 hv2 98 [100, 114, 66] (by decide))
  · exact (up h hv1 hv2 98 [102, 106, 114] (by decide))
  · exact (up h hv1 hv2 98 [102, 106, 66] (by decide))
  · exact (up h hv1 hv2 98 [102, 106, 34] (by decide))
  · exact (low h hv1 hv2 98 [97, 102, 106, 114, 66, 34] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg88 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1408 ≤ i) (hhi : i < 1424) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1408 ∨ i = 1409 ∨ i = 1410 ∨ i = 1411 ∨ i = 1412 ∨ i = 1413 ∨ i = 1414 ∨ i = 1415 ∨ i = 1416 ∨ i = 1417 ∨ i = 1418 ∨ i = 1419 ∨ i = 1420 ∨ i = 1421 ∨ i = 1422 ∨ i = 1423 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 98 [97, 100, 106, 114, 66, 34] (by decide))
  · exact (low h hv1 hv2 98 [97, 100, 102, 114, 66, 34] (by decide))
  · exact (cycle h hv1 hv2 [98, 100, 102, 104] (by decide))
  · exact (cycle h hv1 hv2 [98, 100, 106, 108] (by decide))
  · exact (bitC h hv1 hv2 33 1 0 (by decide))
  · exact (bitC h hv1 hv2 33 1 1 (by decide))
  · exact (bitC h hv1 hv2 33 1 3 (by decide))
  · exact (bitC h hv1 hv2 33 1 4 (by decide))
  · exact (bitC h hv1 hv2 33 1 5 (by decide))
  · exact (up h hv1 hv2 99 [100, 103, 107] (by decide))
  · exact (up h hv1 hv2 99 [100, 103, 115] (by decide))
  · exact (up h hv1 hv2 99 [100, 103, 67] (by decide))
  · exact (up h hv1 hv2 99 [100, 103, 35] (by decide))
  · exact (up h hv1 hv2 99 [100, 107, 115] (by decide))
  · exact (up h hv1 hv2 99 [100, 107, 67] (by decide))
  · exact (up h hv1 hv2 99 [100, 107, 35] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg89 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1424 ≤ i) (hhi : i < 1440) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1424 ∨ i = 1425 ∨ i = 1426 ∨ i = 1427 ∨ i = 1428 ∨ i = 1429 ∨ i = 1430 ∨ i = 1431 ∨ i = 1432 ∨ i = 1433 ∨ i = 1434 ∨ i = 1435 ∨ i = 1436 ∨ i = 1437 ∨ i = 1438 ∨ i = 1439 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 99 [100, 115, 67] (by decide))
  · exact (up h hv1 hv2 99 [103, 107, 115] (by decide))
  · exact (up h hv1 hv2 99 [103, 107, 67] (by decide))
  · exact (up h hv1 hv2 99 [103, 107, 35] (by decide))
  · exact (up h hv1 hv2 99 [103, 115, 67] (by decide))
  · exact (up h hv1 hv2 99 [107, 115, 67] (by decide))
  · exact (low h hv1 hv2 99 [97, 103, 107, 115, 67, 35] (by decide))
  · exact (low h hv1 hv2 99 [100, 97, 107, 115, 67, 35] (by decide))
  · exact (low h hv1 hv2 99 [100, 97, 103, 115, 67, 35] (by decide))
  · exact (cycle h hv1 hv2 [99, 100, 103, 104] (by decide))
  · exact (cycle h hv1 hv2 [99, 100, 107, 108] (by decide))
  · exact (cycle h hv1 hv2 [99, 103, 107, 111] (by decide))
  · exact (bitC h hv1 hv2 34 1 0 (by decide))
  · exact (bitC h hv1 hv2 34 1 1 (by decide))
  · exact (bitC h hv1 hv2 34 1 2 (by decide))
  · exact (bitC h hv1 hv2 34 1 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg90 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1440 ≤ i) (hhi : i < 1456) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1440 ∨ i = 1441 ∨ i = 1442 ∨ i = 1443 ∨ i = 1444 ∨ i = 1445 ∨ i = 1446 ∨ i = 1447 ∨ i = 1448 ∨ i = 1449 ∨ i = 1450 ∨ i = 1451 ∨ i = 1452 ∨ i = 1453 ∨ i = 1454 ∨ i = 1455 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 34 1 5 (by decide))
  · exact (up h hv1 hv2 100 [99, 98, 104] (by decide))
  · exact (up h hv1 hv2 100 [99, 98, 116] (by decide))
  · exact (up h hv1 hv2 100 [99, 104, 116] (by decide))
  · exact (up h hv1 hv2 100 [99, 104, 68] (by decide))
  · exact (up h hv1 hv2 100 [98, 104, 116] (by decide))
  · exact (up h hv1 hv2 100 [98, 104, 68] (by decide))
  · exact (up h hv1 hv2 100 [98, 104, 36] (by decide))
  · exact (up h hv1 hv2 100 [98, 108, 116] (by decide))
  · exact (up h hv1 hv2 100 [98, 116, 68] (by decide))
  · exact (up h hv1 hv2 100 [98, 116, 36] (by decide))
  · exact (up h hv1 hv2 100 [98, 68, 36] (by decide))
  · exact (up h hv1 hv2 100 [104, 116, 36] (by decide))
  · exact (low h hv1 hv2 100 [98, 104, 108, 116, 68, 36] (by decide))
  · exact (low h hv1 hv2 100 [99, 104, 108, 116, 68, 36] (by decide))
  · exact (low h hv1 hv2 100 [99, 98, 108, 116, 68, 36] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg91 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1456 ≤ i) (hhi : i < 1472) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1456 ∨ i = 1457 ∨ i = 1458 ∨ i = 1459 ∨ i = 1460 ∨ i = 1461 ∨ i = 1462 ∨ i = 1463 ∨ i = 1464 ∨ i = 1465 ∨ i = 1466 ∨ i = 1467 ∨ i = 1468 ∨ i = 1469 ∨ i = 1470 ∨ i = 1471 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 100 [99, 98, 104, 116, 68, 36] (by decide))
  · exact (low h hv1 hv2 100 [99, 98, 104, 108, 68, 36] (by decide))
  · exact (low h hv1 hv2 100 [99, 98, 104, 108, 116, 36] (by decide))
  · exact (cycle h hv1 hv2 [100, 108, 116, 124] (by decide))
  · exact (bitC h hv1 hv2 35 1 0 (by decide))
  · exact (bitC h hv1 hv2 35 1 1 (by decide))
  · exact (bitC h hv1 hv2 35 1 3 (by decide))
  · exact (bitC h hv1 hv2 35 1 4 (by decide))
  · exact (bitC h hv1 hv2 35 1 5 (by decide))
  · exact (up h hv1 hv2 101 [102, 103, 109] (by decide))
  · exact (up h hv1 hv2 101 [102, 103, 117] (by decide))
  · exact (up h hv1 hv2 101 [102, 103, 37] (by decide))
  · exact (up h hv1 hv2 101 [102, 109, 117] (by decide))
  · exact (up h hv1 hv2 101 [102, 109, 37] (by decide))
  · exact (up h hv1 hv2 101 [102, 117, 37] (by decide))
  · exact (up h hv1 hv2 101 [103, 109, 117] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg92 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1472 ≤ i) (hhi : i < 1488) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1472 ∨ i = 1473 ∨ i = 1474 ∨ i = 1475 ∨ i = 1476 ∨ i = 1477 ∨ i = 1478 ∨ i = 1479 ∨ i = 1480 ∨ i = 1481 ∨ i = 1482 ∨ i = 1483 ∨ i = 1484 ∨ i = 1485 ∨ i = 1486 ∨ i = 1487 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 101 [103, 109, 37] (by decide))
  · exact (up h hv1 hv2 101 [103, 117, 37] (by decide))
  · exact (low h hv1 hv2 101 [103, 97, 109, 117, 69, 37] (by decide))
  · exact (low h hv1 hv2 101 [102, 97, 109, 117, 69, 37] (by decide))
  · exact (low h hv1 hv2 101 [102, 103, 97, 117, 69, 37] (by decide))
  · exact (low h hv1 hv2 101 [102, 103, 97, 109, 69, 37] (by decide))
  · exact (cycle h hv1 hv2 [101, 102, 103, 104] (by decide))
  · exact (bitC h hv1 hv2 36 1 2 (by decide))
  · exact (bitC h hv1 hv2 36 1 3 (by decide))
  · exact (bitC h hv1 hv2 36 1 5 (by decide))
  · exact (up h hv1 hv2 102 [101, 104, 98] (by decide))
  · exact (up h hv1 hv2 102 [101, 104, 70] (by decide))
  · exact (up h hv1 hv2 102 [101, 98, 70] (by decide))
  · exact (up h hv1 hv2 102 [104, 98, 70] (by decide))
  · exact (up h hv1 hv2 102 [104, 98, 38] (by decide))
  · exact (up h hv1 hv2 102 [104, 70, 38] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg93 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1488 ≤ i) (hhi : i < 1504) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1488 ∨ i = 1489 ∨ i = 1490 ∨ i = 1491 ∨ i = 1492 ∨ i = 1493 ∨ i = 1494 ∨ i = 1495 ∨ i = 1496 ∨ i = 1497 ∨ i = 1498 ∨ i = 1499 ∨ i = 1500 ∨ i = 1501 ∨ i = 1502 ∨ i = 1503 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 102 [98, 70, 38] (by decide))
  · exact (low h hv1 hv2 102 [104, 98, 110, 118, 70, 38] (by decide))
  · exact (low h hv1 hv2 102 [101, 98, 110, 118, 70, 38] (by decide))
  · exact (low h hv1 hv2 102 [101, 104, 110, 118, 70, 38] (by decide))
  · exact (low h hv1 hv2 102 [101, 104, 98, 110, 118, 38] (by decide))
  · exact (bitC h hv1 hv2 37 1 1 (by decide))
  · exact (bitC h hv1 hv2 37 1 3 (by decide))
  · exact (up h hv1 hv2 103 [104, 101, 71] (by decide))
  · exact (up h hv1 hv2 103 [104, 111, 71] (by decide))
  · exact (up h hv1 hv2 103 [101, 99, 111] (by decide))
  · exact (up h hv1 hv2 103 [101, 99, 119] (by decide))
  · exact (up h hv1 hv2 103 [101, 99, 71] (by decide))
  · exact (up h hv1 hv2 103 [101, 111, 119] (by decide))
  · exact (up h hv1 hv2 103 [101, 111, 71] (by decide))
  · exact (up h hv1 hv2 103 [101, 119, 39] (by decide))
  · exact (up h hv1 hv2 103 [99, 111, 119] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg94 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1504 ≤ i) (hhi : i < 1520) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1504 ∨ i = 1505 ∨ i = 1506 ∨ i = 1507 ∨ i = 1508 ∨ i = 1509 ∨ i = 1510 ∨ i = 1511 ∨ i = 1512 ∨ i = 1513 ∨ i = 1514 ∨ i = 1515 ∨ i = 1516 ∨ i = 1517 ∨ i = 1518 ∨ i = 1519 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 103 [99, 111, 71] (by decide))
  · exact (up h hv1 hv2 103 [99, 119, 71] (by decide))
  · exact (low h hv1 hv2 103 [101, 99, 111, 119, 71, 39] (by decide))
  · exact (low h hv1 hv2 103 [104, 99, 111, 119, 71, 39] (by decide))
  · exact (low h hv1 hv2 103 [104, 101, 111, 119, 71, 39] (by decide))
  · exact (low h hv1 hv2 103 [104, 101, 99, 119, 71, 39] (by decide))
  · exact (low h hv1 hv2 103 [104, 101, 99, 111, 71, 39] (by decide))
  · exact (low h hv1 hv2 103 [104, 101, 99, 111, 119, 39] (by decide))
  · exact (cycle h hv1 hv2 [103, 104, 111, 112] (by decide))
  · exact (cycle h hv1 hv2 [103, 111, 119, 127] (by decide))
  · exact (bitC h hv1 hv2 38 1 1 (by decide))
  · exact (bitC h hv1 hv2 38 1 5 (by decide))
  · exact (up h hv1 hv2 104 [103, 102, 100] (by decide))
  · exact (up h hv1 hv2 104 [103, 102, 112] (by decide))
  · exact (up h hv1 hv2 104 [103, 102, 120] (by decide))
  · exact (up h hv1 hv2 104 [103, 102, 72] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg95 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1520 ≤ i) (hhi : i < 1536) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1520 ∨ i = 1521 ∨ i = 1522 ∨ i = 1523 ∨ i = 1524 ∨ i = 1525 ∨ i = 1526 ∨ i = 1527 ∨ i = 1528 ∨ i = 1529 ∨ i = 1530 ∨ i = 1531 ∨ i = 1532 ∨ i = 1533 ∨ i = 1534 ∨ i = 1535 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 104 [103, 100, 112] (by decide))
  · exact (up h hv1 hv2 104 [103, 100, 120] (by decide))
  · exact (up h hv1 hv2 104 [103, 100, 72] (by decide))
  · exact (up h hv1 hv2 104 [103, 112, 120] (by decide))
  · exact (up h hv1 hv2 104 [103, 112, 72] (by decide))
  · exact (up h hv1 hv2 104 [103, 112, 40] (by decide))
  · exact (up h hv1 hv2 104 [102, 100, 112] (by decide))
  · exact (up h hv1 hv2 104 [102, 100, 120] (by decide))
  · exact (up h hv1 hv2 104 [102, 100, 72] (by decide))
  · exact (up h hv1 hv2 104 [102, 112, 120] (by decide))
  · exact (up h hv1 hv2 104 [102, 112, 72] (by decide))
  · exact (up h hv1 hv2 104 [102, 120, 72] (by decide))
  · exact (up h hv1 hv2 104 [100, 112, 120] (by decide))
  · exact (up h hv1 hv2 104 [100, 112, 72] (by decide))
  · exact (up h hv1 hv2 104 [100, 112, 40] (by decide))
  · exact (up h hv1 hv2 104 [112, 120, 72] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg96 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1536 ≤ i) (hhi : i < 1552) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1536 ∨ i = 1537 ∨ i = 1538 ∨ i = 1539 ∨ i = 1540 ∨ i = 1541 ∨ i = 1542 ∨ i = 1543 ∨ i = 1544 ∨ i = 1545 ∨ i = 1546 ∨ i = 1547 ∨ i = 1548 ∨ i = 1549 ∨ i = 1550 ∨ i = 1551 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 104 [112, 120, 40] (by decide))
  · exact (up h hv1 hv2 104 [112, 72, 40] (by decide))
  · exact (low h hv1 hv2 104 [103, 102, 112, 120, 72, 40] (by decide))
  · exact (low h hv1 hv2 104 [103, 102, 100, 120, 72, 40] (by decide))
  · exact (bitC h hv1 hv2 39 1 0 (by decide))
  · exact (bitC h hv1 hv2 39 1 1 (by decide))
  · exact (bitC h hv1 hv2 39 1 2 (by decide))
  · exact (bitC h hv1 hv2 39 1 3 (by decide))
  · exact (bitC h hv1 hv2 39 1 4 (by decide))
  · exact (bitC h hv1 hv2 39 1 5 (by decide))
  · exact (up h hv1 hv2 105 [106, 107, 109] (by decide))
  · exact (up h hv1 hv2 105 [106, 107, 121] (by decide))
  · exact (up h hv1 hv2 105 [106, 107, 41] (by decide))
  · exact (up h hv1 hv2 105 [106, 109, 121] (by decide))
  · exact (up h hv1 hv2 105 [106, 109, 41] (by decide))
  · exact (up h hv1 hv2 105 [106, 121, 41] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg97 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1552 ≤ i) (hhi : i < 1568) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1552 ∨ i = 1553 ∨ i = 1554 ∨ i = 1555 ∨ i = 1556 ∨ i = 1557 ∨ i = 1558 ∨ i = 1559 ∨ i = 1560 ∨ i = 1561 ∨ i = 1562 ∨ i = 1563 ∨ i = 1564 ∨ i = 1565 ∨ i = 1566 ∨ i = 1567 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 105 [107, 109, 121] (by decide))
  · exact (up h hv1 hv2 105 [107, 109, 41] (by decide))
  · exact (up h hv1 hv2 105 [107, 121, 41] (by decide))
  · exact (low h hv1 hv2 105 [107, 109, 97, 121, 73, 41] (by decide))
  · exact (low h hv1 hv2 105 [106, 109, 97, 121, 73, 41] (by decide))
  · exact (low h hv1 hv2 105 [106, 107, 97, 121, 73, 41] (by decide))
  · exact (low h hv1 hv2 105 [106, 107, 109, 97, 73, 41] (by decide))
  · exact (cycle h hv1 hv2 [105, 106, 107, 108] (by decide))
  · exact (cycle h hv1 hv2 [105, 107, 121, 123] (by decide))
  · exact (bitC h hv1 hv2 40 1 0 (by decide))
  · exact (bitC h hv1 hv2 40 1 2 (by decide))
  · exact (bitC h hv1 hv2 40 1 3 (by decide))
  · exact (bitC h hv1 hv2 40 1 4 (by decide))
  · exact (bitC h hv1 hv2 40 1 5 (by decide))
  · exact (up h hv1 hv2 106 [105, 110, 74] (by decide))
  · exact (up h hv1 hv2 106 [105, 98, 122] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg98 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1568 ≤ i) (hhi : i < 1584) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1568 ∨ i = 1569 ∨ i = 1570 ∨ i = 1571 ∨ i = 1572 ∨ i = 1573 ∨ i = 1574 ∨ i = 1575 ∨ i = 1576 ∨ i = 1577 ∨ i = 1578 ∨ i = 1579 ∨ i = 1580 ∨ i = 1581 ∨ i = 1582 ∨ i = 1583 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 106 [105, 98, 74] (by decide))
  · exact (up h hv1 hv2 106 [105, 98, 42] (by decide))
  · exact (up h hv1 hv2 106 [105, 122, 74] (by decide))
  · exact (up h hv1 hv2 106 [98, 122, 74] (by decide))
  · exact (up h hv1 hv2 106 [98, 74, 42] (by decide))
  · exact (low h hv1 hv2 106 [108, 110, 98, 122, 74, 42] (by decide))
  · exact (low h hv1 hv2 106 [105, 110, 98, 122, 74, 42] (by decide))
  · exact (low h hv1 hv2 106 [105, 108, 98, 122, 74, 42] (by decide))
  · exact (low h hv1 hv2 106 [105, 108, 110, 122, 74, 42] (by decide))
  · exact (low h hv1 hv2 106 [105, 108, 110, 98, 74, 42] (by decide))
  · exact (low h hv1 hv2 106 [105, 108, 110, 98, 122, 42] (by decide))
  · exact (low h hv1 hv2 106 [105, 108, 110, 98, 122, 74] (by decide))
  · exact (bitC h hv1 hv2 41 1 4 (by decide))
  · exact (bitC h hv1 hv2 41 1 5 (by decide))
  · exact (up h hv1 hv2 107 [108, 123, 75] (by decide))
  · exact (up h hv1 hv2 107 [105, 111, 99] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg99 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1584 ≤ i) (hhi : i < 1600) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1584 ∨ i = 1585 ∨ i = 1586 ∨ i = 1587 ∨ i = 1588 ∨ i = 1589 ∨ i = 1590 ∨ i = 1591 ∨ i = 1592 ∨ i = 1593 ∨ i = 1594 ∨ i = 1595 ∨ i = 1596 ∨ i = 1597 ∨ i = 1598 ∨ i = 1599 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 107 [105, 111, 123] (by decide))
  · exact (up h hv1 hv2 107 [105, 111, 75] (by decide))
  · exact (up h hv1 hv2 107 [105, 99, 123] (by decide))
  · exact (up h hv1 hv2 107 [105, 99, 75] (by decide))
  · exact (up h hv1 hv2 107 [105, 123, 75] (by decide))
  · exact (up h hv1 hv2 107 [105, 123, 43] (by decide))
  · exact (up h hv1 hv2 107 [111, 99, 123] (by decide))
  · exact (up h hv1 hv2 107 [111, 99, 75] (by decide))
  · exact (up h hv1 hv2 107 [111, 123, 75] (by decide))
  · exact (up h hv1 hv2 107 [111, 123, 43] (by decide))
  · exact (up h hv1 hv2 107 [111, 75, 43] (by decide))
  · exact (up h hv1 hv2 107 [99, 123, 75] (by decide))
  · exact (up h hv1 hv2 107 [99, 123, 43] (by decide))
  · exact (up h hv1 hv2 107 [99, 75, 43] (by decide))
  · exact (up h hv1 hv2 107 [123, 75, 43] (by decide))
  · exact (low h hv1 hv2 107 [105, 111, 99, 123, 75, 43] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg100 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1600 ≤ i) (hhi : i < 1616) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1600 ∨ i = 1601 ∨ i = 1602 ∨ i = 1603 ∨ i = 1604 ∨ i = 1605 ∨ i = 1606 ∨ i = 1607 ∨ i = 1608 ∨ i = 1609 ∨ i = 1610 ∨ i = 1611 ∨ i = 1612 ∨ i = 1613 ∨ i = 1614 ∨ i = 1615 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 107 [108, 111, 99, 123, 75, 43] (by decide))
  · exact (low h hv1 hv2 107 [108, 105, 99, 123, 75, 43] (by decide))
  · exact (low h hv1 hv2 107 [108, 105, 111, 123, 75, 43] (by decide))
  · exact (low h hv1 hv2 107 [108, 105, 111, 99, 75, 43] (by decide))
  · exact (low h hv1 hv2 107 [108, 105, 111, 99, 123, 43] (by decide))
  · exact (low h hv1 hv2 107 [108, 105, 111, 99, 123, 75] (by decide))
  · exact (cycle h hv1 hv2 [107, 108, 111, 112] (by decide))
  · exact (cycle h hv1 hv2 [107, 108, 123, 124] (by decide))
  · exact (cycle h hv1 hv2 [107, 111, 123, 127] (by decide))
  · exact (up h hv1 hv2 108 [107, 106, 112] (by decide))
  · exact (up h hv1 hv2 108 [107, 106, 100] (by decide))
  · exact (up h hv1 hv2 108 [107, 106, 124] (by decide))
  · exact (up h hv1 hv2 108 [107, 106, 76] (by decide))
  · exact (up h hv1 hv2 108 [107, 112, 100] (by decide))
  · exact (up h hv1 hv2 108 [107, 112, 124] (by decide))
  · exact (up h hv1 hv2 108 [107, 112, 76] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg101 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1616 ≤ i) (hhi : i < 1632) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1616 ∨ i = 1617 ∨ i = 1618 ∨ i = 1619 ∨ i = 1620 ∨ i = 1621 ∨ i = 1622 ∨ i = 1623 ∨ i = 1624 ∨ i = 1625 ∨ i = 1626 ∨ i = 1627 ∨ i = 1628 ∨ i = 1629 ∨ i = 1630 ∨ i = 1631 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 108 [107, 112, 44] (by decide))
  · exact (up h hv1 hv2 108 [107, 100, 124] (by decide))
  · exact (up h hv1 hv2 108 [107, 100, 76] (by decide))
  · exact (up h hv1 hv2 108 [107, 124, 76] (by decide))
  · exact (up h hv1 hv2 108 [106, 112, 100] (by decide))
  · exact (up h hv1 hv2 108 [106, 112, 124] (by decide))
  · exact (up h hv1 hv2 108 [106, 112, 76] (by decide))
  · exact (up h hv1 hv2 108 [106, 100, 124] (by decide))
  · exact (up h hv1 hv2 108 [106, 100, 76] (by decide))
  · exact (up h hv1 hv2 108 [106, 124, 76] (by decide))
  · exact (up h hv1 hv2 108 [112, 100, 124] (by decide))
  · exact (up h hv1 hv2 108 [112, 100, 76] (by decide))
  · exact (up h hv1 hv2 108 [112, 100, 44] (by decide))
  · exact (up h hv1 hv2 108 [112, 124, 76] (by decide))
  · exact (up h hv1 hv2 108 [112, 76, 44] (by decide))
  · exact (up h hv1 hv2 108 [100, 124, 76] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg102 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1632 ≤ i) (hhi : i < 1648) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1632 ∨ i = 1633 ∨ i = 1634 ∨ i = 1635 ∨ i = 1636 ∨ i = 1637 ∨ i = 1638 ∨ i = 1639 ∨ i = 1640 ∨ i = 1641 ∨ i = 1642 ∨ i = 1643 ∨ i = 1644 ∨ i = 1645 ∨ i = 1646 ∨ i = 1647 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 109 [110, 105, 77] (by decide))
  · exact (up h hv1 hv2 109 [111, 105, 77] (by decide))
  · exact (up h hv1 hv2 109 [105, 101, 77] (by decide))
  · exact (up h hv1 hv2 109 [105, 125, 77] (by decide))
  · exact (low h hv1 hv2 109 [110, 111, 105, 101, 125, 45] (by decide))
  · exact (bitC h hv1 hv2 44 1 2 (by decide))
  · exact (bitC h hv1 hv2 44 1 3 (by decide))
  · exact (bitC h hv1 hv2 44 1 4 (by decide))
  · exact (bitC h hv1 hv2 44 1 5 (by decide))
  · exact (up h hv1 hv2 110 [109, 112, 126] (by decide))
  · exact (up h hv1 hv2 110 [109, 106, 126] (by decide))
  · exact (up h hv1 hv2 110 [109, 102, 126] (by decide))
  · exact (up h hv1 hv2 110 [112, 106, 126] (by decide))
  · exact (up h hv1 hv2 110 [112, 102, 126] (by decide))
  · exact (up h hv1 hv2 110 [112, 126, 78] (by decide))
  · exact (up h hv1 hv2 110 [106, 102, 126] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg103 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1648 ≤ i) (hhi : i < 1664) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1648 ∨ i = 1649 ∨ i = 1650 ∨ i = 1651 ∨ i = 1652 ∨ i = 1653 ∨ i = 1654 ∨ i = 1655 ∨ i = 1656 ∨ i = 1657 ∨ i = 1658 ∨ i = 1659 ∨ i = 1660 ∨ i = 1661 ∨ i = 1662 ∨ i = 1663 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 110 [106, 126, 78] (by decide))
  · exact (up h hv1 hv2 110 [102, 126, 78] (by decide))
  · exact (up h hv1 hv2 111 [112, 109, 107] (by decide))
  · exact (up h hv1 hv2 111 [112, 109, 103] (by decide))
  · exact (up h hv1 hv2 111 [112, 109, 127] (by decide))
  · exact (up h hv1 hv2 111 [112, 107, 103] (by decide))
  · exact (up h hv1 hv2 111 [112, 107, 127] (by decide))
  · exact (up h hv1 hv2 111 [112, 107, 79] (by decide))
  · exact (up h hv1 hv2 111 [112, 107, 47] (by decide))
  · exact (up h hv1 hv2 111 [112, 103, 127] (by decide))
  · exact (up h hv1 hv2 111 [112, 103, 79] (by decide))
  · exact (up h hv1 hv2 111 [112, 103, 47] (by decide))
  · exact (up h hv1 hv2 111 [112, 127, 79] (by decide))
  · exact (up h hv1 hv2 111 [112, 127, 47] (by decide))
  · exact (up h hv1 hv2 111 [109, 107, 103] (by decide))
  · exact (up h hv1 hv2 111 [109, 107, 127] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg104 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1664 ≤ i) (hhi : i < 1680) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1664 ∨ i = 1665 ∨ i = 1666 ∨ i = 1667 ∨ i = 1668 ∨ i = 1669 ∨ i = 1670 ∨ i = 1671 ∨ i = 1672 ∨ i = 1673 ∨ i = 1674 ∨ i = 1675 ∨ i = 1676 ∨ i = 1677 ∨ i = 1678 ∨ i = 1679 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 111 [109, 103, 127] (by decide))
  · exact (up h hv1 hv2 111 [107, 103, 127] (by decide))
  · exact (up h hv1 hv2 111 [107, 103, 79] (by decide))
  · exact (up h hv1 hv2 111 [107, 103, 47] (by decide))
  · exact (up h hv1 hv2 111 [107, 127, 79] (by decide))
  · exact (up h hv1 hv2 111 [107, 127, 47] (by decide))
  · exact (up h hv1 hv2 111 [103, 127, 47] (by decide))
  · exact (low h hv1 hv2 111 [109, 107, 103, 127, 79, 47] (by decide))
  · exact (low h hv1 hv2 111 [112, 109, 103, 127, 79, 47] (by decide))
  · exact (bitC h hv1 hv2 46 1 5 (by decide))
  · exact (up h hv1 hv2 112 [111, 110, 80] (by decide))
  · exact (up h hv1 hv2 112 [111, 110, 48] (by decide))
  · exact (up h hv1 hv2 112 [111, 108, 80] (by decide))
  · exact (up h hv1 hv2 112 [111, 108, 48] (by decide))
  · exact (up h hv1 hv2 112 [111, 104, 80] (by decide))
  · exact (up h hv1 hv2 112 [111, 104, 48] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg105 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1680 ≤ i) (hhi : i < 1696) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1680 ∨ i = 1681 ∨ i = 1682 ∨ i = 1683 ∨ i = 1684 ∨ i = 1685 ∨ i = 1686 ∨ i = 1687 ∨ i = 1688 ∨ i = 1689 ∨ i = 1690 ∨ i = 1691 ∨ i = 1692 ∨ i = 1693 ∨ i = 1694 ∨ i = 1695 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 112 [111, 128, 80] (by decide))
  · exact (up h hv1 hv2 112 [111, 80, 48] (by decide))
  · exact (up h hv1 hv2 112 [110, 108, 80] (by decide))
  · exact (up h hv1 hv2 112 [110, 104, 48] (by decide))
  · exact (up h hv1 hv2 112 [110, 80, 48] (by decide))
  · exact (up h hv1 hv2 112 [108, 104, 80] (by decide))
  · exact (up h hv1 hv2 112 [108, 104, 48] (by decide))
  · exact (up h hv1 hv2 112 [108, 80, 48] (by decide))
  · exact (up h hv1 hv2 112 [104, 128, 48] (by decide))
  · exact (up h hv1 hv2 112 [104, 80, 48] (by decide))
  · exact (up h hv1 hv2 112 [128, 80, 48] (by decide))
  · exact (low h hv1 hv2 112 [110, 108, 104, 128, 80, 48] (by decide))
  · exact (low h hv1 hv2 112 [111, 108, 104, 128, 80, 48] (by decide))
  · exact (low h hv1 hv2 112 [111, 110, 104, 128, 80, 48] (by decide))
  · exact (low h hv1 hv2 112 [111, 110, 108, 128, 80, 48] (by decide))
  · exact (low h hv1 hv2 112 [111, 110, 108, 104, 80, 48] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg106 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1696 ≤ i) (hhi : i < 1712) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1696 ∨ i = 1697 ∨ i = 1698 ∨ i = 1699 ∨ i = 1700 ∨ i = 1701 ∨ i = 1702 ∨ i = 1703 ∨ i = 1704 ∨ i = 1705 ∨ i = 1706 ∨ i = 1707 ∨ i = 1708 ∨ i = 1709 ∨ i = 1710 ∨ i = 1711 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 112 [111, 110, 108, 104, 128, 48] (by decide))
  · exact (low h hv1 hv2 112 [111, 110, 108, 104, 128, 80] (by decide))
  · exact (bitC h hv1 hv2 47 1 2 (by decide))
  · exact (bitC h hv1 hv2 47 1 3 (by decide))
  · exact (bitC h hv1 hv2 47 1 4 (by decide))
  · exact (bitC h hv1 hv2 47 1 5 (by decide))
  · exact (up h hv1 hv2 113 [114, 117, 49] (by decide))
  · exact (up h hv1 hv2 113 [115, 117, 49] (by decide))
  · exact (up h hv1 hv2 113 [115, 121, 49] (by decide))
  · exact (up h hv1 hv2 113 [117, 121, 49] (by decide))
  · exact (low h hv1 hv2 113 [114, 115, 117, 121, 97, 81] (by decide))
  · exact (bitC h hv1 hv2 48 1 0 (by decide))
  · exact (bitC h hv1 hv2 48 1 1 (by decide))
  · exact (bitC h hv1 hv2 48 1 2 (by decide))
  · exact (bitC h hv1 hv2 48 1 3 (by decide))
  · exact (bitC h hv1 hv2 48 1 4 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg107 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1712 ≤ i) (hhi : i < 1728) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1712 ∨ i = 1713 ∨ i = 1714 ∨ i = 1715 ∨ i = 1716 ∨ i = 1717 ∨ i = 1718 ∨ i = 1719 ∨ i = 1720 ∨ i = 1721 ∨ i = 1722 ∨ i = 1723 ∨ i = 1724 ∨ i = 1725 ∨ i = 1726 ∨ i = 1727 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 48 1 5 (by decide))
  · exact (up h hv1 hv2 114 [113, 116, 122] (by decide))
  · exact (up h hv1 hv2 114 [113, 116, 98] (by decide))
  · exact (up h hv1 hv2 114 [113, 116, 82] (by decide))
  · exact (up h hv1 hv2 114 [113, 98, 82] (by decide))
  · exact (low h hv1 hv2 114 [116, 118, 122, 98, 82, 50] (by decide))
  · exact (bitC h hv1 hv2 49 1 0 (by decide))
  · exact (bitC h hv1 hv2 49 1 3 (by decide))
  · exact (bitC h hv1 hv2 49 1 4 (by decide))
  · exact (bitC h hv1 hv2 49 1 5 (by decide))
  · exact (up h hv1 hv2 115 [116, 113, 119] (by decide))
  · exact (up h hv1 hv2 115 [116, 113, 123] (by decide))
  · exact (up h hv1 hv2 115 [116, 113, 99] (by decide))
  · exact (up h hv1 hv2 115 [113, 119, 123] (by decide))
  · exact (up h hv1 hv2 115 [113, 119, 99] (by decide))
  · exact (up h hv1 hv2 115 [113, 123, 99] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg108 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1728 ≤ i) (hhi : i < 1744) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1728 ∨ i = 1729 ∨ i = 1730 ∨ i = 1731 ∨ i = 1732 ∨ i = 1733 ∨ i = 1734 ∨ i = 1735 ∨ i = 1736 ∨ i = 1737 ∨ i = 1738 ∨ i = 1739 ∨ i = 1740 ∨ i = 1741 ∨ i = 1742 ∨ i = 1743 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 115 [113, 123, 83] (by decide))
  · exact (up h hv1 hv2 115 [113, 99, 83] (by decide))
  · exact (low h hv1 hv2 115 [116, 119, 123, 99, 83, 51] (by decide))
  · exact (bitC h hv1 hv2 50 1 4 (by decide))
  · exact (bitC h hv1 hv2 50 1 5 (by decide))
  · exact (up h hv1 hv2 116 [115, 120, 124] (by decide))
  · exact (up h hv1 hv2 116 [115, 120, 84] (by decide))
  · exact (up h hv1 hv2 116 [115, 124, 100] (by decide))
  · exact (up h hv1 hv2 116 [115, 124, 84] (by decide))
  · exact (up h hv1 hv2 116 [115, 100, 84] (by decide))
  · exact (up h hv1 hv2 116 [114, 120, 124] (by decide))
  · exact (up h hv1 hv2 116 [114, 120, 84] (by decide))
  · exact (up h hv1 hv2 116 [114, 124, 100] (by decide))
  · exact (up h hv1 hv2 116 [114, 124, 84] (by decide))
  · exact (up h hv1 hv2 116 [114, 100, 84] (by decide))
  · exact (up h hv1 hv2 116 [120, 124, 100] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg109 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1744 ≤ i) (hhi : i < 1760) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1744 ∨ i = 1745 ∨ i = 1746 ∨ i = 1747 ∨ i = 1748 ∨ i = 1749 ∨ i = 1750 ∨ i = 1751 ∨ i = 1752 ∨ i = 1753 ∨ i = 1754 ∨ i = 1755 ∨ i = 1756 ∨ i = 1757 ∨ i = 1758 ∨ i = 1759 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 116 [120, 124, 84] (by decide))
  · exact (up h hv1 hv2 116 [120, 100, 84] (by decide))
  · exact (up h hv1 hv2 116 [120, 100, 52] (by decide))
  · exact (up h hv1 hv2 116 [120, 84, 52] (by decide))
  · exact (up h hv1 hv2 116 [124, 100, 84] (by decide))
  · exact (up h hv1 hv2 116 [124, 100, 52] (by decide))
  · exact (up h hv1 hv2 116 [124, 84, 52] (by decide))
  · exact (up h hv1 hv2 116 [100, 84, 52] (by decide))
  · exact (low h hv1 hv2 116 [115, 114, 120, 124, 100, 52] (by decide))
  · exact (bitC h hv1 hv2 51 1 1 (by decide))
  · exact (bitC h hv1 hv2 51 1 5 (by decide))
  · exact (up h hv1 hv2 117 [118, 113, 101] (by decide))
  · exact (up h hv1 hv2 117 [119, 113, 101] (by decide))
  · exact (up h hv1 hv2 117 [119, 113, 85] (by decide))
  · exact (up h hv1 hv2 117 [113, 125, 85] (by decide))
  · exact (up h hv1 hv2 117 [113, 101, 85] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg110 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1760 ≤ i) (hhi : i < 1776) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1760 ∨ i = 1761 ∨ i = 1762 ∨ i = 1763 ∨ i = 1764 ∨ i = 1765 ∨ i = 1766 ∨ i = 1767 ∨ i = 1768 ∨ i = 1769 ∨ i = 1770 ∨ i = 1771 ∨ i = 1772 ∨ i = 1773 ∨ i = 1774 ∨ i = 1775 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 117 [118, 119, 125, 101, 85, 53] (by decide))
  · exact (bitC h hv1 hv2 52 1 1 (by decide))
  · exact (bitC h hv1 hv2 52 1 2 (by decide))
  · exact (bitC h hv1 hv2 52 1 4 (by decide))
  · exact (bitC h hv1 hv2 52 1 5 (by decide))
  · exact (up h hv1 hv2 118 [117, 120, 126] (by decide))
  · exact (up h hv1 hv2 118 [117, 126, 102] (by decide))
  · exact (up h hv1 hv2 118 [117, 126, 86] (by decide))
  · exact (up h hv1 hv2 118 [120, 126, 102] (by decide))
  · exact (up h hv1 hv2 118 [120, 126, 86] (by decide))
  · exact (up h hv1 hv2 118 [114, 126, 102] (by decide))
  · exact (up h hv1 hv2 118 [114, 126, 86] (by decide))
  · exact (up h hv1 hv2 118 [126, 102, 86] (by decide))
  · exact (low h hv1 hv2 118 [117, 120, 114, 102, 86, 54] (by decide))
  · exact (bitC h hv1 hv2 53 1 2 (by decide))
  · exact (up h hv1 hv2 119 [120, 117, 127] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg111 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1776 ≤ i) (hhi : i < 1792) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1776 ∨ i = 1777 ∨ i = 1778 ∨ i = 1779 ∨ i = 1780 ∨ i = 1781 ∨ i = 1782 ∨ i = 1783 ∨ i = 1784 ∨ i = 1785 ∨ i = 1786 ∨ i = 1787 ∨ i = 1788 ∨ i = 1789 ∨ i = 1790 ∨ i = 1791 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 119 [120, 117, 103] (by decide))
  · exact (up h hv1 hv2 119 [120, 117, 87] (by decide))
  · exact (up h hv1 hv2 119 [120, 115, 127] (by decide))
  · exact (up h hv1 hv2 119 [120, 115, 103] (by decide))
  · exact (up h hv1 hv2 119 [120, 115, 87] (by decide))
  · exact (up h hv1 hv2 119 [120, 127, 103] (by decide))
  · exact (up h hv1 hv2 119 [120, 127, 87] (by decide))
  · exact (up h hv1 hv2 119 [120, 103, 87] (by decide))
  · exact (up h hv1 hv2 119 [117, 127, 103] (by decide))
  · exact (up h hv1 hv2 119 [117, 127, 87] (by decide))
  · exact (up h hv1 hv2 119 [117, 103, 87] (by decide))
  · exact (up h hv1 hv2 119 [115, 127, 103] (by decide))
  · exact (up h hv1 hv2 119 [115, 127, 87] (by decide))
  · exact (up h hv1 hv2 119 [115, 103, 87] (by decide))
  · exact (up h hv1 hv2 119 [127, 103, 87] (by decide))
  · exact (up h hv1 hv2 119 [127, 103, 55] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg112 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1792 ≤ i) (hhi : i < 1808) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1792 ∨ i = 1793 ∨ i = 1794 ∨ i = 1795 ∨ i = 1796 ∨ i = 1797 ∨ i = 1798 ∨ i = 1799 ∨ i = 1800 ∨ i = 1801 ∨ i = 1802 ∨ i = 1803 ∨ i = 1804 ∨ i = 1805 ∨ i = 1806 ∨ i = 1807 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 119 [127, 87, 55] (by decide))
  · exact (up h hv1 hv2 119 [103, 87, 55] (by decide))
  · exact (low h hv1 hv2 119 [120, 117, 115, 103, 87, 55] (by decide))
  · exact (low h hv1 hv2 119 [120, 117, 115, 127, 103, 55] (by decide))
  · exact (bitC h hv1 hv2 54 1 2 (by decide))
  · exact (bitC h hv1 hv2 54 1 4 (by decide))
  · exact (bitC h hv1 hv2 54 1 5 (by decide))
  · exact (up h hv1 hv2 120 [119, 116, 56] (by decide))
  · exact (up h hv1 hv2 120 [118, 116, 56] (by decide))
  · exact (up h hv1 hv2 120 [116, 104, 56] (by decide))
  · exact (up h hv1 hv2 120 [116, 88, 56] (by decide))
  · exact (low h hv1 hv2 120 [119, 118, 116, 128, 104, 88] (by decide))
  · exact (bitC h hv1 hv2 55 1 5 (by decide))
  · exact (up h hv1 hv2 121 [122, 123, 113] (by decide))
  · exact (up h hv1 hv2 121 [122, 113, 89] (by decide))
  · exact (up h hv1 hv2 121 [123, 125, 113] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg113 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1808 ≤ i) (hhi : i < 1824) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1808 ∨ i = 1809 ∨ i = 1810 ∨ i = 1811 ∨ i = 1812 ∨ i = 1813 ∨ i = 1814 ∨ i = 1815 ∨ i = 1816 ∨ i = 1817 ∨ i = 1818 ∨ i = 1819 ∨ i = 1820 ∨ i = 1821 ∨ i = 1822 ∨ i = 1823 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 121 [123, 113, 105] (by decide))
  · exact (up h hv1 hv2 121 [123, 113, 89] (by decide))
  · exact (up h hv1 hv2 121 [125, 113, 105] (by decide))
  · exact (up h hv1 hv2 121 [125, 113, 89] (by decide))
  · exact (up h hv1 hv2 121 [113, 105, 89] (by decide))
  · exact (low h hv1 hv2 121 [122, 123, 125, 105, 89, 57] (by decide))
  · exact (bitC h hv1 hv2 56 1 1 (by decide))
  · exact (bitC h hv1 hv2 56 1 2 (by decide))
  · exact (bitC h hv1 hv2 56 1 3 (by decide))
  · exact (bitC h hv1 hv2 56 1 5 (by decide))
  · exact (up h hv1 hv2 122 [121, 124, 126] (by decide))
  · exact (up h hv1 hv2 122 [121, 126, 106] (by decide))
  · exact (up h hv1 hv2 122 [121, 126, 90] (by decide))
  · exact (up h hv1 hv2 122 [124, 126, 114] (by decide))
  · exact (up h hv1 hv2 122 [124, 126, 106] (by decide))
  · exact (up h hv1 hv2 122 [124, 126, 90] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg114 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1824 ≤ i) (hhi : i < 1840) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1824 ∨ i = 1825 ∨ i = 1826 ∨ i = 1827 ∨ i = 1828 ∨ i = 1829 ∨ i = 1830 ∨ i = 1831 ∨ i = 1832 ∨ i = 1833 ∨ i = 1834 ∨ i = 1835 ∨ i = 1836 ∨ i = 1837 ∨ i = 1838 ∨ i = 1839 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 122 [126, 114, 106] (by decide))
  · exact (up h hv1 hv2 122 [126, 114, 90] (by decide))
  · exact (up h hv1 hv2 122 [126, 106, 90] (by decide))
  · exact (low h hv1 hv2 122 [121, 124, 114, 106, 90, 58] (by decide))
  · exact (bitC h hv1 hv2 57 1 0 (by decide))
  · exact (up h hv1 hv2 123 [124, 121, 127] (by decide))
  · exact (up h hv1 hv2 123 [124, 121, 107] (by decide))
  · exact (up h hv1 hv2 123 [124, 121, 91] (by decide))
  · exact (up h hv1 hv2 123 [124, 127, 115] (by decide))
  · exact (up h hv1 hv2 123 [124, 127, 107] (by decide))
  · exact (up h hv1 hv2 123 [124, 127, 91] (by decide))
  · exact (up h hv1 hv2 123 [124, 127, 59] (by decide))
  · exact (up h hv1 hv2 123 [124, 115, 107] (by decide))
  · exact (up h hv1 hv2 123 [124, 115, 91] (by decide))
  · exact (up h hv1 hv2 123 [124, 107, 91] (by decide))
  · exact (up h hv1 hv2 123 [124, 107, 59] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg115 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1840 ≤ i) (hhi : i < 1856) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1840 ∨ i = 1841 ∨ i = 1842 ∨ i = 1843 ∨ i = 1844 ∨ i = 1845 ∨ i = 1846 ∨ i = 1847 ∨ i = 1848 ∨ i = 1849 ∨ i = 1850 ∨ i = 1851 ∨ i = 1852 ∨ i = 1853 ∨ i = 1854 ∨ i = 1855 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 123 [124, 91, 59] (by decide))
  · exact (up h hv1 hv2 123 [121, 127, 107] (by decide))
  · exact (up h hv1 hv2 123 [121, 127, 91] (by decide))
  · exact (up h hv1 hv2 123 [121, 107, 91] (by decide))
  · exact (up h hv1 hv2 123 [127, 115, 107] (by decide))
  · exact (up h hv1 hv2 123 [127, 115, 91] (by decide))
  · exact (up h hv1 hv2 123 [127, 107, 91] (by decide))
  · exact (up h hv1 hv2 123 [127, 107, 59] (by decide))
  · exact (up h hv1 hv2 123 [127, 91, 59] (by decide))
  · exact (up h hv1 hv2 123 [115, 107, 91] (by decide))
  · exact (up h hv1 hv2 123 [107, 91, 59] (by decide))
  · exact (low h hv1 hv2 123 [121, 127, 115, 107, 91, 59] (by decide))
  · exact (low h hv1 hv2 123 [124, 127, 115, 107, 91, 59] (by decide))
  · exact (low h hv1 hv2 123 [124, 121, 115, 107, 91, 59] (by decide))
  · exact (low h hv1 hv2 123 [124, 121, 127, 107, 91, 59] (by decide))
  · exact (low h hv1 hv2 123 [124, 121, 127, 115, 91, 59] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg116 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1856 ≤ i) (hhi : i < 1872) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1856 ∨ i = 1857 ∨ i = 1858 ∨ i = 1859 ∨ i = 1860 ∨ i = 1861 ∨ i = 1862 ∨ i = 1863 ∨ i = 1864 ∨ i = 1865 ∨ i = 1866 ∨ i = 1867 ∨ i = 1868 ∨ i = 1869 ∨ i = 1870 ∨ i = 1871 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 123 [124, 121, 127, 115, 107, 59] (by decide))
  · exact (bitC h hv1 hv2 58 1 1 (by decide))
  · exact (bitC h hv1 hv2 58 1 3 (by decide))
  · exact (bitC h hv1 hv2 58 1 4 (by decide))
  · exact (bitC h hv1 hv2 58 1 5 (by decide))
  · exact (up h hv1 hv2 124 [123, 122, 116] (by decide))
  · exact (up h hv1 hv2 124 [123, 122, 92] (by decide))
  · exact (up h hv1 hv2 124 [123, 128, 116] (by decide))
  · exact (up h hv1 hv2 124 [123, 116, 108] (by decide))
  · exact (up h hv1 hv2 124 [123, 116, 92] (by decide))
  · exact (up h hv1 hv2 124 [123, 116, 60] (by decide))
  · exact (up h hv1 hv2 124 [123, 108, 60] (by decide))
  · exact (up h hv1 hv2 124 [122, 116, 60] (by decide))
  · exact (low h hv1 hv2 124 [122, 128, 116, 108, 92, 60] (by decide))
  · exact (low h hv1 hv2 124 [123, 128, 116, 108, 92, 60] (by decide))
  · exact (low h hv1 hv2 124 [123, 122, 116, 108, 92, 60] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg117 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1872 ≤ i) (hhi : i < 1888) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1872 ∨ i = 1873 ∨ i = 1874 ∨ i = 1875 ∨ i = 1876 ∨ i = 1877 ∨ i = 1878 ∨ i = 1879 ∨ i = 1880 ∨ i = 1881 ∨ i = 1882 ∨ i = 1883 ∨ i = 1884 ∨ i = 1885 ∨ i = 1886 ∨ i = 1887 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (low h hv1 hv2 124 [123, 122, 128, 108, 92, 60] (by decide))
  · exact (low h hv1 hv2 124 [123, 122, 128, 116, 92, 60] (by decide))
  · exact (low h hv1 hv2 124 [123, 122, 128, 116, 108, 60] (by decide))
  · exact (low h hv1 hv2 124 [123, 122, 128, 116, 108, 92] (by decide))
  · exact (bitC h hv1 hv2 59 1 1 (by decide))
  · exact (bitC h hv1 hv2 59 1 3 (by decide))
  · exact (bitC h hv1 hv2 59 1 5 (by decide))
  · exact (up h hv1 hv2 125 [126, 127, 121] (by decide))
  · exact (up h hv1 hv2 125 [126, 127, 117] (by decide))
  · exact (up h hv1 hv2 125 [126, 127, 109] (by decide))
  · exact (up h hv1 hv2 125 [126, 127, 93] (by decide))
  · exact (up h hv1 hv2 125 [126, 121, 109] (by decide))
  · exact (up h hv1 hv2 125 [126, 121, 93] (by decide))
  · exact (up h hv1 hv2 125 [126, 117, 109] (by decide))
  · exact (up h hv1 hv2 125 [126, 117, 93] (by decide))
  · exact (low h hv1 hv2 125 [127, 121, 117, 109, 93, 61] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg118 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1888 ≤ i) (hhi : i < 1904) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1888 ∨ i = 1889 ∨ i = 1890 ∨ i = 1891 ∨ i = 1892 ∨ i = 1893 ∨ i = 1894 ∨ i = 1895 ∨ i = 1896 ∨ i = 1897 ∨ i = 1898 ∨ i = 1899 ∨ i = 1900 ∨ i = 1901 ∨ i = 1902 ∨ i = 1903 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (bitC h hv1 hv2 60 1 2 (by decide))
  · exact (bitC h hv1 hv2 60 1 3 (by decide))
  · exact (bitC h hv1 hv2 60 1 4 (by decide))
  · exact (bitC h hv1 hv2 60 1 5 (by decide))
  · exact (up h hv1 hv2 126 [125, 128, 62] (by decide))
  · exact (up h hv1 hv2 126 [125, 122, 62] (by decide))
  · exact (up h hv1 hv2 126 [125, 118, 62] (by decide))
  · exact (up h hv1 hv2 126 [125, 110, 62] (by decide))
  · exact (up h hv1 hv2 126 [125, 94, 62] (by decide))
  · exact (up h hv1 hv2 126 [128, 122, 62] (by decide))
  · exact (up h hv1 hv2 126 [128, 118, 62] (by decide))
  · exact (up h hv1 hv2 126 [128, 110, 62] (by decide))
  · exact (up h hv1 hv2 126 [128, 94, 62] (by decide))
  · exact (up h hv1 hv2 126 [122, 118, 62] (by decide))
  · exact (up h hv1 hv2 126 [122, 110, 62] (by decide))
  · exact (up h hv1 hv2 126 [122, 94, 62] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg119 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1904 ≤ i) (hhi : i < 1920) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1904 ∨ i = 1905 ∨ i = 1906 ∨ i = 1907 ∨ i = 1908 ∨ i = 1909 ∨ i = 1910 ∨ i = 1911 ∨ i = 1912 ∨ i = 1913 ∨ i = 1914 ∨ i = 1915 ∨ i = 1916 ∨ i = 1917 ∨ i = 1918 ∨ i = 1919 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 126 [118, 110, 62] (by decide))
  · exact (up h hv1 hv2 126 [118, 94, 62] (by decide))
  · exact (up h hv1 hv2 126 [110, 94, 62] (by decide))
  · exact (low h hv1 hv2 126 [125, 128, 122, 118, 110, 94] (by decide))
  · exact (bitC h hv1 hv2 61 1 0 (by decide))
  · exact (bitC h hv1 hv2 61 1 1 (by decide))
  · exact (bitC h hv1 hv2 61 1 2 (by decide))
  · exact (bitC h hv1 hv2 61 1 3 (by decide))
  · exact (bitC h hv1 hv2 61 1 4 (by decide))
  · exact (bitC h hv1 hv2 61 1 5 (by decide))
  · exact (up h hv1 hv2 127 [125, 123, 111] (by decide))
  · exact (up h hv1 hv2 127 [125, 123, 95] (by decide))
  · exact (up h hv1 hv2 127 [125, 119, 111] (by decide))
  · exact (up h hv1 hv2 127 [123, 119, 111] (by decide))
  · exact (up h hv1 hv2 127 [123, 111, 95] (by decide))
  · exact (up h hv1 hv2 127 [123, 111, 63] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg120 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1920 ≤ i) (hhi : i < 1936) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1920 ∨ i = 1921 ∨ i = 1922 ∨ i = 1923 ∨ i = 1924 ∨ i = 1925 ∨ i = 1926 ∨ i = 1927 ∨ i = 1928 ∨ i = 1929 ∨ i = 1930 ∨ i = 1931 ∨ i = 1932 ∨ i = 1933 ∨ i = 1934 ∨ i = 1935 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (up h hv1 hv2 127 [123, 95, 63] (by decide))
  · exact (low h hv1 hv2 127 [125, 123, 119, 111, 95, 63] (by decide))
  · exact (low h hv1 hv2 127 [128, 123, 119, 111, 95, 63] (by decide))
  · exact (low h hv1 hv2 127 [128, 125, 119, 111, 95, 63] (by decide))
  · exact (low h hv1 hv2 127 [128, 125, 123, 111, 95, 63] (by decide))
  · exact (low h hv1 hv2 127 [128, 125, 123, 119, 95, 63] (by decide))
  · exact (low h hv1 hv2 127 [128, 125, 123, 119, 111, 63] (by decide))
  · exact (low h hv1 hv2 127 [128, 125, 123, 119, 111, 95] (by decide))
  · exact (bitC h hv1 hv2 62 1 0 (by decide))
  · exact (bitC h hv1 hv2 62 1 5 (by decide))
  · exact (up h hv1 hv2 128 [127, 126, 124] (by decide))
  · exact (up h hv1 hv2 128 [127, 126, 120] (by decide))
  · exact (up h hv1 hv2 128 [127, 126, 112] (by decide))
  · exact (up h hv1 hv2 128 [126, 124, 120] (by decide))
  · exact (up h hv1 hv2 128 [126, 124, 112] (by decide))
  · exact (up h hv1 hv2 128 [126, 120, 112] (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg121 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1936 ≤ i) (hhi : i < 1952) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1936 ∨ i = 1937 ∨ i = 1938 ∨ i = 1939 ∨ i = 1940 ∨ i = 1941 ∨ i = 1942 ∨ i = 1943 ∨ i = 1944 ∨ i = 1945 ∨ i = 1946 ∨ i = 1947 ∨ i = 1948 ∨ i = 1949 ∨ i = 1950 ∨ i = 1951 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (exactLast h sub)
  · exact (dblC h 3 0 (by decide))
  · exact (dblC h 3 1 (by decide))
  · exact (dblC h 5 0 (by decide))
  · exact (dblC h 5 1 (by decide))
  · exact (dblC h 6 0 (by decide))
  · exact (dblC h 6 1 (by decide))
  · exact (dblC h 7 1 (by decide))
  · exact (dblC h 9 0 (by decide))
  · exact (dblC h 9 1 (by decide))
  · exact (dblC h 10 0 (by decide))
  · exact (dblC h 10 1 (by decide))
  · exact (dblC h 11 0 (by decide))
  · exact (dblC h 11 1 (by decide))
  · exact (dblC h 15 0 (by decide))
  · exact (dblC h 15 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg122 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1952 ≤ i) (hhi : i < 1968) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1952 ∨ i = 1953 ∨ i = 1954 ∨ i = 1955 ∨ i = 1956 ∨ i = 1957 ∨ i = 1958 ∨ i = 1959 ∨ i = 1960 ∨ i = 1961 ∨ i = 1962 ∨ i = 1963 ∨ i = 1964 ∨ i = 1965 ∨ i = 1966 ∨ i = 1967 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dblC h 17 0 (by decide))
  · exact (dblC h 17 1 (by decide))
  · exact (dblC h 18 0 (by decide))
  · exact (dblC h 18 1 (by decide))
  · exact (dblC h 19 0 (by decide))
  · exact (dblC h 20 0 (by decide))
  · exact (dblC h 20 1 (by decide))
  · exact (dblC h 21 0 (by decide))
  · exact (dblC h 22 0 (by decide))
  · exact (dblC h 23 1 (by decide))
  · exact (dblC h 24 0 (by decide))
  · exact (dblC h 24 1 (by decide))
  · exact (dblC h 25 1 (by decide))
  · exact (dblC h 26 1 (by decide))
  · exact (dblC h 27 0 (by decide))
  · exact (dblC h 27 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg123 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1968 ≤ i) (hhi : i < 1984) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1968 ∨ i = 1969 ∨ i = 1970 ∨ i = 1971 ∨ i = 1972 ∨ i = 1973 ∨ i = 1974 ∨ i = 1975 ∨ i = 1976 ∨ i = 1977 ∨ i = 1978 ∨ i = 1979 ∨ i = 1980 ∨ i = 1981 ∨ i = 1982 ∨ i = 1983 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dblC h 30 0 (by decide))
  · exact (dblC h 30 1 (by decide))
  · exact (dblC h 31 0 (by decide))
  · exact (dblC h 31 1 (by decide))
  · exact (dblC h 33 0 (by decide))
  · exact (dblC h 33 1 (by decide))
  · exact (dblC h 34 0 (by decide))
  · exact (dblC h 34 1 (by decide))
  · exact (dblC h 35 0 (by decide))
  · exact (dblC h 35 1 (by decide))
  · exact (dblC h 36 0 (by decide))
  · exact (dblC h 36 1 (by decide))
  · exact (dblC h 37 0 (by decide))
  · exact (dblC h 37 1 (by decide))
  · exact (dblC h 38 0 (by decide))
  · exact (dblC h 38 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg124 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 1984 ≤ i) (hhi : i < 2000) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 1984 ∨ i = 1985 ∨ i = 1986 ∨ i = 1987 ∨ i = 1988 ∨ i = 1989 ∨ i = 1990 ∨ i = 1991 ∨ i = 1992 ∨ i = 1993 ∨ i = 1994 ∨ i = 1995 ∨ i = 1996 ∨ i = 1997 ∨ i = 1998 ∨ i = 1999 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dblC h 39 0 (by decide))
  · exact (dblC h 40 0 (by decide))
  · exact (dblC h 40 1 (by decide))
  · exact (dblC h 41 0 (by decide))
  · exact (dblC h 41 1 (by decide))
  · exact (dblC h 42 0 (by decide))
  · exact (dblC h 42 1 (by decide))
  · exact (dblC h 43 1 (by decide))
  · exact (dblC h 46 0 (by decide))
  · exact (dblC h 46 1 (by decide))
  · exact (dblC h 47 0 (by decide))
  · exact (dblC h 47 1 (by decide))
  · exact (dblC h 51 0 (by decide))
  · exact (dblC h 51 1 (by decide))
  · exact (dblC h 54 0 (by decide))
  · exact (dblC h 54 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg125 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2000 ≤ i) (hhi : i < 2016) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2000 ∨ i = 2001 ∨ i = 2002 ∨ i = 2003 ∨ i = 2004 ∨ i = 2005 ∨ i = 2006 ∨ i = 2007 ∨ i = 2008 ∨ i = 2009 ∨ i = 2010 ∨ i = 2011 ∨ i = 2012 ∨ i = 2013 ∨ i = 2014 ∨ i = 2015 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (dblC h 55 1 (by decide))
  · exact (dblC h 58 0 (by decide))
  · exact (dblC h 58 1 (by decide))
  · exact (dblC h 59 0 (by decide))
  · exact (dblC h 59 1 (by decide))
  · exact (dblC h 62 0 (by decide))
  · exact (dblC h 62 1 (by decide))
  · exact (uniqueC h sub rfl (by decide) 3 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 3 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 3 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 5 24 (by decide))
  · exact (uniqueC h sub rfl (by decide) 5 38 (by decide))
  · exact (uniqueC h sub rfl (by decide) 5 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 5 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 5 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 6 7 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg126 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2016 ≤ i) (hhi : i < 2032) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2016 ∨ i = 2017 ∨ i = 2018 ∨ i = 2019 ∨ i = 2020 ∨ i = 2021 ∨ i = 2022 ∨ i = 2023 ∨ i = 2024 ∨ i = 2025 ∨ i = 2026 ∨ i = 2027 ∨ i = 2028 ∨ i = 2029 ∨ i = 2030 ∨ i = 2031 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 6 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 6 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 6 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 9 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 10 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 11 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 17 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 21 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 22 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 25 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 33 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 34 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 35 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 36 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 38 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg127 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2032 ≤ i) (hhi : i < 2048) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2032 ∨ i = 2033 ∨ i = 2034 ∨ i = 2035 ∨ i = 2036 ∨ i = 2037 ∨ i = 2038 ∨ i = 2039 ∨ i = 2040 ∨ i = 2041 ∨ i = 2042 ∨ i = 2043 ∨ i = 2044 ∨ i = 2045 ∨ i = 2046 ∨ i = 2047 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 7 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 42 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 46 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 54 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 7 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 33 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 35 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 9 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 10 47 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg128 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2048 ≤ i) (hhi : i < 2064) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2048 ∨ i = 2049 ∨ i = 2050 ∨ i = 2051 ∨ i = 2052 ∨ i = 2053 ∨ i = 2054 ∨ i = 2055 ∨ i = 2056 ∨ i = 2057 ∨ i = 2058 ∨ i = 2059 ∨ i = 2060 ∨ i = 2061 ∨ i = 2062 ∨ i = 2063 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 10 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 10 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 17 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 18 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 19 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 21 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 25 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 30 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 34 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 35 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 46 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 51 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 55 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg129 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2064 ≤ i) (hhi : i < 2080) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2064 ∨ i = 2065 ∨ i = 2066 ∨ i = 2067 ∨ i = 2068 ∨ i = 2069 ∨ i = 2070 ∨ i = 2071 ∨ i = 2072 ∨ i = 2073 ∨ i = 2074 ∨ i = 2075 ∨ i = 2076 ∨ i = 2077 ∨ i = 2078 ∨ i = 2079 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 11 58 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 11 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 15 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 15 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 17 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 17 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 17 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 17 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 17 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 17 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 18 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 18 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 18 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 20 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 25 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg130 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2080 ≤ i) (hhi : i < 2096) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2080 ∨ i = 2081 ∨ i = 2082 ∨ i = 2083 ∨ i = 2084 ∨ i = 2085 ∨ i = 2086 ∨ i = 2087 ∨ i = 2088 ∨ i = 2089 ∨ i = 2090 ∨ i = 2091 ∨ i = 2092 ∨ i = 2093 ∨ i = 2094 ∨ i = 2095 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 19 35 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 19 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 20 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 20 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 21 25 (by decide))
  · exact (uniqueC h sub rfl (by decide) 21 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 21 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 21 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 22 35 (by decide))
  · exact (uniqueC h sub rfl (by decide) 22 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 22 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 22 47 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg131 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2096 ≤ i) (hhi : i < 2112) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2096 ∨ i = 2097 ∨ i = 2098 ∨ i = 2099 ∨ i = 2100 ∨ i = 2101 ∨ i = 2102 ∨ i = 2103 ∨ i = 2104 ∨ i = 2105 ∨ i = 2106 ∨ i = 2107 ∨ i = 2108 ∨ i = 2109 ∨ i = 2110 ∨ i = 2111 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 22 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 23 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 23 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 23 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 35 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 24 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 42 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 55 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg132 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2112 ≤ i) (hhi : i < 2128) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2112 ∨ i = 2113 ∨ i = 2114 ∨ i = 2115 ∨ i = 2116 ∨ i = 2117 ∨ i = 2118 ∨ i = 2119 ∨ i = 2120 ∨ i = 2121 ∨ i = 2122 ∨ i = 2123 ∨ i = 2124 ∨ i = 2125 ∨ i = 2126 ∨ i = 2127 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 25 58 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 25 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 26 34 (by decide))
  · exact (uniqueC h sub rfl (by decide) 26 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 26 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 26 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 26 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 27 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 27 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 27 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 27 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 30 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 30 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 30 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 30 47 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg133 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2128 ≤ i) (hhi : i < 2144) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2128 ∨ i = 2129 ∨ i = 2130 ∨ i = 2131 ∨ i = 2132 ∨ i = 2133 ∨ i = 2134 ∨ i = 2135 ∨ i = 2136 ∨ i = 2137 ∨ i = 2138 ∨ i = 2139 ∨ i = 2140 ∨ i = 2141 ∨ i = 2142 ∨ i = 2143 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 30 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 30 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 33 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 33 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 33 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 33 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 33 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 34 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 34 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 34 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 34 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 36 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 37 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 42 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg134 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2144 ≤ i) (hhi : i < 2160) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2144 ∨ i = 2145 ∨ i = 2146 ∨ i = 2147 ∨ i = 2148 ∨ i = 2149 ∨ i = 2150 ∨ i = 2151 ∨ i = 2152 ∨ i = 2153 ∨ i = 2154 ∨ i = 2155 ∨ i = 2156 ∨ i = 2157 ∨ i = 2158 ∨ i = 2159 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 35 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 58 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 35 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 36 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 36 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 36 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 36 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 36 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 36 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 46 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 54 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg135 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2160 ≤ i) (hhi : i < 2176) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2160 ∨ i = 2161 ∨ i = 2162 ∨ i = 2163 ∨ i = 2164 ∨ i = 2165 ∨ i = 2166 ∨ i = 2167 ∨ i = 2168 ∨ i = 2169 ∨ i = 2170 ∨ i = 2171 ∨ i = 2172 ∨ i = 2173 ∨ i = 2174 ∨ i = 2175 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 37 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 37 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 40 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 42 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 38 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 39 41 (by decide))
  · exact (uniqueC h sub rfl (by decide) 39 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 40 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 40 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 40 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 40 62 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg136 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2176 ≤ i) (hhi : i < 2192) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2176 ∨ i = 2177 ∨ i = 2178 ∨ i = 2179 ∨ i = 2180 ∨ i = 2181 ∨ i = 2182 ∨ i = 2183 ∨ i = 2184 ∨ i = 2185 ∨ i = 2186 ∨ i = 2187 ∨ i = 2188 ∨ i = 2189 ∨ i = 2190 ∨ i = 2191 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 41 46 (by decide))
  · exact (uniqueC h sub rfl (by decide) 41 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 41 51 (by decide))
  · exact (uniqueC h sub rfl (by decide) 41 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 41 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 41 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 42 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 42 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 42 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 42 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 46 47 (by decide))
  · exact (uniqueC h sub rfl (by decide) 46 55 (by decide))
  · exact (uniqueC h sub rfl (by decide) 46 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 47 51 (by decide))
  · exact (uniqueC h sub rfl (by decide) 47 54 (by decide))
  · exact (uniqueC h sub rfl (by decide) 47 55 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg137 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2192 ≤ i) (hhi : i < 2208) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2192 ∨ i = 2193 ∨ i = 2194 ∨ i = 2195 ∨ i = 2196 ∨ i = 2197 ∨ i = 2198 ∨ i = 2199 ∨ i = 2200 ∨ i = 2201 ∨ i = 2202 ∨ i = 2203 ∨ i = 2204 ∨ i = 2205 ∨ i = 2206 ∨ i = 2207 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (uniqueC h sub rfl (by decide) 47 58 (by decide))
  · exact (uniqueC h sub rfl (by decide) 47 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 47 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 54 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 55 58 (by decide))
  · exact (uniqueC h sub rfl (by decide) 55 59 (by decide))
  · exact (uniqueC h sub rfl (by decide) 55 62 (by decide))
  · exact (uniqueC h sub rfl (by decide) 59 62 (by decide))
  · exact (jointC h 4 1 21 0 (by decide))
  · exact (jointC h 4 0 22 0 (by decide))
  · exact (jointC h 4 1 22 0 (by decide))
  · exact (jointC h 4 0 26 0 (by decide))
  · exact (jointC h 4 1 26 0 (by decide))
  · exact (jointC h 4 0 31 0 (by decide))
  · exact (jointC h 4 1 31 0 (by decide))
  · exact (jointC h 4 1 35 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg138 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2208 ≤ i) (hhi : i < 2224) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2208 ∨ i = 2209 ∨ i = 2210 ∨ i = 2211 ∨ i = 2212 ∨ i = 2213 ∨ i = 2214 ∨ i = 2215 ∨ i = 2216 ∨ i = 2217 ∨ i = 2218 ∨ i = 2219 ∨ i = 2220 ∨ i = 2221 ∨ i = 2222 ∨ i = 2223 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jointC h 4 0 37 0 (by decide))
  · exact (jointC h 4 0 47 0 (by decide))
  · exact (jointC h 4 1 62 0 (by decide))
  · exact (jointC h 8 0 11 0 (by decide))
  · exact (jointC h 8 0 22 0 (by decide))
  · exact (jointC h 8 0 25 0 (by decide))
  · exact (jointC h 8 1 26 0 (by decide))
  · exact (jointC h 8 0 31 0 (by decide))
  · exact (jointC h 8 1 31 0 (by decide))
  · exact (jointC h 8 0 41 0 (by decide))
  · exact (jointC h 8 1 41 0 (by decide))
  · exact (jointC h 11 0 31 0 (by decide))
  · exact (jointC h 16 1 19 0 (by decide))
  · exact (jointC h 16 1 21 0 (by decide))
  · exact (jointC h 16 0 22 0 (by decide))
  · exact (jointC h 16 1 22 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg139 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2224 ≤ i) (hhi : i < 2240) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2224 ∨ i = 2225 ∨ i = 2226 ∨ i = 2227 ∨ i = 2228 ∨ i = 2229 ∨ i = 2230 ∨ i = 2231 ∨ i = 2232 ∨ i = 2233 ∨ i = 2234 ∨ i = 2235 ∨ i = 2236 ∨ i = 2237 ∨ i = 2238 ∨ i = 2239 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jointC h 16 0 25 0 (by decide))
  · exact (jointC h 16 1 25 0 (by decide))
  · exact (jointC h 16 0 26 0 (by decide))
  · exact (jointC h 16 1 26 0 (by decide))
  · exact (jointC h 16 0 31 0 (by decide))
  · exact (jointC h 16 1 31 0 (by decide))
  · exact (jointC h 16 0 35 0 (by decide))
  · exact (jointC h 16 1 35 0 (by decide))
  · exact (jointC h 16 1 47 0 (by decide))
  · exact (jointC h 19 0 31 0 (by decide))
  · exact (jointC h 19 0 35 0 (by decide))
  · exact (jointC h 19 0 42 0 (by decide))
  · exact (jointC h 19 0 47 0 (by decide))
  · exact (jointC h 19 0 59 0 (by decide))
  · exact (jointC h 19 0 62 0 (by decide))
  · exact (jointC h 21 0 31 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg140 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2240 ≤ i) (hhi : i < 2256) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2240 ∨ i = 2241 ∨ i = 2242 ∨ i = 2243 ∨ i = 2244 ∨ i = 2245 ∨ i = 2246 ∨ i = 2247 ∨ i = 2248 ∨ i = 2249 ∨ i = 2250 ∨ i = 2251 ∨ i = 2252 ∨ i = 2253 ∨ i = 2254 ∨ i = 2255 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jointC h 21 0 47 0 (by decide))
  · exact (jointC h 22 0 26 0 (by decide))
  · exact (jointC h 22 0 31 0 (by decide))
  · exact (jointC h 22 0 32 0 (by decide))
  · exact (jointC h 22 0 37 0 (by decide))
  · exact (jointC h 22 0 38 0 (by decide))
  · exact (jointC h 22 0 47 0 (by decide))
  · exact (jointC h 22 0 62 0 (by decide))
  · exact (jointC h 25 0 31 0 (by decide))
  · exact (jointC h 25 0 41 0 (by decide))
  · exact (jointC h 25 0 42 0 (by decide))
  · exact (jointC h 26 0 31 0 (by decide))
  · exact (jointC h 26 0 32 0 (by decide))
  · exact (jointC h 26 0 32 1 (by decide))
  · exact (jointC h 26 0 35 0 (by decide))
  · exact (jointC h 26 0 37 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg141 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2256 ≤ i) (hhi : i < 2272) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2256 ∨ i = 2257 ∨ i = 2258 ∨ i = 2259 ∨ i = 2260 ∨ i = 2261 ∨ i = 2262 ∨ i = 2263 ∨ i = 2264 ∨ i = 2265 ∨ i = 2266 ∨ i = 2267 ∨ i = 2268 ∨ i = 2269 ∨ i = 2270 ∨ i = 2271 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jointC h 26 0 38 0 (by decide))
  · exact (jointC h 26 0 41 0 (by decide))
  · exact (jointC h 26 0 42 0 (by decide))
  · exact (jointC h 26 0 47 0 (by decide))
  · exact (jointC h 26 0 62 0 (by decide))
  · exact (jointC h 31 0 32 0 (by decide))
  · exact (jointC h 31 0 32 1 (by decide))
  · exact (jointC h 31 0 35 0 (by decide))
  · exact (jointC h 31 0 37 0 (by decide))
  · exact (jointC h 31 0 38 0 (by decide))
  · exact (jointC h 31 0 41 0 (by decide))
  · exact (jointC h 31 0 42 0 (by decide))
  · exact (jointC h 31 0 47 0 (by decide))
  · exact (jointC h 31 0 59 0 (by decide))
  · exact (jointC h 31 0 62 0 (by decide))
  · exact (jointC h 32 0 35 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg142 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2272 ≤ i) (hhi : i < 2288) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2272 ∨ i = 2273 ∨ i = 2274 ∨ i = 2275 ∨ i = 2276 ∨ i = 2277 ∨ i = 2278 ∨ i = 2279 ∨ i = 2280 ∨ i = 2281 ∨ i = 2282 ∨ i = 2283 ∨ i = 2284 ∨ i = 2285 ∨ i = 2286 ∨ i = 2287 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jointC h 32 1 35 0 (by decide))
  · exact (jointC h 32 0 37 0 (by decide))
  · exact (jointC h 32 1 37 0 (by decide))
  · exact (jointC h 32 1 38 0 (by decide))
  · exact (jointC h 32 0 41 0 (by decide))
  · exact (jointC h 32 1 41 0 (by decide))
  · exact (jointC h 32 0 42 0 (by decide))
  · exact (jointC h 32 0 47 0 (by decide))
  · exact (jointC h 32 1 47 0 (by decide))
  · exact (jointC h 35 0 38 0 (by decide))
  · exact (jointC h 35 0 47 0 (by decide))
  · exact (jointC h 35 0 59 0 (by decide))
  · exact (jointC h 35 0 62 0 (by decide))
  · exact (jointC h 37 0 41 0 (by decide))
  · exact (jointC h 38 0 42 0 (by decide))
  · exact (jointC h 38 0 62 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg143 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2288 ≤ i) (hhi : i < 2304) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2288 ∨ i = 2289 ∨ i = 2290 ∨ i = 2291 ∨ i = 2292 ∨ i = 2293 ∨ i = 2294 ∨ i = 2295 ∨ i = 2296 ∨ i = 2297 ∨ i = 2298 ∨ i = 2299 ∨ i = 2300 ∨ i = 2301 ∨ i = 2302 ∨ i = 2303 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (jointC h 42 0 47 0 (by decide))
  · exact (jointC h 42 0 59 0 (by decide))
  · exact (jointC h 42 0 62 0 (by decide))
  · exact (jointC h 59 0 62 0 (by decide))
  · exact (endpointC h 4 0 11 0 (by decide))
  · exact (endpointC h 4 0 25 0 (by decide))
  · exact (endpointC h 4 0 26 0 (by decide))
  · exact (endpointC h 4 0 35 0 (by decide))
  · exact (endpointC h 4 0 37 0 (by decide))
  · exact (endpointC h 4 0 38 0 (by decide))
  · exact (endpointC h 4 0 41 0 (by decide))
  · exact (endpointC h 4 0 47 0 (by decide))
  · exact (endpointC h 4 0 55 0 (by decide))
  · exact (endpointC h 4 0 59 0 (by decide))
  · exact (endpointC h 4 0 62 0 (by decide))
  · exact (endpointC h 4 1 11 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg144 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2304 ≤ i) (hhi : i < 2320) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2304 ∨ i = 2305 ∨ i = 2306 ∨ i = 2307 ∨ i = 2308 ∨ i = 2309 ∨ i = 2310 ∨ i = 2311 ∨ i = 2312 ∨ i = 2313 ∨ i = 2314 ∨ i = 2315 ∨ i = 2316 ∨ i = 2317 ∨ i = 2318 ∨ i = 2319 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 4 1 19 1 (by decide))
  · exact (endpointC h 4 1 21 1 (by decide))
  · exact (endpointC h 4 1 22 1 (by decide))
  · exact (endpointC h 4 1 25 1 (by decide))
  · exact (endpointC h 4 1 35 1 (by decide))
  · exact (endpointC h 4 1 47 1 (by decide))
  · exact (endpointC h 4 1 55 1 (by decide))
  · exact (endpointC h 4 1 59 1 (by decide))
  · exact (endpointC h 4 1 62 1 (by decide))
  · exact (endpointC h 8 0 11 0 (by decide))
  · exact (endpointC h 8 0 25 0 (by decide))
  · exact (endpointC h 8 0 26 0 (by decide))
  · exact (endpointC h 8 0 35 0 (by decide))
  · exact (endpointC h 8 0 41 0 (by decide))
  · exact (endpointC h 8 0 42 0 (by decide))
  · exact (endpointC h 8 0 47 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg145 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2320 ≤ i) (hhi : i < 2336) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2320 ∨ i = 2321 ∨ i = 2322 ∨ i = 2323 ∨ i = 2324 ∨ i = 2325 ∨ i = 2326 ∨ i = 2327 ∨ i = 2328 ∨ i = 2329 ∨ i = 2330 ∨ i = 2331 ∨ i = 2332 ∨ i = 2333 ∨ i = 2334 ∨ i = 2335 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 8 0 55 0 (by decide))
  · exact (endpointC h 8 0 59 0 (by decide))
  · exact (endpointC h 8 0 62 0 (by decide))
  · exact (endpointC h 8 1 21 1 (by decide))
  · exact (endpointC h 8 1 25 1 (by decide))
  · exact (endpointC h 8 1 26 1 (by decide))
  · exact (endpointC h 8 1 35 1 (by decide))
  · exact (endpointC h 8 1 41 1 (by decide))
  · exact (endpointC h 8 1 47 1 (by decide))
  · exact (endpointC h 8 1 59 1 (by decide))
  · exact (endpointC h 8 1 62 1 (by decide))
  · exact (endpointC h 11 0 47 0 (by decide))
  · exact (endpointC h 16 0 25 0 (by decide))
  · exact (endpointC h 16 0 26 0 (by decide))
  · exact (endpointC h 16 0 35 0 (by decide))
  · exact (endpointC h 16 0 37 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg146 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2336 ≤ i) (hhi : i < 2352) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2336 ∨ i = 2337 ∨ i = 2338 ∨ i = 2339 ∨ i = 2340 ∨ i = 2341 ∨ i = 2342 ∨ i = 2343 ∨ i = 2344 ∨ i = 2345 ∨ i = 2346 ∨ i = 2347 ∨ i = 2348 ∨ i = 2349 ∨ i = 2350 ∨ i = 2351 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 16 0 41 0 (by decide))
  · exact (endpointC h 16 0 47 0 (by decide))
  · exact (endpointC h 16 0 55 0 (by decide))
  · exact (endpointC h 16 0 59 0 (by decide))
  · exact (endpointC h 16 0 62 0 (by decide))
  · exact (endpointC h 16 1 19 1 (by decide))
  · exact (endpointC h 16 1 21 1 (by decide))
  · exact (endpointC h 16 1 22 1 (by decide))
  · exact (endpointC h 16 1 25 1 (by decide))
  · exact (endpointC h 16 1 26 1 (by decide))
  · exact (endpointC h 16 1 47 1 (by decide))
  · exact (endpointC h 16 1 59 1 (by decide))
  · exact (endpointC h 16 1 62 1 (by decide))
  · exact (endpointC h 19 0 55 0 (by decide))
  · exact (endpointC h 19 0 59 0 (by decide))
  · exact (endpointC h 19 0 59 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg147 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2352 ≤ i) (hhi : i < 2368) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2352 ∨ i = 2353 ∨ i = 2354 ∨ i = 2355 ∨ i = 2356 ∨ i = 2357 ∨ i = 2358 ∨ i = 2359 ∨ i = 2360 ∨ i = 2361 ∨ i = 2362 ∨ i = 2363 ∨ i = 2364 ∨ i = 2365 ∨ i = 2366 ∨ i = 2367 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 19 0 62 1 (by decide))
  · exact (endpointC h 21 0 47 1 (by decide))
  · exact (endpointC h 21 0 59 1 (by decide))
  · exact (endpointC h 22 0 35 0 (by decide))
  · exact (endpointC h 22 0 55 0 (by decide))
  · exact (endpointC h 22 0 47 1 (by decide))
  · exact (endpointC h 22 0 62 1 (by decide))
  · exact (endpointC h 26 0 11 0 (by decide))
  · exact (endpointC h 26 0 47 0 (by decide))
  · exact (endpointC h 26 0 35 1 (by decide))
  · exact (endpointC h 26 0 37 1 (by decide))
  · exact (endpointC h 26 0 41 1 (by decide))
  · exact (endpointC h 26 0 62 1 (by decide))
  · exact (endpointC h 31 0 2 0 (by decide))
  · exact (endpointC h 31 0 7 0 (by decide))
  · exact (endpointC h 31 0 11 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg148 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2368 ≤ i) (hhi : i < 2384) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2368 ∨ i = 2369 ∨ i = 2370 ∨ i = 2371 ∨ i = 2372 ∨ i = 2373 ∨ i = 2374 ∨ i = 2375 ∨ i = 2376 ∨ i = 2377 ∨ i = 2378 ∨ i = 2379 ∨ i = 2380 ∨ i = 2381 ∨ i = 2382 ∨ i = 2383 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 31 0 13 0 (by decide))
  · exact (endpointC h 31 0 14 0 (by decide))
  · exact (endpointC h 31 0 21 0 (by decide))
  · exact (endpointC h 31 0 25 0 (by decide))
  · exact (endpointC h 31 0 26 0 (by decide))
  · exact (endpointC h 31 0 28 0 (by decide))
  · exact (endpointC h 31 0 35 0 (by decide))
  · exact (endpointC h 31 0 37 0 (by decide))
  · exact (endpointC h 31 0 38 0 (by decide))
  · exact (endpointC h 31 0 41 0 (by decide))
  · exact (endpointC h 31 0 42 0 (by decide))
  · exact (endpointC h 31 0 47 0 (by decide))
  · exact (endpointC h 31 0 49 0 (by decide))
  · exact (endpointC h 31 0 50 0 (by decide))
  · exact (endpointC h 31 0 52 0 (by decide))
  · exact (endpointC h 31 0 55 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg149 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2384 ≤ i) (hhi : i < 2400) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2384 ∨ i = 2385 ∨ i = 2386 ∨ i = 2387 ∨ i = 2388 ∨ i = 2389 ∨ i = 2390 ∨ i = 2391 ∨ i = 2392 ∨ i = 2393 ∨ i = 2394 ∨ i = 2395 ∨ i = 2396 ∨ i = 2397 ∨ i = 2398 ∨ i = 2399 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 31 0 56 0 (by decide))
  · exact (endpointC h 31 0 59 0 (by decide))
  · exact (endpointC h 31 0 61 0 (by decide))
  · exact (endpointC h 31 0 62 0 (by decide))
  · exact (endpointC h 31 0 1 1 (by decide))
  · exact (endpointC h 31 0 2 1 (by decide))
  · exact (endpointC h 31 0 7 1 (by decide))
  · exact (endpointC h 31 0 11 1 (by decide))
  · exact (endpointC h 31 0 13 1 (by decide))
  · exact (endpointC h 31 0 14 1 (by decide))
  · exact (endpointC h 31 0 19 1 (by decide))
  · exact (endpointC h 31 0 21 1 (by decide))
  · exact (endpointC h 31 0 22 1 (by decide))
  · exact (endpointC h 31 0 25 1 (by decide))
  · exact (endpointC h 31 0 26 1 (by decide))
  · exact (endpointC h 31 0 28 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg150 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2400 ≤ i) (hhi : i < 2416) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2400 ∨ i = 2401 ∨ i = 2402 ∨ i = 2403 ∨ i = 2404 ∨ i = 2405 ∨ i = 2406 ∨ i = 2407 ∨ i = 2408 ∨ i = 2409 ∨ i = 2410 ∨ i = 2411 ∨ i = 2412 ∨ i = 2413 ∨ i = 2414 ∨ i = 2415 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 31 0 35 1 (by decide))
  · exact (endpointC h 31 0 37 1 (by decide))
  · exact (endpointC h 31 0 38 1 (by decide))
  · exact (endpointC h 31 0 41 1 (by decide))
  · exact (endpointC h 31 0 42 1 (by decide))
  · exact (endpointC h 31 0 44 1 (by decide))
  · exact (endpointC h 31 0 47 1 (by decide))
  · exact (endpointC h 31 0 49 1 (by decide))
  · exact (endpointC h 31 0 50 1 (by decide))
  · exact (endpointC h 31 0 52 1 (by decide))
  · exact (endpointC h 31 0 55 1 (by decide))
  · exact (endpointC h 31 0 56 1 (by decide))
  · exact (endpointC h 31 0 59 1 (by decide))
  · exact (endpointC h 31 0 61 1 (by decide))
  · exact (endpointC h 31 0 62 1 (by decide))
  · exact (endpointC h 32 0 11 0 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg151 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2416 ≤ i) (hhi : i < 2432) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2416 ∨ i = 2417 ∨ i = 2418 ∨ i = 2419 ∨ i = 2420 ∨ i = 2421 ∨ i = 2422 ∨ i = 2423 ∨ i = 2424 ∨ i = 2425 ∨ i = 2426 ∨ i = 2427 ∨ i = 2428 ∨ i = 2429 ∨ i = 2430 ∨ i = 2431 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 32 0 25 0 (by decide))
  · exact (endpointC h 32 0 26 0 (by decide))
  · exact (endpointC h 32 0 35 0 (by decide))
  · exact (endpointC h 32 0 37 0 (by decide))
  · exact (endpointC h 32 0 38 0 (by decide))
  · exact (endpointC h 32 0 41 0 (by decide))
  · exact (endpointC h 32 0 42 0 (by decide))
  · exact (endpointC h 32 0 47 0 (by decide))
  · exact (endpointC h 32 0 55 0 (by decide))
  · exact (endpointC h 32 0 59 0 (by decide))
  · exact (endpointC h 32 0 62 0 (by decide))
  · exact (endpointC h 32 1 19 1 (by decide))
  · exact (endpointC h 32 1 21 1 (by decide))
  · exact (endpointC h 32 1 22 1 (by decide))
  · exact (endpointC h 32 1 25 1 (by decide))
  · exact (endpointC h 32 1 35 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg152 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2432 ≤ i) (hhi : i < 2448) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2432 ∨ i = 2433 ∨ i = 2434 ∨ i = 2435 ∨ i = 2436 ∨ i = 2437 ∨ i = 2438 ∨ i = 2439 ∨ i = 2440 ∨ i = 2441 ∨ i = 2442 ∨ i = 2443 ∨ i = 2444 ∨ i = 2445 ∨ i = 2446 ∨ i = 2447 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 32 1 37 1 (by decide))
  · exact (endpointC h 32 1 38 1 (by decide))
  · exact (endpointC h 32 1 41 1 (by decide))
  · exact (endpointC h 32 1 42 1 (by decide))
  · exact (endpointC h 32 1 47 1 (by decide))
  · exact (endpointC h 32 1 55 1 (by decide))
  · exact (endpointC h 32 1 59 1 (by decide))
  · exact (endpointC h 32 1 62 1 (by decide))
  · exact (endpointC h 35 0 11 0 (by decide))
  · exact (endpointC h 35 0 37 0 (by decide))
  · exact (endpointC h 35 0 47 0 (by decide))
  · exact (endpointC h 35 0 55 0 (by decide))
  · exact (endpointC h 35 0 62 0 (by decide))
  · exact (endpointC h 35 0 19 1 (by decide))
  · exact (endpointC h 35 0 22 1 (by decide))
  · exact (endpointC h 35 0 62 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg153 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2448 ≤ i) (hhi : i < 2464) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2448 ∨ i = 2449 ∨ i = 2450 ∨ i = 2451 ∨ i = 2452 ∨ i = 2453 ∨ i = 2454 ∨ i = 2455 ∨ i = 2456 ∨ i = 2457 ∨ i = 2458 ∨ i = 2459 ∨ i = 2460 ∨ i = 2461 ∨ i = 2462 ∨ i = 2463 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 37 0 47 0 (by decide))
  · exact (endpointC h 37 0 25 1 (by decide))
  · exact (endpointC h 38 0 47 0 (by decide))
  · exact (endpointC h 38 0 59 0 (by decide))
  · exact (endpointC h 38 0 11 1 (by decide))
  · exact (endpointC h 41 0 47 0 (by decide))
  · exact (endpointC h 41 0 19 1 (by decide))
  · exact (endpointC h 42 0 47 0 (by decide))
  · exact (endpointC h 42 0 55 0 (by decide))
  · exact (endpointC h 42 0 25 1 (by decide))
  · exact (endpointC h 42 0 47 1 (by decide))
  · exact (endpointC h 47 0 11 0 (by decide))
  · exact (endpointC h 47 0 31 0 (by decide))
  · exact (endpointC h 47 0 59 0 (by decide))
  · exact (endpointC h 47 0 19 1 (by decide))
  · exact (endpointC h 47 0 21 1 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg154 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2464 ≤ i) (hhi : i < 2480) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2464 ∨ i = 2465 ∨ i = 2466 ∨ i = 2467 ∨ i = 2468 ∨ i = 2469 ∨ i = 2470 ∨ i = 2471 ∨ i = 2472 ∨ i = 2473 ∨ i = 2474 ∨ i = 2475 ∨ i = 2476 ∨ i = 2477 ∨ i = 2478 ∨ i = 2479 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (endpointC h 47 0 25 1 (by decide))
  · exact (endpointC h 47 0 59 1 (by decide))
  · exact (endpointC h 59 0 47 0 (by decide))
  · exact (endpointC h 62 0 35 0 (by decide))
  · exact (endpointC h 62 0 55 1 (by decide))
  · exact (missingC h 1 (by decide))
  · exact (firstC ct0 1 (by decide))
  · exact (stayC ct0 2 1 (by decide) (by decide))
  · exact (stayC ct0 3 1 (by decide) (by decide))
  · exact (missingC h 4 (by decide))
  · exact (firstC ct0 4 (by decide))
  · exact (incC ct0 4 2 (by decide))
  · exact (stayC ct0 5 1 (by decide) (by decide))
  · exact (stayC ct0 5 2 (by decide) (by decide))
  · exact (missingC h 6 (by decide))
  · exact (stayC ct0 6 1 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg155 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2480 ≤ i) (hhi : i < 2496) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2480 ∨ i = 2481 ∨ i = 2482 ∨ i = 2483 ∨ i = 2484 ∨ i = 2485 ∨ i = 2486 ∨ i = 2487 ∨ i = 2488 ∨ i = 2489 ∨ i = 2490 ∨ i = 2491 ∨ i = 2492 ∨ i = 2493 ∨ i = 2494 ∨ i = 2495 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 6 2 (by decide) (by decide))
  · exact (incC ct0 6 3 (by decide))
  · exact (stayC ct0 7 1 (by decide) (by decide))
  · exact (stayC ct0 7 2 (by decide) (by decide))
  · exact (stayC ct0 7 3 (by decide) (by decide))
  · exact (missingC h 8 (by decide))
  · exact (incC ct0 8 2 (by decide))
  · exact (incC ct0 8 3 (by decide))
  · exact (incC ct0 8 4 (by decide))
  · exact (stayC ct0 9 2 (by decide) (by decide))
  · exact (stayC ct0 9 3 (by decide) (by decide))
  · exact (stayC ct0 9 4 (by decide) (by decide))
  · exact (missingC h 10 (by decide))
  · exact (stayC ct0 10 2 (by decide) (by decide))
  · exact (stayC ct0 10 3 (by decide) (by decide))
  · exact (stayC ct0 10 4 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg156 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2496 ≤ i) (hhi : i < 2512) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2496 ∨ i = 2497 ∨ i = 2498 ∨ i = 2499 ∨ i = 2500 ∨ i = 2501 ∨ i = 2502 ∨ i = 2503 ∨ i = 2504 ∨ i = 2505 ∨ i = 2506 ∨ i = 2507 ∨ i = 2508 ∨ i = 2509 ∨ i = 2510 ∨ i = 2511 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (incC ct0 10 4 (by decide))
  · exact (stayC ct0 11 2 (by decide) (by decide))
  · exact (stayC ct0 11 3 (by decide) (by decide))
  · exact (stayC ct0 11 4 (by decide) (by decide))
  · exact (stayC ct0 12 2 (by decide) (by decide))
  · exact (stayC ct0 12 3 (by decide) (by decide))
  · exact (stayC ct0 12 4 (by decide) (by decide))
  · exact (stayC ct0 13 2 (by decide) (by decide))
  · exact (stayC ct0 13 3 (by decide) (by decide))
  · exact (stayC ct0 13 4 (by decide) (by decide))
  · exact (missingC h 14 (by decide))
  · exact (stayC ct0 14 2 (by decide) (by decide))
  · exact (stayC ct0 14 4 (by decide) (by decide))
  · exact (incC ct0 14 4 (by decide))
  · exact (stayC ct0 15 2 (by decide) (by decide))
  · exact (stayC ct0 15 4 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg157 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2512 ≤ i) (hhi : i < 2528) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2512 ∨ i = 2513 ∨ i = 2514 ∨ i = 2515 ∨ i = 2516 ∨ i = 2517 ∨ i = 2518 ∨ i = 2519 ∨ i = 2520 ∨ i = 2521 ∨ i = 2522 ∨ i = 2523 ∨ i = 2524 ∨ i = 2525 ∨ i = 2526 ∨ i = 2527 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (missingC h 16 (by decide))
  · exact (incC ct0 16 3 (by decide))
  · exact (incC ct0 16 5 (by decide))
  · exact (stayC ct0 17 3 (by decide) (by decide))
  · exact (stayC ct0 17 5 (by decide) (by decide))
  · exact (missingC h 18 (by decide))
  · exact (stayC ct0 18 3 (by decide) (by decide))
  · exact (stayC ct0 18 5 (by decide) (by decide))
  · exact (incC ct0 18 6 (by decide))
  · exact (stayC ct0 19 3 (by decide) (by decide))
  · exact (stayC ct0 19 5 (by decide) (by decide))
  · exact (stayC ct0 19 6 (by decide) (by decide))
  · exact (missingC h 20 (by decide))
  · exact (stayC ct0 20 3 (by decide) (by decide))
  · exact (stayC ct0 20 5 (by decide) (by decide))
  · exact (stayC ct0 20 6 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg158 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2528 ≤ i) (hhi : i < 2544) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2528 ∨ i = 2529 ∨ i = 2530 ∨ i = 2531 ∨ i = 2532 ∨ i = 2533 ∨ i = 2534 ∨ i = 2535 ∨ i = 2536 ∨ i = 2537 ∨ i = 2538 ∨ i = 2539 ∨ i = 2540 ∨ i = 2541 ∨ i = 2542 ∨ i = 2543 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (incC ct0 20 7 (by decide))
  · exact (stayC ct0 21 3 (by decide) (by decide))
  · exact (stayC ct0 21 5 (by decide) (by decide))
  · exact (stayC ct0 21 6 (by decide) (by decide))
  · exact (stayC ct0 21 7 (by decide) (by decide))
  · exact (stayC ct0 22 3 (by decide) (by decide))
  · exact (stayC ct0 22 5 (by decide) (by decide))
  · exact (stayC ct0 22 6 (by decide) (by decide))
  · exact (stayC ct0 22 7 (by decide) (by decide))
  · exact (stayC ct0 23 3 (by decide) (by decide))
  · exact (stayC ct0 23 5 (by decide) (by decide))
  · exact (stayC ct0 23 6 (by decide) (by decide))
  · exact (stayC ct0 23 7 (by decide) (by decide))
  · exact (missingC h 24 (by decide))
  · exact (stayC ct0 24 3 (by decide) (by decide))
  · exact (stayC ct0 24 6 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg159 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2544 ≤ i) (hhi : i < 2560) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2544 ∨ i = 2545 ∨ i = 2546 ∨ i = 2547 ∨ i = 2548 ∨ i = 2549 ∨ i = 2550 ∨ i = 2551 ∨ i = 2552 ∨ i = 2553 ∨ i = 2554 ∨ i = 2555 ∨ i = 2556 ∨ i = 2557 ∨ i = 2558 ∨ i = 2559 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (incC ct0 24 6 (by decide))
  · exact (stayC ct0 24 7 (by decide) (by decide))
  · exact (stayC ct0 25 3 (by decide) (by decide))
  · exact (stayC ct0 25 6 (by decide) (by decide))
  · exact (stayC ct0 25 7 (by decide) (by decide))
  · exact (stayC ct0 26 3 (by decide) (by decide))
  · exact (stayC ct0 26 6 (by decide) (by decide))
  · exact (stayC ct0 26 7 (by decide) (by decide))
  · exact (missingC h 27 (by decide))
  · exact (incC ct0 27 4 (by decide))
  · exact (stayC ct0 27 6 (by decide) (by decide))
  · exact (stayC ct0 27 7 (by decide) (by decide))
  · exact (missingC h 28 (by decide))
  · exact (incC ct0 28 5 (by decide))
  · exact (incC ct0 28 7 (by decide))
  · exact (incC ct0 28 8 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg160 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2560 ≤ i) (hhi : i < 2576) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2560 ∨ i = 2561 ∨ i = 2562 ∨ i = 2563 ∨ i = 2564 ∨ i = 2565 ∨ i = 2566 ∨ i = 2567 ∨ i = 2568 ∨ i = 2569 ∨ i = 2570 ∨ i = 2571 ∨ i = 2572 ∨ i = 2573 ∨ i = 2574 ∨ i = 2575 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (missingC h 29 (by decide))
  · exact (incC ct0 29 6 (by decide))
  · exact (stayC ct0 29 8 (by decide) (by decide))
  · exact (incC ct0 29 8 (by decide))
  · exact (missingC h 30 (by decide))
  · exact (incC ct0 30 7 (by decide))
  · exact (stayC ct0 30 8 (by decide) (by decide))
  · exact (missingC h 31 (by decide))
  · exact (incC ct0 31 8 (by decide))
  · exact (incC ct0 31 9 (by decide))
  · exact (missingC h 32 (by decide))
  · exact (incC ct0 32 9 (by decide))
  · exact (incC ct0 32 10 (by decide))
  · exact (stayC ct0 33 9 (by decide) (by decide))
  · exact (stayC ct0 33 10 (by decide) (by decide))
  · exact (missingC h 34 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg161 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2576 ≤ i) (hhi : i < 2592) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2576 ∨ i = 2577 ∨ i = 2578 ∨ i = 2579 ∨ i = 2580 ∨ i = 2581 ∨ i = 2582 ∨ i = 2583 ∨ i = 2584 ∨ i = 2585 ∨ i = 2586 ∨ i = 2587 ∨ i = 2588 ∨ i = 2589 ∨ i = 2590 ∨ i = 2591 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 34 10 (by decide) (by decide))
  · exact (incC ct0 34 10 (by decide))
  · exact (incC ct0 34 11 (by decide))
  · exact (stayC ct0 35 10 (by decide) (by decide))
  · exact (stayC ct0 35 11 (by decide) (by decide))
  · exact (missingC h 36 (by decide))
  · exact (stayC ct0 36 10 (by decide) (by decide))
  · exact (incC ct0 36 12 (by decide))
  · exact (stayC ct0 37 10 (by decide) (by decide))
  · exact (stayC ct0 37 12 (by decide) (by decide))
  · exact (stayC ct0 38 10 (by decide) (by decide))
  · exact (stayC ct0 38 12 (by decide) (by decide))
  · exact (missingC h 39 (by decide))
  · exact (stayC ct0 39 10 (by decide) (by decide))
  · exact (incC ct0 39 11 (by decide))
  · exact (incC ct0 39 13 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg162 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2592 ≤ i) (hhi : i < 2608) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2592 ∨ i = 2593 ∨ i = 2594 ∨ i = 2595 ∨ i = 2596 ∨ i = 2597 ∨ i = 2598 ∨ i = 2599 ∨ i = 2600 ∨ i = 2601 ∨ i = 2602 ∨ i = 2603 ∨ i = 2604 ∨ i = 2605 ∨ i = 2606 ∨ i = 2607 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (missingC h 40 (by decide))
  · exact (stayC ct0 40 10 (by decide) (by decide))
  · exact (stayC ct0 40 11 (by decide) (by decide))
  · exact (incC ct0 40 12 (by decide))
  · exact (stayC ct0 40 13 (by decide) (by decide))
  · exact (stayC ct0 41 10 (by decide) (by decide))
  · exact (stayC ct0 41 11 (by decide) (by decide))
  · exact (stayC ct0 41 12 (by decide) (by decide))
  · exact (stayC ct0 41 13 (by decide) (by decide))
  · exact (stayC ct0 42 10 (by decide) (by decide))
  · exact (stayC ct0 42 11 (by decide) (by decide))
  · exact (stayC ct0 42 12 (by decide) (by decide))
  · exact (stayC ct0 42 13 (by decide) (by decide))
  · exact (missingC h 43 (by decide))
  · exact (stayC ct0 43 10 (by decide) (by decide))
  · exact (stayC ct0 43 11 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg163 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2608 ≤ i) (hhi : i < 2624) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2608 ∨ i = 2609 ∨ i = 2610 ∨ i = 2611 ∨ i = 2612 ∨ i = 2613 ∨ i = 2614 ∨ i = 2615 ∨ i = 2616 ∨ i = 2617 ∨ i = 2618 ∨ i = 2619 ∨ i = 2620 ∨ i = 2621 ∨ i = 2622 ∨ i = 2623 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (incC ct0 43 11 (by decide))
  · exact (stayC ct0 43 12 (by decide) (by decide))
  · exact (stayC ct0 43 13 (by decide) (by decide))
  · exact (missingC h 44 (by decide))
  · exact (incC ct0 44 11 (by decide))
  · exact (incC ct0 44 12 (by decide))
  · exact (incC ct0 44 13 (by decide))
  · exact (incC ct0 44 14 (by decide))
  · exact (missingC h 45 (by decide))
  · exact (stayC ct0 45 12 (by decide) (by decide))
  · exact (incC ct0 45 12 (by decide))
  · exact (incC ct0 45 13 (by decide))
  · exact (stayC ct0 45 14 (by decide) (by decide))
  · exact (incC ct0 45 14 (by decide))
  · exact (missingC h 46 (by decide))
  · exact (stayC ct0 46 12 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg164 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2624 ≤ i) (hhi : i < 2640) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2624 ∨ i = 2625 ∨ i = 2626 ∨ i = 2627 ∨ i = 2628 ∨ i = 2629 ∨ i = 2630 ∨ i = 2631 ∨ i = 2632 ∨ i = 2633 ∨ i = 2634 ∨ i = 2635 ∨ i = 2636 ∨ i = 2637 ∨ i = 2638 ∨ i = 2639 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 46 13 (by decide) (by decide))
  · exact (incC ct0 46 13 (by decide))
  · exact (stayC ct0 46 14 (by decide) (by decide))
  · exact (stayC ct0 47 12 (by decide) (by decide))
  · exact (stayC ct0 47 13 (by decide) (by decide))
  · exact (stayC ct0 47 14 (by decide) (by decide))
  · exact (stayC ct0 48 12 (by decide) (by decide))
  · exact (stayC ct0 48 13 (by decide) (by decide))
  · exact (stayC ct0 48 14 (by decide) (by decide))
  · exact (missingC h 49 (by decide))
  · exact (stayC ct0 49 13 (by decide) (by decide))
  · exact (incC ct0 49 13 (by decide))
  · exact (stayC ct0 49 14 (by decide) (by decide))
  · exact (incC ct0 49 14 (by decide))
  · exact (incC ct0 49 15 (by decide))
  · exact (missingC h 50 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg165 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2640 ≤ i) (hhi : i < 2656) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2640 ∨ i = 2641 ∨ i = 2642 ∨ i = 2643 ∨ i = 2644 ∨ i = 2645 ∨ i = 2646 ∨ i = 2647 ∨ i = 2648 ∨ i = 2649 ∨ i = 2650 ∨ i = 2651 ∨ i = 2652 ∨ i = 2653 ∨ i = 2654 ∨ i = 2655 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 50 13 (by decide) (by decide))
  · exact (stayC ct0 50 14 (by decide) (by decide))
  · exact (incC ct0 50 14 (by decide))
  · exact (stayC ct0 50 15 (by decide) (by decide))
  · exact (missingC h 51 (by decide))
  · exact (stayC ct0 51 13 (by decide) (by decide))
  · exact (stayC ct0 51 14 (by decide) (by decide))
  · exact (stayC ct0 51 15 (by decide) (by decide))
  · exact (incC ct0 51 15 (by decide))
  · exact (missingC h 52 (by decide))
  · exact (stayC ct0 52 14 (by decide) (by decide))
  · exact (incC ct0 52 14 (by decide))
  · exact (incC ct0 52 15 (by decide))
  · exact (incC ct0 52 16 (by decide))
  · exact (missingC h 53 (by decide))
  · exact (stayC ct0 53 14 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg166 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2656 ≤ i) (hhi : i < 2672) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2656 ∨ i = 2657 ∨ i = 2658 ∨ i = 2659 ∨ i = 2660 ∨ i = 2661 ∨ i = 2662 ∨ i = 2663 ∨ i = 2664 ∨ i = 2665 ∨ i = 2666 ∨ i = 2667 ∨ i = 2668 ∨ i = 2669 ∨ i = 2670 ∨ i = 2671 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 53 15 (by decide) (by decide))
  · exact (incC ct0 53 15 (by decide))
  · exact (stayC ct0 53 16 (by decide) (by decide))
  · exact (incC ct0 53 16 (by decide))
  · exact (missingC h 54 (by decide))
  · exact (stayC ct0 54 14 (by decide) (by decide))
  · exact (stayC ct0 54 15 (by decide) (by decide))
  · exact (stayC ct0 54 16 (by decide) (by decide))
  · exact (incC ct0 54 17 (by decide))
  · exact (stayC ct0 55 14 (by decide) (by decide))
  · exact (stayC ct0 55 15 (by decide) (by decide))
  · exact (stayC ct0 55 16 (by decide) (by decide))
  · exact (stayC ct0 55 17 (by decide) (by decide))
  · exact (missingC h 56 (by decide))
  · exact (incC ct0 56 15 (by decide))
  · exact (incC ct0 56 16 (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg167 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2672 ≤ i) (hhi : i < 2688) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2672 ∨ i = 2673 ∨ i = 2674 ∨ i = 2675 ∨ i = 2676 ∨ i = 2677 ∨ i = 2678 ∨ i = 2679 ∨ i = 2680 ∨ i = 2681 ∨ i = 2682 ∨ i = 2683 ∨ i = 2684 ∨ i = 2685 ∨ i = 2686 ∨ i = 2687 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 56 17 (by decide) (by decide))
  · exact (incC ct0 56 17 (by decide))
  · exact (missingC h 57 (by decide))
  · exact (incC ct0 57 16 (by decide))
  · exact (stayC ct0 57 17 (by decide) (by decide))
  · exact (incC ct0 57 17 (by decide))
  · exact (incC ct0 57 18 (by decide))
  · exact (missingC h 58 (by decide))
  · exact (stayC ct0 58 17 (by decide) (by decide))
  · exact (incC ct0 58 17 (by decide))
  · exact (stayC ct0 58 18 (by decide) (by decide))
  · exact (incC ct0 58 18 (by decide))
  · exact (stayC ct0 59 17 (by decide) (by decide))
  · exact (stayC ct0 59 18 (by decide) (by decide))
  · exact (stayC ct0 60 17 (by decide) (by decide))
  · exact (stayC ct0 60 18 (by decide) (by decide))

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem pg168 {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hlo : 2688 ≤ i) (hhi : i < 2696) :
    CertFive.Valid (total t p d) (bankFn i) := by
  let hv1 := total t
  let hv2 : ∀ {x : Nat}, x ≤ 280 → total t p d x = assign p x := fun b => beforeF (p:=p) (d:=d) (t:=t) b
  let ct0 := counters (t:=t) (p:=p) (d:=d)
  let l3 := (labels (p:=p) (t:=t) (d:=d)).1
  let l5 := (labels (p:=p) (t:=t) (d:=d)).2
  have h_eq : i = 2688 ∨ i = 2689 ∨ i = 2690 ∨ i = 2691 ∨ i = 2692 ∨ i = 2693 ∨ i = 2694 ∨ i = 2695 := by omega
  rcases h_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact (stayC ct0 61 17 (by decide) (by decide))
  · exact (stayC ct0 61 18 (by decide) (by decide))
  · exact (stayC ct0 62 17 (by decide) (by decide))
  · exact (stayC ct0 62 18 (by decide) (by decide))
  · exact (missingC h 63 (by decide))
  · exact (stayC ct0 63 18 (by decide) (by decide))
  · exact (incC ct0 63 18 (by decide))
  · exact (capC h.sh ct0)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem allBank {p : Wedge.Path} {d t} (h : Physical d t p) (sub : [0, 12, 48, 61] ⊆ d) (i : Nat) (hi : i < 2696) :
    CertFive.Valid (total t p d) (bankFn i) := by
  by_cases hm84 : i < 1344
  ·
    by_cases hm42 : i < 672
    ·
      by_cases hm21 : i < 336
      ·
        by_cases hm10 : i < 160
        ·
          by_cases hm5 : i < 80
          ·
            by_cases hm2 : i < 32
            ·
              by_cases hm1 : i < 16
              ·
                exact pg0 h sub i (by omega) (by omega)
              ·
                exact pg1 h sub i (by omega) (by omega)
            ·
              by_cases hm3 : i < 48
              ·
                exact pg2 h sub i (by omega) (by omega)
              ·
                by_cases hm4 : i < 64
                ·
                  exact pg3 h sub i (by omega) (by omega)
                ·
                  exact pg4 h sub i (by omega) (by omega)
          ·
            by_cases hm7 : i < 112
            ·
              by_cases hm6 : i < 96
              ·
                exact pg5 h sub i (by omega) (by omega)
              ·
                exact pg6 h sub i (by omega) (by omega)
            ·
              by_cases hm8 : i < 128
              ·
                exact pg7 h sub i (by omega) (by omega)
              ·
                by_cases hm9 : i < 144
                ·
                  exact pg8 h sub i (by omega) (by omega)
                ·
                  exact pg9 h sub i (by omega) (by omega)
        ·
          by_cases hm15 : i < 240
          ·
            by_cases hm12 : i < 192
            ·
              by_cases hm11 : i < 176
              ·
                exact pg10 h sub i (by omega) (by omega)
              ·
                exact pg11 h sub i (by omega) (by omega)
            ·
              by_cases hm13 : i < 208
              ·
                exact pg12 h sub i (by omega) (by omega)
              ·
                by_cases hm14 : i < 224
                ·
                  exact pg13 h sub i (by omega) (by omega)
                ·
                  exact pg14 h sub i (by omega) (by omega)
          ·
            by_cases hm18 : i < 288
            ·
              by_cases hm16 : i < 256
              ·
                exact pg15 h sub i (by omega) (by omega)
              ·
                by_cases hm17 : i < 272
                ·
                  exact pg16 h sub i (by omega) (by omega)
                ·
                  exact pg17 h sub i (by omega) (by omega)
            ·
              by_cases hm19 : i < 304
              ·
                exact pg18 h sub i (by omega) (by omega)
              ·
                by_cases hm20 : i < 320
                ·
                  exact pg19 h sub i (by omega) (by omega)
                ·
                  exact pg20 h sub i (by omega) (by omega)
      ·
        by_cases hm31 : i < 496
        ·
          by_cases hm26 : i < 416
          ·
            by_cases hm23 : i < 368
            ·
              by_cases hm22 : i < 352
              ·
                exact pg21 h sub i (by omega) (by omega)
              ·
                exact pg22 h sub i (by omega) (by omega)
            ·
              by_cases hm24 : i < 384
              ·
                exact pg23 h sub i (by omega) (by omega)
              ·
                by_cases hm25 : i < 400
                ·
                  exact pg24 h sub i (by omega) (by omega)
                ·
                  exact pg25 h sub i (by omega) (by omega)
          ·
            by_cases hm28 : i < 448
            ·
              by_cases hm27 : i < 432
              ·
                exact pg26 h sub i (by omega) (by omega)
              ·
                exact pg27 h sub i (by omega) (by omega)
            ·
              by_cases hm29 : i < 464
              ·
                exact pg28 h sub i (by omega) (by omega)
              ·
                by_cases hm30 : i < 480
                ·
                  exact pg29 h sub i (by omega) (by omega)
                ·
                  exact pg30 h sub i (by omega) (by omega)
        ·
          by_cases hm36 : i < 576
          ·
            by_cases hm33 : i < 528
            ·
              by_cases hm32 : i < 512
              ·
                exact pg31 h sub i (by omega) (by omega)
              ·
                exact pg32 h sub i (by omega) (by omega)
            ·
              by_cases hm34 : i < 544
              ·
                exact pg33 h sub i (by omega) (by omega)
              ·
                by_cases hm35 : i < 560
                ·
                  exact pg34 h sub i (by omega) (by omega)
                ·
                  exact pg35 h sub i (by omega) (by omega)
          ·
            by_cases hm39 : i < 624
            ·
              by_cases hm37 : i < 592
              ·
                exact pg36 h sub i (by omega) (by omega)
              ·
                by_cases hm38 : i < 608
                ·
                  exact pg37 h sub i (by omega) (by omega)
                ·
                  exact pg38 h sub i (by omega) (by omega)
            ·
              by_cases hm40 : i < 640
              ·
                exact pg39 h sub i (by omega) (by omega)
              ·
                by_cases hm41 : i < 656
                ·
                  exact pg40 h sub i (by omega) (by omega)
                ·
                  exact pg41 h sub i (by omega) (by omega)
    ·
      by_cases hm63 : i < 1008
      ·
        by_cases hm52 : i < 832
        ·
          by_cases hm47 : i < 752
          ·
            by_cases hm44 : i < 704
            ·
              by_cases hm43 : i < 688
              ·
                exact pg42 h sub i (by omega) (by omega)
              ·
                exact pg43 h sub i (by omega) (by omega)
            ·
              by_cases hm45 : i < 720
              ·
                exact pg44 h sub i (by omega) (by omega)
              ·
                by_cases hm46 : i < 736
                ·
                  exact pg45 h sub i (by omega) (by omega)
                ·
                  exact pg46 h sub i (by omega) (by omega)
          ·
            by_cases hm49 : i < 784
            ·
              by_cases hm48 : i < 768
              ·
                exact pg47 h sub i (by omega) (by omega)
              ·
                exact pg48 h sub i (by omega) (by omega)
            ·
              by_cases hm50 : i < 800
              ·
                exact pg49 h sub i (by omega) (by omega)
              ·
                by_cases hm51 : i < 816
                ·
                  exact pg50 h sub i (by omega) (by omega)
                ·
                  exact pg51 h sub i (by omega) (by omega)
        ·
          by_cases hm57 : i < 912
          ·
            by_cases hm54 : i < 864
            ·
              by_cases hm53 : i < 848
              ·
                exact pg52 h sub i (by omega) (by omega)
              ·
                exact pg53 h sub i (by omega) (by omega)
            ·
              by_cases hm55 : i < 880
              ·
                exact pg54 h sub i (by omega) (by omega)
              ·
                by_cases hm56 : i < 896
                ·
                  exact pg55 h sub i (by omega) (by omega)
                ·
                  exact pg56 h sub i (by omega) (by omega)
          ·
            by_cases hm60 : i < 960
            ·
              by_cases hm58 : i < 928
              ·
                exact pg57 h sub i (by omega) (by omega)
              ·
                by_cases hm59 : i < 944
                ·
                  exact pg58 h sub i (by omega) (by omega)
                ·
                  exact pg59 h sub i (by omega) (by omega)
            ·
              by_cases hm61 : i < 976
              ·
                exact pg60 h sub i (by omega) (by omega)
              ·
                by_cases hm62 : i < 992
                ·
                  exact pg61 h sub i (by omega) (by omega)
                ·
                  exact pg62 h sub i (by omega) (by omega)
      ·
        by_cases hm73 : i < 1168
        ·
          by_cases hm68 : i < 1088
          ·
            by_cases hm65 : i < 1040
            ·
              by_cases hm64 : i < 1024
              ·
                exact pg63 h sub i (by omega) (by omega)
              ·
                exact pg64 h sub i (by omega) (by omega)
            ·
              by_cases hm66 : i < 1056
              ·
                exact pg65 h sub i (by omega) (by omega)
              ·
                by_cases hm67 : i < 1072
                ·
                  exact pg66 h sub i (by omega) (by omega)
                ·
                  exact pg67 h sub i (by omega) (by omega)
          ·
            by_cases hm70 : i < 1120
            ·
              by_cases hm69 : i < 1104
              ·
                exact pg68 h sub i (by omega) (by omega)
              ·
                exact pg69 h sub i (by omega) (by omega)
            ·
              by_cases hm71 : i < 1136
              ·
                exact pg70 h sub i (by omega) (by omega)
              ·
                by_cases hm72 : i < 1152
                ·
                  exact pg71 h sub i (by omega) (by omega)
                ·
                  exact pg72 h sub i (by omega) (by omega)
        ·
          by_cases hm78 : i < 1248
          ·
            by_cases hm75 : i < 1200
            ·
              by_cases hm74 : i < 1184
              ·
                exact pg73 h sub i (by omega) (by omega)
              ·
                exact pg74 h sub i (by omega) (by omega)
            ·
              by_cases hm76 : i < 1216
              ·
                exact pg75 h sub i (by omega) (by omega)
              ·
                by_cases hm77 : i < 1232
                ·
                  exact pg76 h sub i (by omega) (by omega)
                ·
                  exact pg77 h sub i (by omega) (by omega)
          ·
            by_cases hm81 : i < 1296
            ·
              by_cases hm79 : i < 1264
              ·
                exact pg78 h sub i (by omega) (by omega)
              ·
                by_cases hm80 : i < 1280
                ·
                  exact pg79 h sub i (by omega) (by omega)
                ·
                  exact pg80 h sub i (by omega) (by omega)
            ·
              by_cases hm82 : i < 1312
              ·
                exact pg81 h sub i (by omega) (by omega)
              ·
                by_cases hm83 : i < 1328
                ·
                  exact pg82 h sub i (by omega) (by omega)
                ·
                  exact pg83 h sub i (by omega) (by omega)
  ·
    by_cases hm126 : i < 2016
    ·
      by_cases hm105 : i < 1680
      ·
        by_cases hm94 : i < 1504
        ·
          by_cases hm89 : i < 1424
          ·
            by_cases hm86 : i < 1376
            ·
              by_cases hm85 : i < 1360
              ·
                exact pg84 h sub i (by omega) (by omega)
              ·
                exact pg85 h sub i (by omega) (by omega)
            ·
              by_cases hm87 : i < 1392
              ·
                exact pg86 h sub i (by omega) (by omega)
              ·
                by_cases hm88 : i < 1408
                ·
                  exact pg87 h sub i (by omega) (by omega)
                ·
                  exact pg88 h sub i (by omega) (by omega)
          ·
            by_cases hm91 : i < 1456
            ·
              by_cases hm90 : i < 1440
              ·
                exact pg89 h sub i (by omega) (by omega)
              ·
                exact pg90 h sub i (by omega) (by omega)
            ·
              by_cases hm92 : i < 1472
              ·
                exact pg91 h sub i (by omega) (by omega)
              ·
                by_cases hm93 : i < 1488
                ·
                  exact pg92 h sub i (by omega) (by omega)
                ·
                  exact pg93 h sub i (by omega) (by omega)
        ·
          by_cases hm99 : i < 1584
          ·
            by_cases hm96 : i < 1536
            ·
              by_cases hm95 : i < 1520
              ·
                exact pg94 h sub i (by omega) (by omega)
              ·
                exact pg95 h sub i (by omega) (by omega)
            ·
              by_cases hm97 : i < 1552
              ·
                exact pg96 h sub i (by omega) (by omega)
              ·
                by_cases hm98 : i < 1568
                ·
                  exact pg97 h sub i (by omega) (by omega)
                ·
                  exact pg98 h sub i (by omega) (by omega)
          ·
            by_cases hm102 : i < 1632
            ·
              by_cases hm100 : i < 1600
              ·
                exact pg99 h sub i (by omega) (by omega)
              ·
                by_cases hm101 : i < 1616
                ·
                  exact pg100 h sub i (by omega) (by omega)
                ·
                  exact pg101 h sub i (by omega) (by omega)
            ·
              by_cases hm103 : i < 1648
              ·
                exact pg102 h sub i (by omega) (by omega)
              ·
                by_cases hm104 : i < 1664
                ·
                  exact pg103 h sub i (by omega) (by omega)
                ·
                  exact pg104 h sub i (by omega) (by omega)
      ·
        by_cases hm115 : i < 1840
        ·
          by_cases hm110 : i < 1760
          ·
            by_cases hm107 : i < 1712
            ·
              by_cases hm106 : i < 1696
              ·
                exact pg105 h sub i (by omega) (by omega)
              ·
                exact pg106 h sub i (by omega) (by omega)
            ·
              by_cases hm108 : i < 1728
              ·
                exact pg107 h sub i (by omega) (by omega)
              ·
                by_cases hm109 : i < 1744
                ·
                  exact pg108 h sub i (by omega) (by omega)
                ·
                  exact pg109 h sub i (by omega) (by omega)
          ·
            by_cases hm112 : i < 1792
            ·
              by_cases hm111 : i < 1776
              ·
                exact pg110 h sub i (by omega) (by omega)
              ·
                exact pg111 h sub i (by omega) (by omega)
            ·
              by_cases hm113 : i < 1808
              ·
                exact pg112 h sub i (by omega) (by omega)
              ·
                by_cases hm114 : i < 1824
                ·
                  exact pg113 h sub i (by omega) (by omega)
                ·
                  exact pg114 h sub i (by omega) (by omega)
        ·
          by_cases hm120 : i < 1920
          ·
            by_cases hm117 : i < 1872
            ·
              by_cases hm116 : i < 1856
              ·
                exact pg115 h sub i (by omega) (by omega)
              ·
                exact pg116 h sub i (by omega) (by omega)
            ·
              by_cases hm118 : i < 1888
              ·
                exact pg117 h sub i (by omega) (by omega)
              ·
                by_cases hm119 : i < 1904
                ·
                  exact pg118 h sub i (by omega) (by omega)
                ·
                  exact pg119 h sub i (by omega) (by omega)
          ·
            by_cases hm123 : i < 1968
            ·
              by_cases hm121 : i < 1936
              ·
                exact pg120 h sub i (by omega) (by omega)
              ·
                by_cases hm122 : i < 1952
                ·
                  exact pg121 h sub i (by omega) (by omega)
                ·
                  exact pg122 h sub i (by omega) (by omega)
            ·
              by_cases hm124 : i < 1984
              ·
                exact pg123 h sub i (by omega) (by omega)
              ·
                by_cases hm125 : i < 2000
                ·
                  exact pg124 h sub i (by omega) (by omega)
                ·
                  exact pg125 h sub i (by omega) (by omega)
    ·
      by_cases hm147 : i < 2352
      ·
        by_cases hm136 : i < 2176
        ·
          by_cases hm131 : i < 2096
          ·
            by_cases hm128 : i < 2048
            ·
              by_cases hm127 : i < 2032
              ·
                exact pg126 h sub i (by omega) (by omega)
              ·
                exact pg127 h sub i (by omega) (by omega)
            ·
              by_cases hm129 : i < 2064
              ·
                exact pg128 h sub i (by omega) (by omega)
              ·
                by_cases hm130 : i < 2080
                ·
                  exact pg129 h sub i (by omega) (by omega)
                ·
                  exact pg130 h sub i (by omega) (by omega)
          ·
            by_cases hm133 : i < 2128
            ·
              by_cases hm132 : i < 2112
              ·
                exact pg131 h sub i (by omega) (by omega)
              ·
                exact pg132 h sub i (by omega) (by omega)
            ·
              by_cases hm134 : i < 2144
              ·
                exact pg133 h sub i (by omega) (by omega)
              ·
                by_cases hm135 : i < 2160
                ·
                  exact pg134 h sub i (by omega) (by omega)
                ·
                  exact pg135 h sub i (by omega) (by omega)
        ·
          by_cases hm141 : i < 2256
          ·
            by_cases hm138 : i < 2208
            ·
              by_cases hm137 : i < 2192
              ·
                exact pg136 h sub i (by omega) (by omega)
              ·
                exact pg137 h sub i (by omega) (by omega)
            ·
              by_cases hm139 : i < 2224
              ·
                exact pg138 h sub i (by omega) (by omega)
              ·
                by_cases hm140 : i < 2240
                ·
                  exact pg139 h sub i (by omega) (by omega)
                ·
                  exact pg140 h sub i (by omega) (by omega)
          ·
            by_cases hm144 : i < 2304
            ·
              by_cases hm142 : i < 2272
              ·
                exact pg141 h sub i (by omega) (by omega)
              ·
                by_cases hm143 : i < 2288
                ·
                  exact pg142 h sub i (by omega) (by omega)
                ·
                  exact pg143 h sub i (by omega) (by omega)
            ·
              by_cases hm145 : i < 2320
              ·
                exact pg144 h sub i (by omega) (by omega)
              ·
                by_cases hm146 : i < 2336
                ·
                  exact pg145 h sub i (by omega) (by omega)
                ·
                  exact pg146 h sub i (by omega) (by omega)
      ·
        by_cases hm158 : i < 2528
        ·
          by_cases hm152 : i < 2432
          ·
            by_cases hm149 : i < 2384
            ·
              by_cases hm148 : i < 2368
              ·
                exact pg147 h sub i (by omega) (by omega)
              ·
                exact pg148 h sub i (by omega) (by omega)
            ·
              by_cases hm150 : i < 2400
              ·
                exact pg149 h sub i (by omega) (by omega)
              ·
                by_cases hm151 : i < 2416
                ·
                  exact pg150 h sub i (by omega) (by omega)
                ·
                  exact pg151 h sub i (by omega) (by omega)
          ·
            by_cases hm155 : i < 2480
            ·
              by_cases hm153 : i < 2448
              ·
                exact pg152 h sub i (by omega) (by omega)
              ·
                by_cases hm154 : i < 2464
                ·
                  exact pg153 h sub i (by omega) (by omega)
                ·
                  exact pg154 h sub i (by omega) (by omega)
            ·
              by_cases hm156 : i < 2496
              ·
                exact pg155 h sub i (by omega) (by omega)
              ·
                by_cases hm157 : i < 2512
                ·
                  exact pg156 h sub i (by omega) (by omega)
                ·
                  exact pg157 h sub i (by omega) (by omega)
        ·
          by_cases hm163 : i < 2608
          ·
            by_cases hm160 : i < 2560
            ·
              by_cases hm159 : i < 2544
              ·
                exact pg158 h sub i (by omega) (by omega)
              ·
                exact pg159 h sub i (by omega) (by omega)
            ·
              by_cases hm161 : i < 2576
              ·
                exact pg160 h sub i (by omega) (by omega)
              ·
                by_cases hm162 : i < 2592
                ·
                  exact pg161 h sub i (by omega) (by omega)
                ·
                  exact pg162 h sub i (by omega) (by omega)
          ·
            by_cases hm166 : i < 2656
            ·
              by_cases hm164 : i < 2624
              ·
                exact pg163 h sub i (by omega) (by omega)
              ·
                by_cases hm165 : i < 2640
                ·
                  exact pg164 h sub i (by omega) (by omega)
                ·
                  exact pg165 h sub i (by omega) (by omega)
            ·
              by_cases hm167 : i < 2672
              ·
                exact pg166 h sub i (by omega) (by omega)
              ·
                by_cases hm168 : i < 2688
                ·
                  exact pg167 h sub i (by omega) (by omega)
                ·
                  exact pg168 h sub i (by omega) (by omega)

end F61BankH1H2Proof

open Wedge Q7.FiveReach CertFive F61BankH1H2Proof

set_option maxHeartbeats 20000000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro s q inj adj a b c d e f l b2 c2 d2 e2 sh has _seen j0 j1 j2 j3
  let p : Wedge.Path := fun i => (s i, q i)
  have g : Good p := ⟨fun i j eq => inj i j (congrArg Prod.fst eq) (congrArg Prod.snd eq), adj⟩
  obtain ⟨t, u, h⟩ := projection p g
  have cnt : jumps (List.ofFn s) = 5 := by
    rw [sh]; simp only [List.append_assoc, jumpsRun, stepRun, lastRun]; decide
  have eq : jumps (List.ofFn s) = changes (p 0).1 (tailSides p 0 51 rfl) := by
    rw [List.ofFn_succ, jumps]; apply congrArg (changes (s 0)); unfold tailSides; apply congrArg List.ofFn; funext i; apply congrArg s; exact Fin.ext (by simp)
  rw [← eq, cnt] at h
  have ne : s 0 ≠ s 51 := by
    have i := congrArg List.head? sh; have j := congrArg List.getLast? sh
    rw [List.ofFn_succ] at i; rw [List.ofFn_succ_last, List.replicate_succ' (n:=f)] at j
    simp [List.replicate_succ] at i; simp [List.getLast?_append] at j; simp [i, j]
  have incl : ([0, 12, 48, 61] : List Nat) ⊆ u := by
    intro x hx; have lt : x < 64 := by simp at hx; omega; exact Carries.port (has x hx) lt h
  have hp : Physical u t p := ⟨g, h, ne, fun x hx => (h.ports x).mp (incl ((show CertFive.ports ⊆ [0, 12, 48, 61] by decide) hx))⟩
  have hbank_eq : Classical.choose OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.f61BankH1H2 = bankFn := Classical.choose_spec OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.f61BankH1H2
  have hb0 : total t p u 56 = true := by
    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change assign p (slot 55 0) = true
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j0
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb1 : total t p u 8 = true := by
    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change assign p (slot 7 0) = true
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j1
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb2 : total t p u 24 = true := by
    rw [beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change assign p (slot 23 0) = true
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := j2
    exact ⟨i, (coord (q i) 23 (by decide)).mpr hq, by unfold Q7.FiveReach.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have hb3 : total t p u 96 = false := by
    rw [Bool.eq_false_iff, beforeF (p:=p) (d:=u) (t:=t) (by decide)]
    change ¬(assign p (slot 31 1) = true)
    rw [Q7.FiveReach.cell (p:=p) (by decide) (by decide)]
    rintro ⟨i, hq, hl⟩
    apply j3
    exact ⟨i, (coord (q i) 31 (by decide)).mp hq, by unfold Q7.FiveReach.layer at hl; simp [p] at hl; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  refine ⟨total t p u, ?_, hb0, hb1, hb2, hb3⟩
  intro i hi
  rw [hbank_eq]
  exact allBank hp incl i hi
