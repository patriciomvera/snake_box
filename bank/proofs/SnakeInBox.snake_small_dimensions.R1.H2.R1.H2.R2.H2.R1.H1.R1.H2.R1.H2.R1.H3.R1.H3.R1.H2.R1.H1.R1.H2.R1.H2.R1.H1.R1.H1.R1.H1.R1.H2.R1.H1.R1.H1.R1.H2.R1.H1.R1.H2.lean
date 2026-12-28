import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 9866109059)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259))) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))))) (.fork (.fork (.fork (leaf 20341569134595) (leaf 37933755179011)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 37934023614467)))) (.fork (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))) (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 90719709601923)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547))) (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))))) (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621))) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926082057)))) (.fork (.fork (leaf 79790579942186610048679940) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (.fork (leaf 15944059559941) (leaf 42332338626565))) (.fork (leaf 42333143965709) (.fork (leaf 42333143932933) (leaf 80999653353768227677749252))))) (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 95118293049477))) (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103)))))) (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 25840603750407) (.fork (leaf 43432789794823) (leaf 43433863536647))) (.fork (leaf 43433863667727) (.fork (leaf 81604190059559036492267526) (leaf 87420906365063))))) (.fork (.fork (.fork (leaf 96216999387271) (leaf 96217938927759)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 1187857)))) (.fork (.fork (leaf 44531361898509) (.fork (leaf 44531361898505) (leaf 82208726765350394861289480))) (.fork (leaf 82209907429028706310520840) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 114908697059469)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499))))) (.fork (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227)))) (.fork (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))))) (.fork (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 83418980840616371454885892)))) (.fork (.fork (leaf 99516339626117) (.fork (leaf 117108525670533) (leaf 117110136348821))) (.fork (leaf 122109329903209914249134212) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 30238650327047) (.fork (leaf 47832447049751) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 100615985488007) (leaf 118208171532423))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 48929945346057) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252196339615170568) (leaf 84628054252200188107210760))))) (.fork (.fork (.fork (leaf 84628054252200188107194376) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 3959676955))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171)))))) (.fork (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 10537361555) (.fork (leaf 12550643867) (leaf 10671579283)))) (.fork (.fork (leaf 12550660251) (.fork (leaf 12550627475) (leaf 14698111123))) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275))))) (.fork (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 18143888236565) (.fork (leaf 18143888236557) (leaf 51129505521691)))) (.fork (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 51129237069845))) (.fork (leaf 33537051025421) (.fork (leaf 51129237069837) (leaf 51131384569883))))))) (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))) (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731)))))) (.fork (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893777))))) (.fork (.fork (.fork (leaf 123708011454621) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428443107331) (leaf 54429248413699)))) (.fork (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181))))) (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811084653856798556166) (leaf 88859811120682653817520134)))))) (.fork (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 100617059360903))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582308) (leaf 89464347826477860678582280))))) (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 128104447402149) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084)))) (.fork (.fork (leaf 128154696961127348041973896) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010))))))) (.fork (.fork (.fork (.fork (.fork (leaf 103915460059301) (leaf 95119232770189)) (.fork (leaf 130303739125925) (.fork (leaf 103915460059277) (leaf 130304812884139)))) (.fork (.fork (leaf 103915460010125) (.fork (leaf 130304812884133) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61027123585063) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807))) (.fork (leaf 96218744414351) (.fork (leaf 105015105904783) (leaf 105015105872015)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018))))) (.fork (.fork (.fork (leaf 1482805) (.fork (leaf 33538661834773) (leaf 64325524299827))) (.fork (leaf 64324987412501) (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)))) (.fork (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676))) (.fork (leaf 103915996995749) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65425170161715) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))) (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 66524816023605) (leaf 66524816023593)))))) (.fork (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719541)) (.fork (leaf 106115288719529) (.fork (leaf 106115288703145) (leaf 136902151184553)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 138001394393243) (leaf 138001528610971))))) (.fork (.fork (.fork (leaf 138001260109979) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743)))) (.fork (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719))))) (.fork (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023)))) (.fork (.fork (leaf 64) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999)))))) (.fork (.fork (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))) (.fork (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601))) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))))) (.fork (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559225)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 46734412161093))))) (.fork (.fork (.fork (leaf 55530505183301) (leaf 42336097181701)) (.fork (leaf 55531042054213) (.fork (leaf 46734143692805) (leaf 55530236715013)))) (.fork (.fork (leaf 55531042086981) (.fork (leaf 55530505150469) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)))))) (.fork (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630151012359)))) (.fork (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927))) (.fork (leaf 127007083520135) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1646665) (leaf 48933166964805)) (.fork (leaf 40136939708425) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595147973) (leaf 128107668906181))))) (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274))) (.fork (leaf 1679437) (.fork (leaf 51132458688581) (leaf 59928551710789)))))) (.fork (.fork (.fork (.fork (leaf 59928551710733) (leaf 59928820162629)) (.fork (leaf 59929625501773) (.fork (leaf 51132458639373) (leaf 59928551661581)))) (.fork (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 52232104534087) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 61028197556239) (leaf 52232104501263))) (.fork (leaf 61028197523471) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 100949364644899552838074382) (leaf 1712209)))) (.fork (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (leaf 62127843418185) (.fork (leaf 62127843418129) (leaf 62127843385361))))) (.fork (.fork (.fork (leaf 123709085556937) (leaf 114912724066449)) (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954)))) (.fork (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 64327135158293) (leaf 64327672078421)))))) (.fork (.fork (.fork (.fork (leaf 64327672045589) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 119311307415701))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254295)))) (.fork (.fork (leaf 65426781003847) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 122609976533143))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753)))) (.fork (.fork (leaf 66526426882133) (.fork (leaf 48934106603545) (leaf 66526426882121))) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 66526426865737))))) (.fork (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553)))) (.fork (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 136903762043081))) (.fork (leaf 123709622493385) (.fork (leaf 136903762026697) (leaf 136904298930377)))))) (.fork (.fork (.fork (.fork (leaf 142662397276985583665217688) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983244) (leaf 105180088500219139439820828))))) (.fork (.fork (.fork (leaf 105181121531399715726983196) (leaf 105181121531399715726917660)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797)))) (.fork (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364418591)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 144476007394360208863641758))) (.fork (leaf 123710025212121) (.fork (leaf 123710025212113) (leaf 141302345490641))))) (.fork (.fork (.fork (leaf 141302345474257) (leaf 141302345441489)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15504007331) (leaf 16309379299)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 64328477483107) (leaf 57731139264549))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523)))))) (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 130307497681061)) (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607))))) (.fork (.fork (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037671) (leaf 127008828350631)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (.fork (leaf 66528037642341) (leaf 62129454227529))) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))))) (.fork (.fork (.fork (leaf 136904835915977) (leaf 136904835915945)) (.fork (leaf 128108608430249) (.fork (leaf 136904835899593) (leaf 136904835899561)))) (.fork (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216648))) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))))) (.fork (.fork (.fork (.fork (leaf 67627146567755) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728715) (leaf 138004481728683)))) (.fork (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989))) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 130307497500845))))) (.fork (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 140203773452463))))))) (.fork (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 1974385)) (.fork (leaf 62129856946281) (.fork (leaf 70926084202605) (leaf 62129856946225)))) (.fork (.fork (leaf 62129722695761) (.fork (leaf 70926084153425) (leaf 111225898279995991999184976))) (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336))))) (.fork (.fork (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))) (.fork (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179))) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))))) (.fork (.fork (.fork (.fork (leaf 68727597867109) (leaf 68727597867093)) (.fork (leaf 68727597867061) (.fork (leaf 66528306045013) (leaf 66528306044981)))) (.fork (.fork (leaf 66528305913909) (.fork (leaf 68727329169461) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 136905641074869))))) (.fork (.fork (.fork (leaf 139104664461493) (leaf 139104664330421)) (.fork (leaf 134705544077493) (.fork (leaf 151125025727869210456785108) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))) (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (leaf 140204310192311) (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))))) (.fork (.fork (.fork (leaf 66528440393817) (leaf 66528440393785)) (.fork (leaf 66528440295513) (.fork (leaf 66528440164409) (leaf 66528306077785)))) (.fork (.fork (leaf 66528305946681) (.fork (leaf 66527500640313) (leaf 113643749955258445950943320))) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)))) (.fork (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 17114816699) (leaf 16846315755)))) (.fork (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 68727732084829) (.fork (leaf 68727732084797) (leaf 68727732019293)))) (.fork (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805)))))) (.fork (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180253)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351))))) (.fork (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985975) (leaf 141304358985967))) (.fork (leaf 141304358985951) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206))) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (.fork (leaf 154751987681179281534091488) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))) (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337))) (.fork (leaf 4276489) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4325659))) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4325663) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4309287) (leaf 4227369))))) (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4210987) (.fork (leaf 4309291) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4243763))) (.fork (leaf 4276531) (.fork (leaf 4325683) (leaf 4227381)))))) (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455)))) (.fork (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007))) (.fork (leaf 4260159) (.fork (leaf 4227393) (leaf 4292929))))) (.fork (.fork (.fork (leaf 4325697) (leaf 4227397)) (.fork (leaf 4243781) (.fork (leaf 4211015) (leaf 4260167)))) (.fork (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553))) (.fork (leaf 4309321) (.fork (leaf 4211019) (leaf 4292939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4292941) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4292943) (.fork (leaf 4309327) (leaf 4211027))) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4276565) (leaf 4211031)) (.fork (leaf 4260183) (.fork (leaf 4276567) (leaf 4325719)))) (.fork (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569))) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))))) (.fork (.fork (.fork (.fork (leaf 4260191) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))) (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837))) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))))) (.fork (.fork (.fork (.fork (leaf 4440453) (leaf 4473221)) (.fork (leaf 4407687) (.fork (leaf 4473223) (leaf 4424077)))) (.fork (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4424081))) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4407703))) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4407707)))) (.fork (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4538783) (leaf 4424105)))) (.fork (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))) (.fork (leaf 4555177) (.fork (leaf 4407723) (leaf 4489643))))) (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727)))) (.fork (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731))) (.fork (leaf 4473267) (.fork (leaf 4424117) (leaf 4440501)))))) (.fork (.fork (.fork (.fork (leaf 4473269) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424129)))) (.fork (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4522433))) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517))))) (.fork (.fork (.fork (leaf 4473285) (leaf 4407751)) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))) (.fork (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057))) (.fork (leaf 4538825) (.fork (leaf 4407755) (leaf 4489675))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4473299) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767))) (.fork (leaf 4456919) (.fork (leaf 4473303) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775)))) (.fork (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))))) (.fork (.fork (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235)))) (.fork (.fork (leaf 4440549) (.fork (leaf 4424169) (leaf 4473321))) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4407799)))) (.fork (.fork (leaf 4473335) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4440573) (leaf 4489725)))) (.fork (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4555263))) (.fork (leaf 4424193) (.fork (leaf 4489729) (leaf 9663807499))))) (.fork (.fork (.fork (leaf 9664815120) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 10201686040)))) (.fork (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 12214255627) (leaf 12214951990)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635))))) (.fork (.fork (.fork (leaf 13422911560) (leaf 13690830859)) (.fork (leaf 13691347020) (.fork (leaf 14228217940) (leaf 14362001419)))) (.fork (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187))) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667)))) (.fork (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 9663832080))) (.fork (leaf 9866182672) (.fork (leaf 83572547584016) (leaf 9663963152))))) (.fork (.fork (.fork (leaf 10939924496) (leaf 94567664025616)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 116557896908816) (leaf 117657408552976)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 123154966773776)) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))) (.fork (.fork (leaf 16308633616) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347)))) (.fork (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 14362001427))) (.fork (leaf 14362501206) (.fork (leaf 1794067) (leaf 1794195))))) (.fork (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))) (.fork (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 10200834072)))))) (.fork (.fork (.fork (.fork (leaf 10939990040) (leaf 94568200896536)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13422362659) (.fork (leaf 13423108168) (leaf 13690830883))) (.fork (leaf 13691543628) (.fork (leaf 14227767331) (leaf 14228414548))))) (.fork (.fork (.fork (leaf 14362001443) (leaf 14362632278)) (.fork (leaf 1794083) (.fork (leaf 1794211) (leaf 15033172003)))) (.fork (.fork (leaf 15033720928) (.fork (leaf 876579) (leaf 1925155))) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))))) (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 112161729380396))) (.fork (leaf 116559775957036) (.fork (leaf 117659287601196) (leaf 14698250284))))) (.fork (.fork (.fork (leaf 123156845821996) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478))) (.fork (leaf 109963377180726) (.fork (leaf 112162400469046) (leaf 116560447045686)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 15772074038) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13422362683))))) (.fork (.fork (.fork (leaf 13423304776) (leaf 13690830907)) (.fork (leaf 13691740236) (.fork (leaf 14227767355) (leaf 14228611156)))) (.fork (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))))) (.fork (.fork (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715)))) (.fork (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 13422362691))) (.fork (leaf 13423370312) (.fork (leaf 13690830915) (leaf 13691805772))))) (.fork (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925315) (leaf 942147)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 112163608428616) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))))) (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 117661435084876) (leaf 14698512460)))) (.fork (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))) (.fork (leaf 13691150412) (.fork (leaf 16309125196) (leaf 117661971955796)))))) (.fork (.fork (.fork (.fork (leaf 14698578004) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 14698594390) (leaf 123159664394326))) (.fork (leaf 15772336214) (.fork (leaf 14362239062) (leaf 16309207126))))) (.fork (.fork (.fork (leaf 15034179680) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16910e98875ec3ef60cbb0edd85f9c3f4e3e609ae4c5aec15f525c9865d85aec2f8e0c271d4848726137615269f64c2bc42de20a129b64c2004173a16d50b5085b743e123cc9862d8b32616161f4a9a64c21c43f621d629c64cde842ef528c98400857043b8216950f7c8758a6e9308a10b5c49d26199208489da4c2aac2fb12b498676859326693336105bd48d2611e208489ea4c26ec3d752d49910087f926a9317950f1a495262a0a0a129ca4c77243b65294984798574a629315530e858222c16160c8b05ed880243c7638309924c2e742aa616a30ac78314c7fa20bdb1424c2c2c3a15304985ce8f62416fa085305ed830ec1616098b0f6585b2c6b113d8993188acc46b1321310f84496262aa61d0b0f65828ec167621311a848acc4111238310644826942aa617db0fed820ec3e160c8b0b4582bac3ed60beb18588212419520aa90fb2826cc461315d304f1823ca5a130ca90fb24d42610020c8905ce85df416fa08530bed820ec18761f0b0b458262c15d60beb0b65854d4111215c118588a02613021f71042448026173a1f5b05ed82c8c4fe30b7d04294efc6173a155318f882c8c16fa1ec304298574c17b629f18585828ea63e315530fad8336c16160c8b051d87f6c2ba609e3042948bc613020cf10ed88212269e315530e858222c16160c8b0fad82f6c3c760b2313b8c214c12e615d295b8c2f2c66e315d304c5824ea7ae31f0b0b1d4b5c62ad615c49ab8c2004191209a505ce8554c2dba0c5b0b2d8256c16160c8b04c587d2c2ed60ceb04f587b6c17b615cb0f458314c42623fd10f848222461620849065487dc43eca09810b5985be410e21d629cd8c598c3cc61e7098d8c314c436308bd0b6e4fac6132208c89758c5f0c766136b185ce8554c3d9615cb05e582c2c1916098b0fad82f6c2cb6093b13e84c2c610021db10bd8826042f2a16a10a9a4ecc62a1a08a29598c554c3e960ccb0b6582c2c1916098b051d8336c187624309098c3224134a1e690534821224c6315530f6582f2c1616098b0fad82f6c1276243185918e0c610a60c5304f1880c6196615d29fe8c200412c208e104c049f4618a616dd045e8218c16460bc30ae94b74610c615d29ae8c572c4ba30c8b0b2d4e7463eca0ccb064587daa43a3179d043e8ad425da3080106308758413013ad184d2855a43e1a16e10f8482cd469a30acb0b4582faa71a309a50ab487c342dc208a30f848aa4419b527518b6e8598c18a52b51853e859ca66a316d9043c820e43fb12d518631876ca6aa3098b0aa5495462f3a0bd90afe85b6262a31d6d0414485463e1a16e119488a244166926518f8689e4274a30c5b0b6e4a9462f3a30510e9e859642db21dd90a8c85bf43fb20c789828c5e742aaa1f190e7a856f417b127919ba08db047b82339185258552c1616098b062d828ec2db6252094c8c5b7463230b0b062d486463a4a15d29f48ce8443fb52e9185f185b726d230c63062949a4615da3a918eda853d255230c8b06654ca46134a15690b7087c343fa13491852787f8c3e9d389198488332a51231deb1848c322c3c952091938885f6a7e230b0b05ed4bc4617b637118585831aa4e231f0b0f8d4ec46191608ab0fac4cc463ef63ee10edd827b46a231fa70ece494463b5216309c88c5e743dfa16fd0ef9484463a6a3e11866d8322c3bd536118b6e8750c19453a1186458336a54231f5f0ac8825ba44230a890ea9857ec2a8e17a7040b8c5841192159d0fd4854743fca27e1853987cca77c30aef0ac8876fa67c31e9104c8875ba7bc30a890e98875ec3ef60cbb0edd87bec3f4e39609f70c2a243aa61d7b0fbd832ec3b761efb0bf387e9c11921f330a8e8567271c309bb0bbd4a3862d4a1f329870c30042f3a09150e8a87d7c2bda1d9d1950853d266c316bb061348d862be61f329eb0c32ec3c8d2d6184dd8551a6ac309bb0bd3495862a3a1f329cb0c23242f52159c98b0c5e9c102e3e619100876725cc3179d0ea98310c3c860aef0b0f8316412321dc50f92822e418f20c87065d87a1a40c317a904644fe861376084697d0c5b646f4309bb0a8349e8615da0b4e9dd0c2004191209a504c082124194216690fe8496862f860cd50fcc85ae2634309a50b128761416092ea1844a875d26d430801064485f843fc20bd09950c8884184d22a18b2d8322c3c752ca18bf2888042d3a38a18bf3832ec3b4d30a18b5d8249a41430b9d0aa98742c464236c09390c2e742aa61ecb1ba088c86161617830fc18f8026a431d250b5c494866b023c209c90c7a9410d1292184008d0041911212186458222a7c4308010b30886026c431fb50ada498862e860ca29d10c5aec150d2a218bec826e264430c990fac488862d760ba69e10c2e742aa630210fc18af04470215d29810c2694173a15530b918228c2f063bc18ff98574a57830b9d0aa987e0c4c813dc1840083224134a30c104c0821442cc21fd11c20825a4109136c184d282e742aa61d0b044587a2c16160c8b04c587d6c3c76095b18a04c3061912176110208e1041091374184d282e742aa61ecb0ae582f2c16160c8b04c587d6c2cb6093b18a0cd6042ba61ff311c08228c4c8315c30b6e4e90619121fff05cf8212244833b810f6c4f1061512176904748232248833b8104a94e106134a1669052887f42408309a504b485444106137818be18228a4f0322010ace4ee062f3a1e830641874f2470309a50ff98550c1945358184d285fcc178608a294c0c5d843d2a0b3490c0c5d8413013e8185858326a5d030801056a877343a421d349540c74c411921d7b1e40c32ec3df52c818b6e8260412b6098b0f454a20616160bdb0429482063a8609749f80c2a0c3bb12f01840b888044e03177b0afd85e9c66031d310a988f4061512159d0ece85ea43c5208c89480c2c2c1035310184528232242030cbb045d4f8063eb617229700c26943d8a15850fb24e8063cb21d409500c23243ea21d409100c90043aa53c01851882ee43a71340194008260248030a0b0f0587cca5003088b06458572c1091) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x88b0f4582c2c1916098b0fad878ec12b631451b0848c56173a0a4b1e9282c2c3a863a509c8ac260411b216c104184845618521d309f0ac558413012e158400826042bc23a158e8582c2c3b1532158f6582122442b0b9d0aa987a8c13461d04920ac57c410913815976c85672502b0b790a824c05610020a5b0f2d8256c3e16168b04c5829ac2f561e8b04c082de415e2150492f2c5bc415e2081e94f2c5e743f5a1d9d0ace8bb646dcb08830b41874f275cb24250ad44ab962a1a1db69972c7b2c2b960b0b064587cac111638e58fac82004173a0a99191085b747732098093b2c7c2411120cf11a424cd96173a09031a124f59619120c5b0b2d82c2c19161f4b0ae58c19242cb098b1f32c256c2db92e6585ce8554c2f061f830f914a99610e216951142489963fca1e470ea3832ec3b7620d91432c7dec3a6130658424884c419e21f0897d2cb2143e1137a58628826024f4b0c8905ce8742c3d960c5b051d82124628a3ca50f258552c7a4a0c8b04c5877ac2db60b350e9a8228c654b0cbd0bbe85b72794b080106448ca4410621f910454826043d820ac1059a8d3443a1127258b4a82602764b0b9d0e818780c2db923258fc8821227a4b0a4b0aa582c2c13160a3b0b6d8cb12624b0c010bce827a42bd216d89b12ca7c413d5262584f582c2c3d952a258b2887f42644b21210f1d4889616160a4b04184b09667521eca9a12c2c0c2db924258f85830aa704b165104244a09619de16ef0bcb853dc10020c890aa98742c3d960a3b04c08bb44109231450ae987e4416862e690fe8487163ee21f089f62c24343a1a0bb69b62c2c2c3e160a3b046d8cb16628a0ca29162c26ec102d3cc58bf387cca598b1fad0ea74d31639f60c470b0483212518b0c010bce827a417d217f897a2c30042f3a1fff0a9e85c7c3bbe083f0f1f831042bba1fdd17fc8242c5889314584d28554c2fe63bc09722c2c2c167536458eec832ec3c0d3a458f9287f92548b1f7104c04c9162f620cf104244f1166f4215469622c2a245c0a38850f9289e14119221590ea3876ec3ef6313893c2c754c3df609fb05fd832ec2d7617bb0f2382bec148e0a170ff285f143e661e1315428582418b21e849542c56b457b132858bd882222450b0b351a6882222590b168b05654d2162de2087114904e21615121d530a98875ec3ef60cbb0edd87bec3d4e17e70ea387e9c11920bc50ff2832943e661ded0ece826742b5a1d1c9702c2294600a1fe50ee2833442a621d7b065d85c1c3d0e1fd91c02c316410f12805866a82602600b1d470edd87dec45b12ff985448e3e42dca0a0b110085f9c3fce0c17050b832ec2d761dbb0bdd875ec130e0ce7044382fec2a621d31117c83344119122f9861187a443fb20c59127cc208c18f138f985448754c18461f25062c8fee418920bc50ff28791c2a8e1d4705a38a8e4197609bb0edd85eec2e0e1e870f538541c3ace1f7b0433877642db21d310ec1824643c5209ad0fec8267418f209f30e8e4fee615122db90ff28791c3a8e0cbb0edd87bec3ef632d896dcc9ae419a215310ebd85dec197609bb0b8387a1c2a0e3350935cc2a24184608c9185c87bec57b20cbb04d68781c2ace28b98ec18776261730a89046487bec13f60cbb0b5d8781c15f60a470b6c8582417f20c849a9cc9a643ef525398e988cd2429e929398bd882c22627338d90e98484e63a3a099c9f1cc264429e92e399780832d44c7309bb0ae34e8e642b21530951cc791c3a8e0b47065d876ec2f761efb0fbd8219c6601303985448312419a215310fbd8fb843b763cd895ecc754c3df60bfb065d85eec3c8e1da7050b87f942b3a17c51f6cc78743e652ed98ea98254c3ca608730b7987cca65b308c9116cc33442a613cd98ea38b3662f8a1fe49a6cc322c49b31fdb04294e3663d22096e946cc5c643a7930d98bdd8799a41b30c010544822ec3df627598ea08324411912b59860082aec3f0e1d410fe085f042ff125598ff2832943e6529598b3185b7262b31ded0f994856615120cd10f9282324178a1fe49d2cc226c19160a1a992cc3224134a09690b348212268b30cbb0623491661002374904dc4a166173a15530bc187e0c16452f998b06824342b6927998b318253277330c19046c4ae664aa21d3c99ccc20043e1208891f6488a626b331eed04644966616f225489cccc84441945299985ec89544433309830e9e4fa66175a1655065a4da667d020bda934cc76ec3f4d3a9984528202410d132998af68cc42453334c904c04f266180217e7040b832ec13761d7b0f5d874c47e3316910ea04bc663b3a38a10f9949c6615061d3c9d8cc56745633091d04644cc6662c23fa106024f466197617e6968cc291c2c8e16bb04dd87f9c62c222010f76888425c331f2104c04d8662aa60bdb0bed88ea416161f0b0bd8828ec15d615d305a185e5250331553062982f6c2fb60b0b0f85828ec3a761db30ae94cfa62f0e1f87065d85aec3df617e704a38f1045a9131e986788f5a243d31f4b0f6d822242f620bb10eb14eba619120cdb0b6d8322c13160ccb0aa582224139208309474c2004414209809074c26ec2bf63c4097b4c22ec3d760cbb04dd8769c102e278091b4ca7c42ba53d698aa98574c1426163b0f858776a52d30c5304de85f6c3e16155a9734c99a41945366984c585b6a4cd335510b6d4e9a63ffe1f570b4682f5a44d30c891b588212258d30b351f088328a48d31f0b060d4e1a62f8616b89434c752c17b639b106294fea6134a1fff0f3887db43d8a1db295d4c8a842ba533a9858587d6a47530bdb061d82c2c13161ecb0b65886a2535326311598886a6426208889f54c2f6c3fb60b0b064587b2c4b120cdb1a8482c8a795308010ae087b041112389104184a2a6173a16bd065e8fca618a62f299f488328a6e530ceb05ed85e54189a0c529994c200419122151059a87f842bd61deb05f587c2c1916168b0fc58792c15960831044482724158208909e14c214c15fa0bdb05858756a70530b190f104a0a61802316104dd87aec3a82) (ReplayFast.packedGroup 6 0xc5317de8214a6dfb3c7d0ae949bf6134a15790bac4abf672fa0800997ec314c10a628fd0ae98d3f612e609e310d882c8a51fb0b9d0aa9832cc10c622f505914ddf62d5a09ad0a9f4edf63aa617e7048b8b33246fb3935048e8bda25afb27011ea48ef324afb15c104444e5f63b6208290ba08222242fb0b9d0aa98572c17960c8b04c58596c1276227d96e885b7278fb0b9d06298214c3cc6387d84f185b7250fb09a504928778c51023f8c97dec798c2fc616dc93dec2004173a0ae90b7487ba4132e0b770b17856bc453a0cc90b228a8f441793ebd8ef6859ca5d7b0c010ff289a74128e1d4704dd85aec3b761ebb0ffd87dec2a520a310ab888f32417b0c890aa982f142b9e09191f9687c9444da0bcf058582f6c10a61de30ae9858ec12761f0b04c5829ac1796379c931ec778c10a53a3d8f0385b62547b1553045982f146fba16b306298573c17b60b0b102e82f3c12321f251f964df76134a179d0ea989e7442ba0bcf1aae8dd7416161ecb1098883743eca0a250ff28791c18b20cbb0b8387a1c18ce17e70f998fcb4123217190fec874f461bb1fc3063c483763ed60c8b0fed89d726ebb0bdb13aec314c2b9e1fa3063182464180a1d710b974d5763aa6178719f4832ec194a3cc490aec817416160bdb15768314c736a1e0d0ae787e8c18c608af048c85cbc3dda16ad0eb88cc6240bb0c890f65831ac6f3b2cd5042449e76134a1d530ebc8573c3e6e1e91048c8fcb42d4a1f330bf3832ec3c0e0c870e9c876e42db1269d8ea98551c102e24cd0ff248a762c8a2bac9e4ec7ccc3d4a1fe49a4ec2a243c8e0b47065d85eec3df608671d8c4bc762aa615d3051d858ec12760b0b0f858262c3e960bdb053582f2c18a6085310988b3b27c3b09a50aa98ffb44262276d0585828ec2ba630ed0fb287dac11d60c8b0b4587f6c15b6246c9ff6c554c3d960bcb05858262c3eb60bdb049d89dc411452ded8aa987e8c19660ca3066d8573c19161dc5048c8332c180a15b104444abb6619a15529976c554c136616b31f944b3b6191221e90f848212459aa31e89876c554c3ae6177304298fa441145276d8644826942aa61f4b0bb587d6c17b61f090fb28228c10a60ca90f02825cc64592e6d8b3c821e42ffa08229d36c23ac3ec92a6d8fa58dca41111226d851287c947f1a0bce9a36cbeb41801246d8429825cc1145286d8aa987aac14763bf49fd6c7f6c18a52fad8a98874c411a23f189dd6ccea411452bad8ae78ceb61512179d0ea98771412323f2d055285a943e4a08c90f7d857ec17f60cbb04dd85eec3c0e178705c38599c142e25510fbc87ccc3a7a08e30ffc4fcb62f3a1fe519f48791c2a8e0cbb04dd8761c18ce15070b6c8954417b20c590e9e87de47c5b1dbd0ffc4b8b619120bdb11d482c2c176232149916c26942aa615d3051d858ec485b0b0b0f8585dac16d617250fb24ff3614961fd097e6c5e742a0e166714cc4ef36180215311f9a88f3611a21d409ee6c2a9419a21fe5135a854c2739b15530f6582f2c1616098b05ed824ec18a6085306318d332659b1f650429875cc2e492ccd8ef987cca699b15e30ae949336104a1f329c66c7714519b0919059c4c3363eb60bdb06518bd3619660c529ba6c7d6c1945274d840b8c56462c12b4d8a8c87502669b0a89045d87aec197609bb0f238c584529b09290ff24c5362aa61f2b0455832ac16160c8b0b45828ec19b6083b04518b13619460c530429825cc4061284d8ffd854a2609b09430fd1859ca7f1b15530635828ec3a0a1de30ae94ae3615121d530494830947db21e9c9ac6c26ec2bf5258d8b5287f92731b15190b6c4a6361512177b0afd8cb627d1b16a51746c77143fc9368d8be287cca4d1b250d1b864ea362aa61f550f1a827ac3bd60b0b0645828ec19b615d30ee18228a411b0c0105d0826843cf1370d84d28554c18a635750fed8328c7a1b0c8b04d987dac3ec9250d8644826943b4a16a906298d5d42fb61fdb065187c2c19160b430fc58792c112217d09a06c3004151215310e988234419a227589ffac26942f0a0a630f62827e277eb33f50ae94afd63cda1db299fac2694178635209efac56443a612df58fbd89a643b3925f58ee28573a73eb1f330b7687a7263eb1deb059a487d6173a094d0ec982a545d2126f5866d8d5d4191615e3126c48bd616fa16dc9e7ac200417b61fdb041d82c2c1916168b13da483d610021f5b066d85b6c16160c8b04c58742c3d961deb0aa588ed26aeb15530fad8336c16160c8b051d87f6c6d2215d29b3ac22843fa126758b0c877e274eb0b9d0e8587a2c1616098b04f587d6c12b61e350651832f42db920758ae988e0476a92fb5852c875026f6b0c59063c49ed63a161ecb0f2582fac476b09811f108c9643a6a0ca10fe84e6d6134a0b850ff18214a436b1691057a8cd243a6136b58eda82bd24d6b1d470edd87dea556b1fe30be64cad62f3a09b51a5a856f43a7934b58bce832d413fa09b4945ac20ec18a530b58a9f824b43a7d3f358548874c25e6b16bb04834dcd63f8216d8939ac2a2411761ebb065d826ec3af615fb0e9887a441191393585448754c3d762f6904dd878742bf6081718b08c564119132358400833847c293c35842982f6c161615ab06358a0d616f21d04981ac3224134a15530aa28202c3ec927d584008298416c2098099eac8c94130123d585ce8cd9411b23d25045187d6453ab0abd0fbe85b7243ab1ec70ae38771c197609bb0edd8319c2fce17a705f38a79259ab09a50478878942a0938d58f868757a51ab1ecb0ae582c2c19161f2b0b2d8cd9411b13b5584e185b7256ab0801064488104139209810578854224aab1e3b18a24e5563c0e15070e83832ec13761dbb0bf385e9c62c20be71c0a4c956173a1d7d0bcc4f1561496094b058585a2c147608eb18a287d9240ab0b9d0e858222c3d160b0b06458262c3e561f5b0f1d8256c11b231450b6e82af41945319584008316c12b60b0b04c58292c3d1608310e8882602452b080105ce88c5410621d1104c08a2563a16))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x30eb8b6e87b0c2ba53f6b85ce82cd43a6a17950bbe8a64419d5336b840082e74166a1d3514c087b042dba08310bbe885ae2a96366904514b9ae6a961761113582c2c3d9632591235489ae13d61f5b15768a60471e5246b85ce8554c18b625ab059a877ac17d60c8b0b458336c107608a304298314c12e60b7d1481496ae10020b9d145487b042dba08310f258552c1916098b0ef585b6c3a6a177d04514b2ae10020c8904d282e742aa615690b708dd2c41ea0ca304518d0ac7d960b0b0e85875ac18b60a3b13d2826042d12222b065e8db242dba1d350f61877ac2ba617251e86488ae100221510f908eb4268570b9d15e582cd43a6a0cbd0bbe8db24699622950585833ac2f292bcb84f5877ac17d60b0b064585a2c3a1627a50f2582b2c56aa08309f65c32242f160a4b0fa5827ac10620889059a827243cea08909a65c2004173a1d0b062d826042dba0af1065e8eb426e973ca9059a827ac3bd60b0b064589e943c9620409aa5c2e742aa63cf5107a8314c194608a30659822f45bc5264b84d282114170a0a4e9925c2f6c3fb63c4b85858322c18b60a3b066d8e22a509709c304514c12e2f3a1d5305218790c14f1378b8bcc87c124f170b9d051d878ec16160c8b0fad8596c6c21358b854485e741846151d0bd489a743fb22e6c9745c2e1410a5368b8b3c831e42b4216d09545c5e743aa615a305d182332591716dd0f618228a491731451c45c228c51170b9d0aa98770c40e93f0b8f4c85b725e17235311084dc2e12b21d3c9385cc42c2ba53b0b9dc082f6256171d530ee9877b442713d0b8ed4823225a170a8906148898a4a171d531c498a38446e5310b85a18328a42171d530fbd8fb843b760a731a884e82e3b8a0c4e9505c22ec3df62a009105c30042f3a1d7b0bbd832ec137608bb06338541c3bb20bd90e8c854643a7a15590ea04cfce3d7615070eec82f6414b22b4c92f9c2f6471921d3094f9c32b43a5a1f4e90f9c77143add3ef38fad8336c16160c8b0fed8314c10a61dc50f3785dbc69e70be31481493ce53221f5a9c79cb78c114528f384d282e742aa616a30f5187e4c10162f289db9c269410163575065148dce7b9a1fe511328751c11a21dbb19314a5ce3b4e21011f09485ce134e36730b5d82aea6ce71ea704d3832ec2d761d7b1139c27ec68193c7397808a8e45aa609bb0f5d8541c2c4e15270b338754c79a639330f9985a943fca0c01054485e743aa6303905e2823247dc21efb04fd8af643a620cbb0b5d876343cf60ca70ed38261c3b3a159d04f98dccc17da346d0af4877a418f13733860085e7415da0b910bc085f0410421fc1066682b8c5731393386008754c606631251f098767414e63c130ef687f943df60cbb0f3d875ec2a621d310fdc8dcd4172130338544827b43b3a1da70fd3832ec3b761efb0fbd854c43a620cd11f584d74e1802179d061185b94141622010ff38e24c2d7615e90ef4820f4130e0ce7127c4f34e41a631251f098ef343b3a1d7b1e408f04a41a71d530f9985a943fca1fc51f708c494779933538fea82ad246a709bb0a838c4925aa717e7050b832ec2f761d7b0ed382fec66013e5385ce82f6c3fb6265385858322c18b60cdb1129c328c11461d431daa4d14e3cfe0bad065f4e14e3a9e0bad0ba74c14e3de21f049029c2004134a1ec505318314c2f261f030a8187f8c2ef23ff50afc827042c313993846f82eb43abd3193914982e72432734930e9f4fa4e3bc608f10bc982c2415f20b049549c2e7478fa22938a818580c2db92c939c41855da6927377d05d687efa712717e7040b8285c197609bb0bdd875ec3d760bfb1a064ac4e3c0e31249989c200418e21df90aa6823043b292513840088ea43e122e2d0fd88a9127c271da70fd3832ec3b761efb0fbd8d03264271f950576823d278270a890ea9877b414e63dcd04644a04e184a3ebc9809c554c5bc61e63062982f6c16160a3b15f1c770c2ba533e38bbd8a63413221d3096f1c2e742aa63ae30ae9828ec3c760b0b064582f6c2cb622f504294eb8e173a15530f61825cc2dba2ba304294d38e646a0819046c4e38e3fd209809471c25b43b6530e384d28554c3d560a3b0ae982f0c3a4a09b895b1c3224134a21310fb2858942a4a1779042482ec42bf131638e8c874f242c71de304794f98e3b161f5b1758857824cc71553062d828ec6df932638fbd854c244c70a2916fa874c258c70c0105ec877643f823a009431c5e7418461d3d0ec18319c1976156693d1c26942f0a085295d1cfc4418b533a386448554c168a177896d1c298c3bf135a386448269416522d0894d1c2e742d962b3104c582df4187608529351c771412323f2c9551c2e742aa615e304b9855cc3a1e3d431d618226474460b0b067585c6c17361f5b0f6d8228c164608bd0b6e8758c14b61f0b0e9587e643dc236230b26831d43b2936238fff829d419d93a23860082e742f3a152b0b7585fac2c360c5b0fcc85b743dc20b3d0b3182754181e377d048785a345e02237d04dd859ec2b8e16670e9e857547d321d410604821842f222f9905064eb0e79860b0b055588b0e2fb2286c9e61c2e743ffe1d8b0f9585c6c17361f5b0f6d85d6411460b230af0822f42c6a0b0d15a48758a7a870b9d0fff87c947f060b0b0ec587cac2e360b9b0fad87b6c11460b23045e85b743ac60a5b0f85874ac10b217590af0858d4161a2b489fc1c2e7418b616dd0b318243c29ee33ad0ee287a443dda2ebc9ac1c2e742aa61f4b066585b2c16160c8b04c58316c19b60c3b1a7e8214a6507346d05bd8cc442d7615ed04c88a13271070801064485cc43e620b089f81c24342c1d2f0386358a40c3bc60b049d81c7d2c2d960b0b04c58a40c1876263c9a81c22ac11b125038ae287d92720732250ae94a40e173a1553062d828ec44f92e038ef1885f26c07080105ed830ec1616098b0a9585b2c47fa17989a01c2004173a14fd048285b7418b60a5b058587c2c3e961d2b0bcc82c843e1123fd859082a843e112dfd85ce828ec3c760b0b064582f6c2cb6) (ReplayFast.packedGroup 6 0x1e950b6e4f43e134a0b9d0aa98abdc2f061f83042e879743ea60cd30b918202c3eb608db066d82c2c3e160c8b0e858576c13b61deb0fed823e45fed3ff79dfb820025fef2ef7059a88fdc3a693bf7992c883d43d82083091fbc2004134a0cd50faa826042d2a1d630ec98314c170a0a12977bcff44159d36f78400878d41982391a957bc2694173a155319638202c554e23e7123b828ec3c760b0b064582d6c3eb61edb05ed8596c11462e770b6e8ed6c197a1543045e82e143b2609731d468966a5cef0b9d0aa987e7470ee177d05be8764c19661d631b6385d0a48ef3537151b4e1de134a17851fdb8c5247c413fb7840083224134a0b9d0aa985e1453762aed18a4897ec65da0b53065982c2c646a3575062987b2c2b560c6b045185f6c1076177d0fbe82df43e16168b0495821ac17d61e350660826042c321d211ffa8b68c2ef216710f82878941091353784008235413862d070451878d43eb60cc105858e46c2fd63620951bc2004173a15531e6b8b41c7d8e08a30fad8236c19b60b0b0f858322c3a360c5b0f8d87f6c2dba0cbd0aa1822f43c6a15d30ec985c843bc6382704c087d04129a167f04bf87cbc16de3aeb0ff74f35e2aa616c3188b8ff9c10020b9d0aa985b7418b60a5b0b2d8256c16161f0b06458262c13d6171b05ed8786c2b961feb0f458f88458ae0a350b90826043e822be30aa9832cc3d66154c962bc20042aa61e35066087c54130215b504908548457c60c890aa9822cc19663ea70ec98e6d43dc6249b0ffa820742fda084906648ca5c6d2f08b704bb859dc675a0cb6994bc2a34512e249718928de84531924979e4c8c25c6e2d28979df08b982612f091f0f7787c943b8a23729b8bc754c3e6616a506008edf43be60cbb0a8b875ec2d761d31055d8fc62622f080104d282e74402e16dd17f38316c74ea0b0b1fe88c8d47c4209eb12fd878d42f0a0cc1190d4805e2aa63fe78aa18af8a5fcf0b9d0b6e8316c16161edb05ed8ab9a47cf0b9d10a38959c4cce22e70b6e8316c161609eb0fad87b6c17b61d3504518ab9e670e1f551f5348b9e173a15531fb38b41c11461d35046d8336c11fa27069fb3c2e742aa6177d05be87b0c3a6a15d305f5832cc2d16083b0ec94959e14761e3b05858322c13d61f5b0b2d8d99e55d608a29333c2e742aa620670e9a827ac17d62d07058585a2c18b6083b1f1385b7240cf080105ce88e9c2daa177d16838fb1c4e4a0b3491d3c2004173a16dd062d8256c1616098b04f587a2c638d3ea784d28554c16a62aed05c28fe6a554f2827065187d6c11b60cdb058587c2c191617eb062d828ec2ab61deb0fed8931c7fa2174f1993c2e742aa63a270f1a87c542d2a0a950ada85b7472363e278f6182df42ba60c630ec94e89e10020b9d051a85c84130208c11a638598c1379382784e682632504f1d0b044582c2c19161f5b12aa8328a4f8f1e3b04ad8a22a578f08250b394cf1e13d61deb168382c2c19160c5b051d8336c511531c7859a85a5450093ec78e858a61c111536c785a187c543c6a3c5b16834cb1e171a25eb1f038b51c498d34c7846a85b72498f080104d282e7410160ca31ccc8b1a43eb60b0b0e858316c11aa16dd1ea3c7a5450092d4784d282e742aa6268704058a91c428f0b9d0aa1832f4117a0b3510cd8b41a548f16dd062d8596c16160c8b04f587d6c3db60bdb0f1d874d41146338705a98abb4170a1f551fcd4ce1e134a15530ae98b78c12e617850eb18764a530f0b0b064587d6c3c7621069743c322c3c762be29343c2e742aa62f070b1187b0c16fa177d0e9a827ac17d60b0b0b45828ec10763c9a9783cb41c11aa1d349383c7c2c191609db0fed8764c4f462c9a9683c27ac3bd60b0b0645828ec19b6210798a28228a7c0f295b12fd4b81e10021d43044a85c8c3c6a1ef50b90875d4580f174104c04d01e10021553046a878d4198209810a9082c84141a1573057e4efee3a621d7b05bd832ec2d7617c706138dad24bf7080104d282e742aa6080b18dd87e74629229bb05a98cbb455da0b0b055587aac3ad6161b0fcd8c5ec2efa0b7d042985f6c3fb6083b0f858322c2d160aeb066d82fac19461e3505a1833042f29317b840082e7411460cdb056d8322c2d161deb0fed823ac10a608fd05f1853f42fc61e350660826042a4223bb064485f643d72172504d48283247770c8904d287ffc3eca0a0d0f9485872537731f11c794c6ee173a15531dad8d36c16a630ed1e5d8aaee2dba2de31dd68316a79770b9d14548a2ec497708bd1c5dcc92c18a528bb84008554c194634f10fad8236c19b60adb191a82c2c3e160c8b0b458212c2a560aab0f5585fac2c360c5b0ab58306c2f361deb0fed823ac55261e35042985c8412e615730ef1826043f32174114ed8d76c2eea15b5060688b0c191217510b44857126bb70c890fff87f2411d929db8644826943ffe1f650bec8968479b60c0d0ada85dd43d9208ec9e6dc32242e5217509a6dc2e742aa615d3157682c2c18b629030b6e8314c7d2223809dadc2e7414761e3b05858322c3eb60bdb0b2d8c6c41945295b84d2855947e3621ea9f2dc770c11e52e5b864487ffc143a0849041485db42dea1d749e2dc2e742aa6177d0f61878d46c4a15d2982dc5b74632209ea9fcdc2e742aa6259b0b6e8296c2cb61f0b06458776c3c760a131e4d4966e173a1543045e8f5a43b25219b8aa9827ac17d60b0b0b45828ec107615d304b98764a793720310ec94b26e19661d629a4dcd4e42a61249b8bdf82cbc3b7e1d6f1d7585fba7e373fd10e858222c3d160b0b06458262c3eb61e3b04ad8e22a6a3709c30ee18d7aa72370801045187d6c16161d0b0b0d826042a42080c9d0dc207410912a1b8ad4821226437080105ce8554c3b160ceb0fad87b6c17b609e106518228c2e421e35065e85e5416861d630ec9825cc16fa35eb93c58574a4bd73ceb173582694108a21eb84e785b3c109e0c4f13258ebae3e4a26a29575c2e74166a32a50e9a4f3ae101609a49675c2004166a336b0f608889418b5)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1587043c5fc86109232590b2885f429e431d530aa38205c7939672184d282c94143a08f2ad90c558c51c56b21974582692964308a304798b9143eb56321848e830b286430b5104245f48612321dc50ffc5b48610921e2517005d4863e6617e7065d8ac4a8a431dc504775e48613761547040b8956292431dc5048c85fe2a2431f190ea0584863f4217d4a090c754c2a8e17a7040b87f9446c21e9cab10c75ec44160cbb06338ee02b44315f30e8e5a88614e60beca510c31441419722185ce828ec3c760b0b064587d6c2cb622f504515d0862f3a08bb05dd832ec2f7615e70f338db943ca570218b468bc02a0430c8d1efa580863bce534104418794abf8327d50fac5bf06191209a50f628b8042ac616050f12857e42ce20848a5e0c20042ec21d35059a82fd43d820bd0aee0ca5cc2b396dc18400832242e620cb105c48780416021e890ac496904a38171c199258214aa38309a505ce8554c2aee084519258314c10a658c13c608a68c53760b7d047e8278c55da0cb3045182c2c11b617eb0b0d87e6c3e161f8b05758306c818178c1ba808554ab1830be30af18ae3a9183084504d25c3066f421dd8a860da504134960c18f28874da818309a50aa987ffc2c3a17f504228d5d42b6a0c53164982e54156615690f8885dd2a683179d0b338779c3a7a1e530ede8594a9a830cbb06335d50616160bdb0ec9595062ad217d0a2a0c2c2c18b63b54aca0c770c4c5d69418442876942e0971418bce8ec2c7702167d04a95f906134a1d850a825b906134a1da50bd28b24aac8309a50ec28249410260b04ad20c2e742aa665012d40909044efe29baa120c2694108a0b850fc285e14649615532ac0832ccdb0215d30f618b41c11461f5b046d8336c16161f0b0645854ac2fd6161b0fcd8316c3ab61f1b04ed82e2c3ac608d50e9a8db1c13c215b537005b60614764d81858587d6c5095558185ce8554c3b260b7d047e8278c5a0e08a30f1a87d6c11b60b0b0f85828ec15d61f1b0ae982d0c3d661e4d0bca56a06134a0b9d0aa985b7418b6165b05858322c2f160a4b0675827ac2e361f5b05ed878ec1146376f04b29ac0443de5b010ec9825cc2ba60b430f5987934112217950be882fd43c695b01b9808554ad603155329809cc0619662be2a980c554c3b2609730ae982d0c3d661e4d1fb55d406571e0b53131f59406173a0ca30fad8336c16160c8b062d822ac2dba09a5197f97806108a1576b700c554c94020c6306498574c3d860afd05cc8794410194a0185ce87ffc3b2621f505be8278c2c3a17f4b600c771429ed4c019d75853dae8030b9d0aa98c53465fe2b8f0f3982d4c61da263f14548c92c10a60c5304b98778c117a1e630f5e8228c15ee2c69046d82b6c3e16168b0ab5858ac11d62dbf0e9b8aa8c134a1fff0eb48940a65ff0b9d0aa987e74534629bb05a98abb41616084b0f558586c3f362a7f13bfc2d0c19661eb3062985f6c3fb6083b0f858322c2d160aeb0f8d8336c17d61e4d045185e542efa1e34953fc2e743ffe0ca3046d8336c3e160c8b049582e2c3fb608530629823f416fa0be30a7e8298c7332161d1adf8b6fe2dc215769adfc28342ea231bf0f0c85d62637f09a504f08ed24710617a51c3449afe151209a505ce8754c79be17450fa2833142cae0c5f0ff28202c128e16bb05438cb7c567e1f9d1d1f4acfe2aa62b8f05a9898fc6c7e282706518931c7c420cdb12fd8322c2cc63fac9b1fc92ec1739263f955d82e72747f1553196f8c52453760b53157682c2c3d9639df04a182d0c19660a9f0629859bc10761f390b458564417d61eb7192c8f88459d6354a9cefc2e7419463b73066d8322c3fb60853047e8e6647c4225fa996fc269445bf08450f274f37e10020c8904d282e7469de17e10ff0820442b2e1d570feb820dc3c6e16010e808202c4f3e1f9d182f8328c11b60cdb0f858322c15d60c1b0ef587f6c533e0b9d0aa98a6ec10a60c530559823f418c60b751aa44c17e2aa6379f14dd832cc7175379f94cf826924f3f09a505ce8ea7c7d3e16dd062d82c2c3eb608a31bb78a67e170a08571d7585e5a7d3f09a510a38b1a463de28a89d4fc26945a3e3d25065187d6c19b60b0b06458586c17161fdb1d8f82594108a1f850be882782763f155315c78214c12e6157306064b47e134a0b9d1ef78a87c2dba0c5b05858292c3eb617d10451825946edd2a1f85ce832f42a8608bd04d28554c64963a8d0ec98314c12ca0b850be88966c14961dc30ab982c2c2c360c0c9ef7c2694173a21ef045e8c92c18a631ef842285a5a43df09a505ce85b7418b60b0b0ec587d6c1146376f042287e1413c134ef8600826942f3a3d0f048a874543fbe080b15b74ddbe55da2de293b7c959c4cce22e695b7c2004134a15531925896bc138608d516838fb1c11461d350f1a8f8843eb608db1a9b8dbdc19820b0b0f85826042fd6161b062d8756c1476155b0e9d82c84664e15b51a0382bf44bf617b50ae98324c10ca1db292d7c2694173a318f1c178e9d47c4215b71e978328c3eb608db066d82c2c3e160c8b0bf58316c1476155b0ef58cc9c2dba1e3512fd82254170a1f5f0ef782a345e893d2f84d28554c745e1dc315c782e143bde2f45054687d7c4f16262f85a18574a745f2d0704518dbdc3c6a1f5b0fda82c2c2fd615b49c17c2004173a0a35066a87d545c9e2d071f638228c13023fd11f1087d6c11b617410fa0823042b6e0b0b0f8587b2c2fd61d1b062d828ec16761fcb060d87c6c2f36155b04c685b74669e1d43045e87d7c129a2a1105468337c4f42253899a7c2694664e09bd12fd8a40c1926086304b28769410ca2e5b04794b93e100209a50ee187bd4671e09811f1085d042b6e2b8f05c2877bc7f362f45065182a3411b61f5f0f858306c3ae92b8f9dad8d36a671f15530e858222c504e0b0b06458fa9c531f1e3b0ae94c63e491e1dc3154782e7473321d3510a38c16a551f1f551263826947f36256705c28d36a491f080105ce8b41c7d8e08a3059a874d43eb60cd505858260418b6) (ReplayFast.packedGroup 6 0x17a7040b91ec43d3a1f330452829cc3fc96bf1840083224134a15530a838278cce420b93042483324f1e21f732f78825a43eca0bc9041885f444faa15210efa8794417320afcaf78c5cdc15121d533e788753c2d1a5a910ace8b54c3b4e1f33065d85f143df631010ff25f3c6134a08d50f9682bf43ac608990b629a6843df178f184d29d8442b4a17a50e929e9c43e5a1f8d0ea7820a4aee217370b4697702aee308010a88826043daa4a20adb8c322415120b9d0ea985fb4123a1f8f0b4b8253c3b8608a30fad82c2c3d960c5b059d85b7413c6761133908289410920cc9046487bec17f60cbb0bdd8791c142e2cd90f995e9c610021fff0eb182ab4bbc208d52a4882bf411420b98ae38cea648f616c718ab48542298e30c010bce87aec2a0e15c70b33874f414aa09830b5a85d543baa0afd0ea0822643e3215d8a7d8c2694124a0b04abd8c7c94190967b184b182e4a8f630a890ea9857ec2f4e081704648c5643d3963b185ce8554ccb62238106518574c117a7ae1051d596c63eb60cdb05858322c52061fdb05c95c6c6134a0b9d0ef182494160a0c6b058587d6c17b60ca3045e82e4a8d6308db2f50876cab56309a52a98825e42af21d6505b282e943cca54b10a7b5b2c62a560c6b0bcc85412a9631577164987d2c199616cb05858322c13160c6b066d830ece6620919359882bdc3e4a0c59135185b6444023d190f035acc6160a34033f205ccc6173a1f9d3198c2e742aa608530629822f4520609730e91554c62f3a56313b1888804db8217e7040b82cf4197609bb0f038599c3a7a2551048c853daec63663136e0558c69da209a4b318c2cf4d9a268311e759ff44181e168d0446874dc2c1e1d4306518336c19160ccb04d2855dc2ad22c930ec29c182d06309a537e8826ecbba20c0f04059ff46e8025e0104d25bf462bf617a7040b9154462c2159d0487879b4daa2160f0ea1826542c9a171b1b6287c6abba30c010bce87aec2a0e15c70b33874f4696a0a830f5a82f5418061d410b108576283a309a50abb9db448da24ed18ab29d942eda309a50e84825942e1146d18fa58332c15960b0b064585a2c18b60cdb05f590182f9a309a5042295542d9a31e0d0abb826942a1a0c0f0405821141802179d2da8826ec3d7615c70b33874f4150634b50f5a85c5417aa4a510ea085954121d5b518afd85e9c102e31610ace9b5442c1e170d3810874dadaa30a8934288754aeaa30bd50ea0555465152214716345154615121d530afd85e9c102e31610ace85bb43dda7050bf28c57543baa1d3d0f2a87502eca309a50bb28c51414762cc91649569462b3a15ed158c529462cc650510629549462cce1de725c85094615121d5306338599c197609bb0ed3857ec102e31610ace9a1462bda09ed3828c958411915051904889e62c0a3169904c0501462aa609d30feb82a3c50b22c25109855e46650a2764b3c8c7fa41032098104cc85b72d723168d1e3952e462f3a759130108254c3d6a09b50ffe829f43a794d918fa582c22eb2336e50bce55646173a0853062982f8c52b159918400879843ec20980b8c8d718416862826b0c8cbc44a1814191b74885d3c2e5a1fbeb748c24b4115a1f4ebb48c7f8c2f255691843882602cd2309a50ab48bb443e115a918b468a8e2d5230c010bce825643cb26291a890874f28523179d058c85c64bfc16c918f458bb4299231d0d0edb5d24676220cdaaa48c270c11aa0a0ca248c328c11460b433e505a24610020b9d0aa983054142a151f05ef8757c3c6a2d0704f5877ac17d60b0b064585a2c14760cdb041d8b132a62315730ae958c46c8221fe4a188cd62c3d397d1184d2875e479ea4bc104515d4462bc62ba8aa88c74a4119165118e9082c843e097911ac609c702b2230b4332505a446b1820852a488c5e742a0e166717e69738462c57e11840097f044faa16991c8a5d846114633a927d059846125a26f4a308c5f8c3b320afcad08c574c3bc60b92a508c2004173a0a150f0a82b7c2bde092d0ff18e6d46d3217ccaa08c2d0c3b656411ad108754a88230aa51ac587f943d3a4811b5108754ae0237ca10451540462aa615d3051d936044f155fe1a8b0874f2dfc31fd1160385f42efc3179d0ade831f417b147e186448554c2ba6163b049d87c2c13160c2b05e58a86afbc33e2115125778610020b9d1a718c8d42dba1f59046c8266471c559e185ce91d84bf8227d504cc82364103216dcbf70c32343a615ee18acd8f12c3b354ee19b4583002edc346e10e9f87cb43f7d46e18e968c2d2f5c33f1105c956b863de61f32b570d8304191228e904a882122c5c352a10aa950b86138608d50bfa573862cb23f00b670c57543a794ce185ce8554c2d461ea305c95138610020b9d0aa9828542c2a151f05ef830fc57c617f4bfb0c5e7443a216b50ede856f450255761944a82e72cec31e25058251d86100227d504c087fa411b14b618b288eb92e6c31fed259054d8611760bbb065d85eec3c0e15e7353053586191209a50aa987b2c14760b3b04248574c3c4a0c1d1f2d54586180215bb0e83875042ab21dd8b730c541c2cce4c60bb30c7f943c8e1547065d826ec18ce6c60b530c799cc8c14a61853d82182e4c30b2b0b358de2ac4c30c890f258572cfe415c61ba308554ad8c315072630c779cc8c1746184458ba1c7d8d64618bce8ee04e2821e530eec8200c3a797061a60082bdaa0c317970f4887c5a80c3366706515fe8619461d7512348236a9f430b9d0aa98316c14760b3b118485b72b7431d530ef68a38297430a630f3199282a74309a505ed87f6c16160c8b0f6587dac64b21f64aad0c31543a8165a184d287ffc3af2340d063b5a6862fd216d8a4d0c5dec2d0e15470518874e42f721fe4af50c7c2c3a756ea186448554cf94208a30fad82c2c3d960a3b059d82124ce4215d2a950c228c964223690fad5f2866a361552ae50c260c4e316ca18ea985e9c102e25610f4e59286537678c0a250c2d54196978a18611855ec3d0e08e70b688208c14f160a18f0e87a728143)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc5b051d8336c88730ca30ea182d0c61d5683984f5877ac17d60b0b064585a2c18b60a3b066d820ec10a64bd933ecc2e742aa60b7d04f1898bc3a454bd9b19885b72e7b30cd531ec54f66675a0c4eb1ecc2354590143d98aa98586c147615d3050e8770c181955d98ab6855d2cbb30cc919d651766d94208c8bcecc2004191209a50fff8220419020a8105f085f843fc208110fc48325c2b2e16570eab8575c17ae08370f1b96a643af20b650632879942f2e1f17067485914b1b27f59110097d64712558d98fab8e9a4922209bb0bbd8a634a0c21d30bfacddd64beb30a8d066b9c664b4b177599c499c6642f3a5a59066b8cf8c2b2209bb0e988541c2cce1d7b05bd8882c197616bb0f7d85f1c122e0c270eda9056411861f431285874f42a722550a0acc5e743aa60af50e7a827b4daa20bbd0f99874f42d4a3910ad2cc2e742aa667990f118750c16866f99058582f6c10a670590b6e8296c2cb61f0b06458786c3c76531106065c1662aa608d504f1820342ba63d710f0d5be66173a161b062d8d31c1019679985ce91a6413861dc32ccc9366416160c5b148185b7418a62ea1123485f6a9b331553040d82f6c5d420c5305598b78ab333281905ba8a40452057199865685a5aa3333bcd0a98833444e697e9985448754c3e66269d041282a94a75208c8a34cd41a43a457a998b768af1ab53309a533f48202c134a70990f16952643eae09ad0b4b87b5c108a7910aa4cc59142d2e73190f8b89afc44020c9d1c495c26686321645338c85a5a81330c6b053582c2c3e161f5b052d858ec71156719b98c87c5c963253191ae95ac66f9a27c18a58cc32b479bd7319a30c8ca42a6336ae938f4937a286334d190fab5f466ca8209a4ae8cc322c19b64490a68cd44643e2e169704d2855a48c3217d0ac8cc5e74bba209830f3e826d2a2333a693810826ec2c8a2fcd0b8c977429c3309bb110883124ead27ea8a30cc292c2a960b0b04c58316c147616db1c4558866168640890ae95f066f1827221380c5b06614961e4b0aa58f49416160c8b04c58316c3bd616db1b335c066173a4fe916838228c3a6a0cdb047e8d3629fd30b9d1fb385df4733167e98634833a43e2e17d105258552c1616098b062d828ec2db6248aaef4c270c11aa080ca6f4c2a3474d20cd717508225410367fa134f4c2c2c14763144b8f4c750c2f2e0cd70546856443a621d7b0fbd832ec3b7617e70fd38880465321d9cb574c2e74151a3a69066b933a416860ca30fad91504a0d14ce9be50941a4e02154e985258792c2a960b0b06458262c18b608ab0b6d88f52c1d30a910ea0503a6daa2159cbfb4c74d4166a08890f84857042d420980b3b4dfaa4119147698e9e8584c3e655b698400825d416ea1ec10f8854da62de25690b1b4c7d6c19b60b0b06458316c11565de0bab4c2a2443aa525104dd8551c2b4e17a718b08567412521e1d3188505a616423254bf34c56dc2d1a0b5eb734c5f6416a209b8bb34c32243d96082b04249e9a611e215a8ad34c26942aa60ba50eb99ba82a4d34c690ff282a243aa60c2504948bc6298d31d530f2382d1c197617bb0bf38219c3e661ded0ece5c1a6d5221dd8a834c2e743eb608db058587c2c2c360c5b060d8203411aa47a98b6e8750c5d415ba984d28759442622c25045154ea618021e9124d0828c42a3223ccb6d4c30042f3a15e705f3832ec3b760c670e838776417b271a9852c85964c52161a9847887c22835338d504db5faa64e9a1d52af54c53e416f16ea98bce87ffcce52171f04ef8777c107e1e3f0aee87f742e260b9d0fff8778cd6420b9335a492c84ce425e890bf699ec43cc60aad0b6e820d4bb12089904b793ca413760817110097e229e530c230a838759c51716729a1949f4a4d69216cead94c2a242bf61587046482a94c6530cd10b3c50ca6d69209cebe94c2a24173a1d53061194b242dca15e53d14833143bc60b9333909ad24bd121e630b6e855f4bb1208990b3799d24137615870573893e2f45309a525a49cb2410020c01064482a24134a0b9d0bce8754c3ffe0c230ef19ac8417264b21339097a24d31217ed042499ec43cc61cf9055685b743eca08d50abe9762464b216c90f6491844113209811e6d82d04101a15b5064a85dd412867ac90636821dc3ede674904dd85a1c2b0e17a7057385a7410461e7906188234411721d410e8c99b26177630d90e9e5eb2644020c4f040b826ecce9172c98fff8333aa5931fff30a49ad24199e0a8905ce8754c3bc60b93259099c84bd1217ed0f3185b742afa5d89044c9dd2418da1f6f0f4e8d584ce91774986279fe24ce93179d0a838599c62c616d8b5a4c2694969321313dc487d94c6930c8904d282e743bc66b2105c9822b4ce4208490b6282de43ac671b11fc687e74a2930af10bcc5852615121d530fff8308c2e8a1f45066285e7c12921fe50ef19ac843c8e154705a392c84197609bb0bdd85fb42af61e8704738541c10ce159d0f27832b4113e168d2e708208c9dc16049ab1082a4414617f8984dd97e268f620aa5134e53e26170e08470fbc87fe2cf1315510bcc51e2616820980bdc4c2e74b3226b898fac8fc2c10021f591dcc98142871316dd3ec4c5664bb1308010f8282bf42d421df0aac4c7b2cf6120b0b0ea18dd32b3131dc339b05a62610020c8927d88741415420aa90b66877c2bd13080105bc93ec43a0a0aa10ef859a263df615fb065d826ece1116a89840083224173a0a150b0a82fdc3b8608a30fad82c2c3d96161b0424828742fe9788984008322413e208a937f05c2263c0e15e70b33991828113154b118a8262c3d8616db04515dc2610025fc113ea8d9d410b17b0985ce87b2c2b960b0b064587d6c2cb62c8aa184c754c100e0c07065d85aec3c8e1da70ff387f944fc21e9cac84d6dc43f1e094f325082e743aa61f8f0b4b8253cbdc2324b2e308770c11461f5b046d8336c15b616db058587c2c1916168b04c587b2c2a5615ab0b0d8316c3ab60b3b0fe5821ac13b608ab04758552c674616dd35f8826ec2a8e) (ReplayFast.packedGroup 6 0xbeb05858322c2d160c5b066d820ec2dba27f104515a456173a613904f58994c3bd56115979a87e1a822b09a505ce8202c2c9e3fd104228742c3d160b0b04c587d6c17b6095b06518228c10a61d43117a5f056134a09790eb282d943cca164f2ef28ff4412c208e10e8585c2c3d160b0b0f858262c2f1609eb040d87d6c17b60c4b0f0d8256c2ea2650505ce82254146a16dd05ce8214c16fa4e44aef2dab94166a15eb05f587c2c2d160b4b060d85e6c13b60acb041d8222410020c533d7291b943a861e630b3185dd415821e70a372cd324e5c97ae58fff8213411d96ae5844a83254e5cb080105ce87ffcc27209eb05f582c2c2d161d0b0b0d87e6c18b60acb04c085b743e1216f10f9085874a92140e5840083224134a5265059885cc43e6208b1065882a5c2eee09f70bfb85c3c2d1e1d8f0f0082c043d1215890abb958c4d4ca1d3706749059412f21d6505d28799429ee16452a5850596134a6dc10ea18225419460cdb064587f6c108a08532c60911e2d4cb09a50ebc85b8483a15265bd7c9ffe4fc0a09a53a328202cda0a1736ba32c269419d248650ebb8ff44ec720b65336252196134a79a505b28c514ec720a3b0b1d878ec7fa20b0b0f858322c13d6081b0fad8786c2cb6080105ce8b81c2dba08d504e1878d42e460c950fda9b0142a425de8bcd2c59149f0a0b8d28d29b414139d51a5bf529b4143d2d41a58b7e87762fd4b4ea533628233add4b09070b6c53a961802179d33628553c109e16cf3d9285b942bca1e0b110085f9c3fce0817065d85aec13761e07064382d9c130e1ebb3c029dc94d80a0b410ea08313c814b0a59046899d243bb216fd0f3c5dc96180209210ea090114189d7b2585ce970943eb608db066d82c2c3e160c8b062d8756c1836179b0aad877acfc4a1e35044a832542dba6c0504e191844c24b0a4f1d758313afc4b080105ce8554c3ffe0a350b9082354d80a16dd0ba0823043a8609bd0bba82acc11da7c25866494f62b84b080104d282e742aa6449105d2831943cca5f852fe285c8411aa6c050fa085d0411824b44afe2c200419120b9d0f1a82254192a6c050a908748416426a453d2285b7418b60a5b0b2d8796c16161f0b064585a2c17b60a6b0f0d82a6c3bb615cb0bd582c6c10a60c530f4693914ac8a53d9174083324743566c584d282e742aa63fd104b0823843a16170b044587a2cec720b0b0f858322c131609790bc5827ac10361f5b06258786c3c76095b328282254146a16dd04e18748c16861e750fda8574cea7217f5050e85d42968b7e450ea182d0c2dba0c5b0b2d8796c16160c8b0b4587eac3db60bdb0f1d85eac10a60c530ae98758c3bc633a30f7c5f9163a461ef505fa99e629c8b1d230fda82032ac8b2de30ee18298c4b317a4584e199f6478516a4585ce858ec3c761f0b06458786c2cb616dd04e1977a43f6a1d22aa22c20b42dbd6445864491f843b861d230fad82c2c3d96082b150d5811612320bd8a022c5464152208b8afc2db61413496f858460877e29f0b09a533c2934143d2d6785b68285d3c139e08cf0aa78213c2d9e1f1504d28313ceb0a1e3536c2d48e43cca7b78bac2c2004134a17550b909b01411825b05062d8296c2cb61e5b058587c2c1916168b0fad82f6c3a561e3b0bd59a21444021fe7040b85aec13760b270b1387d548922158d0fa78799410a638930f7187c74193a082cb442c26942aa626bf04bc8799410a60c5333ec8258c18c6179905bc8574c4d46287d2cfc56c16134a0b9d218287994698e1d432e0250c16173a2aa70ea18d31ada0b09a52682cff44ec721e653202594163c6a0b9d046a85b743a864f790f7a8748aa20b0c0138d485e72820b42911d855f816134a080b116f950129c0b1efd05425d816137616870fb3859bc2f3a0c23048c82ce4198678050fde9f7e4120d7c058ea196442b80b166314b45b016100209e11d0a82602a80b1e4f3202cff44e9726a78bc02c308cefc20cc2b402c308c10f216790b2c8208ac00b15190548874e2fff309a537bc82d943cca5bf8bbfccf4643af557f985448754c2e8a1f450ff256fe6f6f26138b5fcc8f3414614bf98b4396ca43f8a1e910f9c50fe613761686befcc5aec3f0e7d20b6fcc7c24abf20888bafcc3164af6155f984008322417621fb11404567e63e4a0a4eb4fcd3be43e1149f9846482a946b1551f98544831243f8a6310bf7cc2004191216f1117853be610020c89044485ec454ca2808bd7cc2004134a1d793b1c8f884e9f2523935bc82cd43a6a0c95267cc3284130174f984d285d94628a0a3b049d82c2c13160a4b04f582f2c10621d3505888744477416f7999e3984e29ef30c890ea1882045d4217c90f885ede6d0720b9cadbcc5b0413796b79a6bc8c9643d9615cb05858322c13d61f5b0b2d901829af36c190fe85d5e63a6a08d518c7595e610c62be30e915e5e619120b9d0aa982cd411120a950f4a832f42d7a1d230ee18574c72923fa8ab3ccebac156d6679840082cd43a6a1ec114025a9e6173a1d0b044587a2c16160c8b04c587d6c17b61e3b04ad8214ccfb216dca23cc743c2c8a09a52d58855dc2d5a090f04229294280f36ab905ce5fee619120b9d0aa9986e4fa720b0b0fa585dac19d61f5b06518228c13861dc30b6e8596c12b60c8b04c58572c3c761e8b10988574c7fa208890f84826cc6b4630b10424586e6bd7241b9ae308550c504d5eb99fe894ce2dd730b9d3a5c9f4e416161f4b04f59f2e47fa26ab98b8587a2c3e16098b0f0d8256c9a717cb9840082224166a15c115365d2e6173a15530fce9dce4161609eb0fad82f6c18a60863045e85af43a460b350ee18e40c7fa177398e858ff44a6721deb05f58322c2d160cdb041d98cc2a6730801059a8f51c3a697d3985ce8586c18b64d39aef485b72ea730b9d0e8585c2c3d160b0b0f858262c10361e1b04ad9c8e2c273080105ce82cd43a6a0895064a9cf62ec73282705a18554c111657611f638322c3d86298eb91cd77a48f51523985ce8554c13d61deb168382c2c1916)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x981064585b046a05772d851d858ec3c760b0b0f858322c3c561f2b0e958222c2cb633653d9a5f4b6149669e92a745b4b63fa20c891c2082144925a336519728a3a440820848a496c20041912165b04ad8322c131615cb0f458212440820980ab16c316c2cb6095b05858322c13161f4b0ae587a2cdbf1622d9a6685e4a845b0be53e16c88042fce08172616c32ec13761ec72f86590b6151215fb0bd3969443b39682d857687e543b3a09b5131c85e9a805b1e1d048e99da2bf9b088d21289b334a79a09bb0ae39c7328f9b0aed0fca85d32b79b1d530b058302c3e6573cd970c85422a79b1ebb17b4826ec2bf6081736a88c5829b9b15530fad8336c16160c8b051d87f6cb42169cd8bce97284e39b0c010bce826d43d6a0855062a9bb36eaa21d3ca766c26d43d6a0a55367059b3619161f3aa366c237c3de24a10ad66c7b2c7fda0b0b15765cb36134a084506568cca2859b564d0baf5f336151215fb22ec5b3362bf617a7040b903a462c164cdb4a68280c134a094f1098879a43d9609cb0ee582f2c16161f0b0b458262c2f16081b0625826ac3c3616ab049d85f643e221d750aba82d0c14461e6d2270820342fda3cdb0f4e8e1a42f4e089938605a536134a094f1098879a43d960bcb05858262c3eb6093b24da5d9362fb21eb8ab26dbc34136e424d04a75e9362aa6161b0f0d82c2c3e161f5b0b1d9dc32849b09a537c68757c1016584ca626c2a243ffe17ed0b0e87a743a523598ac26c32b4d09b09a5042285c0cd121504d8bd8855b42c99404d8ea985e9c102e39f4b7c6c2694106a168d040582114971a1e2d045690e3411bd4b8dbec69a3d411be399321c6dd6348aa17d8db2c682b7c135a4d8d97809d6361376558d8ae397c32cb1b60f5051d824ec1616098b0fa582f2c831a39931e395063619124e8d04448c9143e114e8d8644826942aa61d8b0f1587cac12d6176b040d87d6c17b615e10f818228c736a0c5304298258c12e61e190ae989bf42c761f0b0e958216415721f650ae282f24abb15f0dac8c8bf32de1b7b752f7a91c32ee1b08a32ca08328ace1b0b6d0ed951c369dea083505ac9a43410360b0b0b0d828ec3cde15530ea9924441376081735da994362ba6450d845987cccb21b16a513515a4363cde77f505858762c3bc25a0d23068272c17961f0b04c58786c12765874a306c3224f81a0848ad06d2444137615fb0f838561c2f4e0ae734fa5f03615121d290b2892444cfea09bb0a8d857ec2a8e168b0464828ac3f8a1fe5051285a943e4a5f890af785fb4f4d177f58f658586ccfeb0c89054492444137615fb0f838561c2a8e17a705739a7d410921d290b28823243fea1fc50bf687f942d4a5f88b4fac2a2419920b110464855d4154a1e6d218857bd63c5a56f5277ac757c2dc2094eab7ac3224106a09ad1cc982b7cd1ea60f5051d858ec12760b0b0f858262c10361e1b05e5963d410921651040e87fd2b1eb0b112aec5a3d612da0c6333ba8e964149960f58aa98574c2bc61fed22708573412360c8b0b4d59dd61686096d04ba5edd6f36a1e6f18a282694ccea1e2d3b3a820d4135a3993056f8253c108a43b520da82c2c739a1f4b050187c243de215ef048c877143e4a0c590ff28f1143db176758eaf85c0cb2696675b93a8757ceb6a170320da8989412697275864490ed416160a4b040d87f441062165105888212413961f0b0f0d961d690ea687584dd9244290eb0a890aa98754c2bf61547040b9aed42ba608b305a187ccc12ea16a50f36966d43fc96bb58aa9879cc16a65f890bf691382876b09a50f65906d4170a3aeb0af75d6d6134a084504a7596d612321dc5276a5e6d6e5aa0c88acdadb284d36b1fc50464526d62aa60ca33544898bac36b7ea91108506d619126cd50644826942aa60a4b0b258252c16161f0b0b458586c14760c1b04758c514f16a08490588855d43f920b6d0fb28574c3ee644e0bc5ac3224134a15530b2890f643fea0b4304d4825d42b661f64b79ac200419121fd1041887444162233d4bd9adccd411b15b35acc887d64ea6a08d8b99ac2004173a08313f0896784ee1216c10fce87862ea6b08010f8482224154209c104c0564d6100209a505ce92f54182a0a150b0a82fdc2a3e15010f8082cd413d615eb05f582c2c3e16168b0ba5828ec3f160c1b0bcd82b2c107631452dea875e43aca1e6506448554c10a60c5304a787c24111267d50ae98578c3bc60bf10b4487c44f5ca1574b3eac554c16860ab304ba56f562aa649951ccc52f5610020b9d0fff9c65415d216e90f748765c16ee1f770fe7820bc2c5e0aaf0f57876bc10de165d0eae82694b0aa1f370ebc99154c9a94ed5862c87c943fca1e470aa3832ec13760c670a8388902e5ab0a3b049d82c2c13160a4b05e59b35610621fd105888e092a9ab37110fa559356134a080b27aa831a415ca09e51e208cfa413f61f8f0b5d82114148e4354a7aac2694df2a16e50af28880467d21fe70b5d8291ca8aa1f8f0ab490d56197208f932aa8bc7450fa0bcf062c90552caab155305a982d0c65da2ded140c8b1a47a4a16750418505562aa62f1d1f0e9e95410a61ee304b987a142ee238d0bd2ac32242fb623a90f85857245ae152558bce824644aa20bd90b6c874f418b21dbd27c455156ef2a09a4b22ac2694130a1de5282a56156134a0ce9202a82614a0ab0be5040595e5280ab09a5040599e54df2b09a52bca9de56108a1f8eabcac9ef43f1d67958b72857943c1622010bf387f9c102e0cbb0b5d826ec3c0e0c8705b38261c3d7678050ae7916561802179d2022902943a814995aca08b41ae32b1fff334a8223c173e7ff8bf4aca1243eb55e9584799ba562fda5f88a74ac2e7411aa24f3224859a56191209a50aa982d6481ca1ef704c48762411a60ad3358a875e4a9296c95841887f443a2237a4aa4ac26942c9e16e10ab4922542aca6914a44ac2004c27209eb0ef582fac16160c8b0b458742c3c960acb1948820c43e121d11170c5ac56134a7c15208a8202cd229631585ce827ac3bd6) (ReplayFast.packedGroup 6 0xcbb0b5d87bec2f8e1ffb06138585c11921db5332e826447c720a210612854a2d0071da712e482e9ae007168b045e8a2d2c00709a521fe8258411c267fd3afe8200489fa0980b3fec20042d02563129fe8743c2d5a765d048754ff62a1a445d348850ff6134a75fd04d28202ce8b94dfd85da960f2ebfb080b0a869a132cbfb0c3b13a8517f6117a0b22bcfec5ec43ada164cb4fec53f43f3149fd84d285d9442622c252abe507f610020c89051d858ec3c76093b058587c2c1916098b0fa5829ac17560bcb0584821c42f620c71170a8212416f20b21166a553f6161a6694b27ecff4489fb1d0b044587a2c16160c8b04c587d6c3c76095b2fbe5fdf618b26f7cafbec5434c3596f7d8f9282a129efb17070f4399672aefb150d19e39db728efb15910ab75edf6440277f904985adf6121a7639224887d6c19b60b0b064587b2c199608ab109896cd2aafb090d2248595f6121a7910a2bec755410fa0af4acbed4ef46425697d84dd9b7b292fb1e453b305c5f6132230e0a8bec7e5494fa08bb0f5d82eec197609bb0bdd87b1c104e1fc70f338cad43b6a3212a53ec300418461d411a36823443af6177b065d826ec3d0e08e70ae3859e4696a0822ac3ec5e743aa6163d06218590c131e08bf0b3f8c84c175a1f9505768209c184e0cbb0b5d822ec16f609c724f6832d2a77b0c2731dec88843b3943bd865d876ec11761f7b1a36536f615da0bad0fca87d3443923160bcdec30042f3a1d53345e8cf8c3e6609bb04f687aec2a0e16670ea08d1b411a20a590ebd82dec197616bb0b8387a1c2f8e0c273c5e87f6410f20ce50eec97384433154bd843888ea4a27a653cbc5ec5644118636b4b45ec5a941802179d19f1826ec3d7616670ea08d1b411a20a590ebd82dec197616bb0b8387a1c150e08790f3c87f643f8649110ac8874f43dca1f430e8c822e2ca7b0b9d06298598c18c616dd16f18a6a2e27b16dd289ec316c2cb60b0b064587d2c2b9621a8a71ec5e743aa615911dfd87d0c11861d3d0f99857cc3f861e78a91ed08f4b07a7c3ca11ec2ed4f87b150d3dee96ea4678e1d350f7a82fd4ff71443d99f1826ec9e51583d8586964d2d07b15910561520f615121d9d14148769c3f4e0cbb0edd87bec3ef677dd8a98874c43ea23eb0a3eec7914a7b97bdd8400854348da233c712be82cd2a7bb33e304dd90f763d7615070b338ec2c770275dda88287762abbb1f4b04f59f2e28bbb179d0ea98568c2f461eef19f1947761376164504239f482fdbb179d0b4882c6460a22b98bb6ec543419aa1d34b36ec54343a4546dd840083224164640510fad8336c16160c8b0e8587b2c19967f5cb66ec2004191209a50bb28c51414761e3b049d82c2c1916098b0fa58222c17967f5d84449b9743e116f5da4d093d76137615072baec599ca4a9675d86689a6d28ebb080106449e57418a60bdb061d88ea41616098b043885ec43a161ecb0b65826041092213110e25e57610020c8906318598c5bc6357118a48a6a44c623049372ec21c49cbb17b114045d97688ba150d3f765997615121d5304ce824743c3a1db5046487ccc7c720c2510e887552b8bb7ef90f845b1762bc634f2a62ed0fe43a71745da22e8214c2a1a6b18a22ec54346495785d8a869e762b0bb155329ce958b418a63c7d05318574c4cc61e3b049d82c2c1916098b0fa58222c17966df8adcec2ed4161a79d9334a5ce7697420c52a9cec269417b60c3b171682c2c13160a690e8585b2c4a25659d8fec821e28b3b0c8904d28554c17b617db0fed830ec16161f0b06458262c3d9615ab0635874ec3ed616cb1098932742ba609250ef187d942d8a0849047882c24d93b5ea9058253276191209a5053187b1416861db305b69b482d13b0bc70bdd82c1ae13b090d066b5427610020c8904d28554c16a61ec5170087894109216710eb6820a45b4628190b608550c2c31531d84d28554c1476219127d05747642625790b68ec2a243aa615fb0bd38f10418da0a6d054e56476173a155305ed87f6ca23b0b0b06458316c14760cdb221c8228a9c3b621d1f098d1b4c9da210aa30ecc92cfdd97a1d9c4988802b43b0c010bce826d4fca21eb4a90ec7dd43b39621d9a368ca0c5a163310ae0ec2694108a16cea60ec7c946f69741d84d285e743aa61d79237682bbc2cee0c4305218790c3a66159106749fb843af60b7b065d85aec3d0e0a870f9c8579411ca1fc51ef0859e2a7db20a119c889c84d3d97ded84c885a4454016ded860087aec2a0e15c70eec87ad4136a1fa12ad05a7b65da2496ca4f6c3004436a153130f6c76843a8141ed84569fbb618a60c630b31992829ddb0bdb11d495bb616161d0b176851bb615121d532676831b414da7ced2bd685a7417ca4e6cbe76c5f943bca4e6d054e533b6e4da1de534368f102c9db15ed0ece513b6614209c6bc76c7b2c2b960bcb05858322c13161f5b0b2d824ec71155f6d862d828ec51154f6d84d28202c3f0a7b6d192c96ab2f6db1ecb0ae582f2c16160c8b04c587cac3eb6088b0b2d824ec628a08a3065182e7451aa29d52fe0565b6111a726cb4b6c7de4fa41496d864487f44708208510424924b4408231931474539b6eb1a17a6bb36c26ec2a8e15a70bd388844c36a159d2536c7874a3f1726da9e69f1b41376426d8ae391ab2f8db08172c36571b6cd921d40b636cc36417754c6d865a87b1c2b8e0cbb04dd85f9cb0db220136665a1b63df64c2d0afd5c1b6149633913036c2c2c18b63192bfd6c7e843bb15fad8ea9828bc2d5e0a6f3a9055eb615121d530636829b42d5e1cff0b7f87afc3d3a088d0ed385e9c197609bb045d8319ccb5955ad8fea832d2cb5b15c734e6516b62b9625d118c9566b6100209811d0a87782e35b17710ad4546b6bd5a3c40b0d6ca22c7d8d41ad8b288314452415ead8f7d857ec197609bb0f6387aec8d5b166734e65eab62b0608b4ad56c2004173a7d2d3696820c43fa2772d0b2883144925a336528568270c511616dd102a8336c13020c8b04558ee62a15b080104518fb1c19b6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc6d05368775c2d5e09df04ce8769c877a1fa6a059d23042aee164f0f4b8543469dd773397a2877baae670c0104d0854c28e671d311c648c492b667785d3a199874c166215f704d28202c134a65330ebb92b8c12f21d653da9594ce3aee09a504b08ff442e16088b0f4598c8c3e160c8b04c5825e43aca4a32a719c25847fa2170b044587a2c3e160c8b04c5928ce18961e1b0ff58256c2b6a0c8905ce85434e9725f92ba19c300415120a410b2083044142216110f0882d242e920a370a9b824c43af60b7b065d85aec3d0e0c670bf382a1c184e1f970bce8754c9ba61f3338e9874f42d4a1659043c5374e13da08c3057a5574e2f3a71d30e9e8596410f20a79067290692e3a71f430e8c85ce2c3a70c010544826942f3a66e304bc8759416ca6153048a874542fee1d1f0b8f8277c107e1e3f1508874c44a721d7b0af682bb419760cdf0f7d8201c2fce08c936a8874a4154a0cd1043485dc42a9e7b530470825847fa229212d098742af6a70801064482e742a1a74b92aee82c2c109617eb0b0d8316c2b6a16dd375c90b8411aa1ea90e9a85d4417d61f2117d25454e7d1a1f32b0a9c30042f3a7a5304f4857a4145e16af0eee820f490c633e2bd29c5e743aa670132bc98310c148616430f2182ccc3dba3be1057792fe4137608c70e9882dec2d760a87061385ce415ea1cf50a8c82bb43aa95f938b6e9bae485c21ea90ba855e4e8f2645dd35c951e4e18020a8929c98754ad7273893110091f74e32553938ba287d14198a16330b37856443a621d7b05bd832ec2d7608bb0f438239c150e6812b8c9c3004151229732e818e24c42e633e304dd87aec2a0e08c70b338d1b49c3a1d7b05bd832ec2d761efb0b8387a1c2f8e1ffb061385d9c3b6a61132a8982674be26169104c88750411926903052c82a949ef95f13860085e743aa60c230a7a82bd410fa1d3d0561859643ba64d130ea09828c11a216ad27be82a943a394d1384aa9c40c10d955138ea9827b42bda0aed36a887ccc2d4a4a130b489e84ac2271d530ac89c84c13da15ed05769b5443e6616a525099e84e2c8a2a50ad09c2c2c2f624d90a509d5c0c10d97213860082a243aa614f504ce82bd411861f330a8e823243f8a1529051087534e9456813b4029801447997013860082a242f3a1d530636829b42cda17330e7f85bfc3ede15910e98875ec16f6177b0fbd832ec2d7609bb0edd822ec2e0e1e8706338309c2a0e1fa7057a826743e8616e505f2874f454a2220b12a8859643a8216fd051c8234414f166e3b97185c3c3b3e09a5040592b8ed7465aa2b971c32242aa644e30aa287514168a1ef704699538ae9c7476311005538e2c9e422304d25138e92c60bf305f28282c3c164d632071827dcd74540e3860085e74fac6436323b1824543a2a17f734b151d8e151217e7050b8f264197617bb0ebd82fecefb94363aeb19ae8afac717af2fd65758e2d1e1d8f11005358eb946745d0abb5558e184614f5341e823d2f2c717191f1682f62d2c7150d15b75258eab4673a32731827dc134a080b31918ff443c9d4e63ad31820fc3c7e717d19888a8443a615a638bce9b18c2c7a5ea30ece82bb48f46167ebe31c262c13863e64b631c30042f3a6fa304f4857a414de1ddd041e9f1b490c709bb0a838759c1846312504ec879143b056fa3add197a8c3b3a0aed04bf91e8e134a080b3b2e56e8ea79a4e1cb5d1c269410166d22b9d1df88cee4553a38fe2874e2c747080105ce85434678e577d30dc98f643a6955a384d28202cf54649a338d19d1742a9d49a3bf1190a8ae34761a33a2e8213ac3475ea30ece82bb4cd455ea38ed387e9c19761dbb0fbd9940acd47745d3b2e85d3af547745d0f2756a8e2a1a6aa3a22e9408c631d72a3943182f62a54779d905868335a854716970abb9728e2a1a445d19e39d5e2e94709910e98875ec16f60cbb0b5d85f1c3e8e0c270eda9fc8ac147179d22be853d2fe47179d0af6826448afa3e38bb91de174134a164f0405855dcda455b238aa98314c10a6559106319d442c647752305ce87a2c62922164b691c5434ecba25faba91c2e743a161e8b05858262c3eb60bdb04ad8214c18a628fd045e8d3c2fc470c8904d28554cb58615450ea282d1414ae1ef70fe78547c3f3e165f046987c7c8447080b05ce85434bb865fc305858742c18b650230b6e94ce451520beb38018b1a2a0470b9d0fce82354c62a1d34afe1c20043f5609eb0fad87b6c17b60b350e9a9db7411460c5314548a3243dea0bf5203c82602bb870b9d0f708258411c23fd10e8585c2c11165b9d058587c2c1916176b0fad82f6c7cc60c4b0ff58c0d419460c531e6d856d4117a4078ad61db30c3eee082f0557876bc3f5e086f3e61c2694101627bcb661c2e742aa65d4305ae85d743fae0a8f042e879743ea60cd30f9f9830e134a080b20288a1643eb608db066d82c2c3e160c8b0e858576c13b60ccb0fed8ff4410a6339906295f50efd2a1722aea1d550c2c6e79d90a8687d5aaa870b9d3121823742b1e0cbf34a1c2004191209a504059338464920bdb061d88ea41616098b0e8587b2c2d9621310f849fbe42efe16ad372e879fac48709a50b899800c3abe0c0f044f82cfc117e0abf0a978283c16be080b27c1824fcbf06153f2021c24347ca67eecafc1c5ab4cafa1d3ea7c1dca0c171a16ad0576874fcad060c0114b98e24c67c6099d04dd85fb43d7616670ea08d1b411a21d7b065d87a1cdd060bef0f788e6d43fc60bdb05858746c19361e8d05e65ba0e3e4a1d59271e93df2ad07169104aa894e43a621d7b065d85f1c3b697283ae81821b4e2060b1d04f6857b4be0616910e98875ec16f6177b065d85aec137617c706338309c2a0e1db50b229fb72be075703065d875ec8efa1d30ab81c300415121d53045d87bec100e17e734818750411921f330ff88e482ba071f270453832ec1376177b3281c54c43a6279038b4882644d2070c01150582a22e2070c0105448754c52e6389319f1826741376091d0f0e87aec118e1f331a36875ec16f6) (ReplayFast.packedGroup 6 0x8a90ee88592c3c96094b0aa587c2c1916168b04c5855ac3fb608eb0b6d8314c10a635a3147e857128a371d0d20555e46e100209a53f0d856dc2ad2661b0405832e4a8357e1b84d29d7ac2ad2661b040594cace835661b84008316c2cb6095b289e82c2c1916098b052587d2c2b961e8b0f849e06c1301741b84009506ec64609812cb59206af0370c890fb899eac1091481b844487c243ee20af12c2e979accfd60b0b05258752ccf561e70b3f5c3224134a15530f65875ac109215c933d58792c12960c8b0b4587f6c11d632ccbaf5c2004134a0b9d0aa98202cc64609810490965acb5d621310f658572c17960b0b06458262c3eb60bdb0b2d824ec65f95aeb8600822243e1217710b7887dc415e21fb7055b88df43e4a1d41064482c6418b2576b062d8596c16160c8b05ed8572c10a608490f7185ec43d0a2d190bdb55dae173a179d2f3585edc8aa209bb0a838591c2cce1ed90f429b32c3dfa1ee30edb8a18c10a64dfd059e8faa42db9596b8fa585b2c53460b0b04c5830ec18a635831481579ae173a666b0b658a68c131665fcb335c3224173a08890f8485ec43ee208490f6582c2c17b62869042985b7416fa2630ba35ddeac2b6e446ab235df1b47d89446ba03585edcd9ba506b285598e8c3b6d506ba855948f43b6d406ba2a887d8c137616670ef389102ef5709a50ab492eaacf5708010644827243b622e190ee852eae1802179d20d5824542a2a1d0d205582c2c3a161ecb051d8c514d1561f5f3e36826ec2b8e7aad05af89944d55541aba995942ac3a1a40ab05858742c3d960a3b18a29a2ace5566aab965591b44d3f172ab8bce824fc84a27c6d1dc0826ec3bce1e5304a985d8c3a7a08033615824642add68ab8aa99bcd4e15762191e92542ae15124e192ac6502ae10020c89052587d2c10621fd1044487c2413920ac10f90822a452414b2b8bb182d8c8ed1532b8e868794467221fd0be95c30042f3a09150a8a832d416bd552b860085e7413d215e90ef482fa42eee0c2f0420820f4116e084f2159826941016662b2315558aec6462ed0b315c2f145e15462ba91585e1c67d20cbb055285a94f141522b8ffc8a3143f4615b127768314ad85739550f6c530ae3da2414b3fe59e0ac2a5d442b9a4e87f92f057702104dd8541c2c8a3124b815d40842b220b7b1d10874e2ff970c010bce91f2c122a15152be5df9a45c720b5ea3e5c5914a9957bcbb2a58de02b7977ecb05a75af2e134a0b430f6296c82a7976b8905ce58f2e1802179d3810826ec3d7615070ae38599cd99645cb84da87ad4e39616210f3e9bb32e3970c012565827643f421d40bf65d55f4121a3e530fad9ac8418a60b0b330551b2e736a1fe330c856b2e100208c1170a52b2e2f3a6ccb04da87ad413b21e552e65c300c3a796ccbae5085e729997159d0b768fb62a997614b3265c55bc899733ad0ee2824643d226f5ca465c7d6c19b60b0b06458316c115638e4afa5d852c3e3d6f4bb0a587cfa9e9716bd0bba5dd2e15da483caba5c2004198217410bba5ed2e3d7609bb30da888442d4a334ca9a5c2694173a15530bc187e0c13a60a7f05678202c8db9654b8fad8336c16160c8b0e858316c115659911c725852e2d1a4d8ca0a5c2e742aa61fff041a9e22c154616a30f69858dc126e158f05c7831bc12be163f057f85ffc2bfe0ce93625d512c134a08450f675512e10027f8b05f98314c17b6083b058585a2c3a160beb36c59ae2aff1709a504058314c17b6083b058585a2c3a160beb3ec59762ad717150d3b6e82cd4130215c111d487b3afb1769430f675762e9b166d8b992487b3a9b1708010a869db74166a0981064a97a2c177d698b854487f94571a08c9048e821a283171f092a6a82c12bd170a8d2dd15ba2e15960888a745c200417b60b0b0a95831ac2c8a09190ee29322c44023f2d0f928787c442a5c8b85829b22e15421798a645c5f9c102e0cbb04dd8781caeb9788b84d282e742aa6710b0bc187e0c3fae0a8f042e879743ea60cd33c858759416ca1e650a8682b3cea1608010e9187d6c19b60b0b06458742c19961deb3fb45d42e7fa21d0b058587d6ccdb9790b84d29242c108a0acea485d830c159d710b8fff947cc17ae088f05cf9a02c134a080b2e055d82e5bc62630ab05c7ffc8a41660b8bf18778c52057a0b860085e742e320b192e365c82e18020b19048c8750411a24f7cae05c2694e592084525715d02e1376540b8f5d9902e2a0e16672af95e02e2a1a33c73fb95a02e134a09790eb282d943cca6ff2a005c2a243ed20b6904645bfced7e60bb50fff975cc199d67f38600823443f72398d0ea05afce3ffe09bf2c1e82c349be563f3843c830e42db17df38bbd857ec102e7e98a6f9c7ffccd8a0cceaaf9c7764a20a0bd8a2f9c22cc2ba579f3854487aec4e6a09bb06248a632a3e70ce936b987834151a79d9334a959cc3ebe17bf0b0782cbc153e1dbf0f5f8327c15ae47730b728579417ca1e0b110085f9c3fce0817065d85aec13761e07064382d9c130e1ebb0eb7903cef00a4594bfb9c2004173a1d35059a98e8c11aa15c1389e51dce134a080b39b992b8c130a3d0eb9b9c269412f21d650f3282d3cbae74e333da95b5ce8ce656732951953f43ebe17bf059782a7c3b7e1ebf056b8591482e561738f928e01282e71d6f3739887cc9eb96e738bbd8a63467c21d30ab39c325ca9fa1e0ea339c2694176a5b3304c287994f0ba7c733139c21143aed4273b08a82f62f8e732df2fd9571ce2f3a08bb055d82eec197616bb0bdd8781c2f0e0a470f339fecc3a7a0959270287762ff6779630bce57ece2f3a1d5339d9874cc146e1edd05ee85c4c134a0b8528d98587ae76709a50bce8754cc3661e3d049e824cc2a6e09dd0bee9a6cc121609cf0ec28c25ad36709a505c28247ca3670c59221e586ce134a74b305058782ccd66175704ef82e14ee6566b3860082a243aa66cb30f99972cc18220a113dbe58ace3f0a09a4a159c2694108a084eae59df58c8ec56cb384d282114119d74b385448754c8166)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x44910fad82b6c1616168b0eb5823acb7960a4f0f929669c3eca0c4f2488826ec2bf61547134e87f943ce61fc52a8885c92b34f0ac50ff28551c1376491106275869e191209a50aa987d943c4a09253b53c21242ba60b6d2a0851a9ebbf62ed0bd53c26942b6e08b70b9b8202cc54d52a7b28882002c54f09a504229a29cc6463fd10edb82234176e7ecb055b87c944d460cb6b453c269412f2157905d283194196e6ac71fe8876dc111a491105db826ec2a8e15a70bd38205ca24e1f4b066585b2c988e0b0b06458262c156e0a3b066d830ec3e4a0853062989a74cfb21e7314815449eacf215530ea998f1c16161ecb0ad5831ac14760b3b3c138314c2fb61f0b0e9d9509c2ba608b305a1876cc3e661e6d0f4e929b4f99954278f398778c3b865e94bc13c554cff8e0a630f318574c60261e73374a93e82ff8f0c890aa98da5c16f21dc5135183324b74208492090823c411662f032b208574ac78f0c890ea582f6c10a60c530bf18778c42fa69c704789e71e109259c786648da5ad38f08010aa982c243e820981059099b1c2ba62dfd20fe8da5c19921e70b363c2e7410c60a63180a85b72d58f1d0b044582c2c19161f5b05ed878ec998e6cc7adce975ca998f1db7044682edc928e1552a263c26942aa678470ebc8759416ca0c650f3285adc3a6e15b7045b85cdc3cee0a77065b9b91c3a16088b0f4582c2c1916098b0ea587d2c13d60b9b0fad82f6c2a761e3b04ad9851c3b6e088d05db9251ed4f20c530ea1995e2c28f0b9d26fe874d4f2f234c6b723d59e49c8f080106449311c11121f090578823c413021db1042487b2c16160bdb04298314c2fc62e02a623c5b2c13160c3b04299256c18a57847840083224f70e17310f9885e24151e158f0abb958c483a20c0f3b688223419965d190b075ee1e134a0b9d0aa99061ce50e16a30f51879dc3d9e156904059561cea821d0aaac3d461c197e088d05df94bec3c960c8b0fed8764aa30f09a504229c7ea830f09a505ce8554c2f061f83053b82b3c2e4615690fad82c2c3a160845317d5ca1e134a5d0704b2923042e6e164f2efd8cf1cdff574878e8587a2c1616098b04f587d6c12b64060a443c2004180208990f2c856e43a821d5123c45bc1e2a5e088d05975dc1e2aa67639218382c2c14961f5b379a8328c1796558905a18cdc2860f1ecb051d9a2aaba0f0b9d340385adc2e6e520719e39241c3d163ec720dc9f18a920f09a53903876dc111a0bb70405965acfd96324b0f8482adc10a61771062c87b8ce2b64a078ee2832dae40f53393c055481e134a1765109896ea43d9615cb05e582c2c1916098b0fad8596c1276288ab403c2694b3f6164f2efd8cf1cdff617652ffdde3b464b16ffb8aa99afec3a9e088d05a79e6d4a5f6314538555afee173a6679299c874d4106208d514c88292abbf71d0b044587a2c7d8e0b0b06458262c3eb627c6acfdc26942ad270fb247d5c7ee100276fb0f258322c3bd60b353b6e8f2a4130176fb8400820c43fa26679062882fac1302168b05609ba2aa5f76c95040058bee19b616db06458262c1996154b2bbd5d3eebeda08a2aa7dc322419b63ae9064582124199661a8a47dd15ec8ef570fb8bb587dac11d60b0b064585a2c3a160ccb04a595dee3e126fbb044451dee173a1553205582c2c3a160a3b18a28c92cb2d60c530f8482224df763d25045e832ccc941457b86448554c3a8a3034b4bdc32ec3c4d497baa95979eccf75517b85ce82df429fa74910451579ee191209a50aa9855143a8a1ef70e8f85adc2c9e1d790ab48202c108a1f650bb587dac11d60b0b064585a2c3a160ccb04a58bb44cd22088937dd991ac2e1a1f0d04dd8327cae761f1eb7ddc200410621fd105608b862cf7708010644826948b7617310f9882a3c2b1e1d370abb958c43af26dbb8ab49d6ea9b771f0d35325d6ee134a08452cb582c228b7709a5255d87994918217370f678553cbd761d4f0f868f43abd77758d375dc551c2f4e31610ace82a243aa661b51108857cc52994abb84d282e742aa64d3b0b5187a8c2da6163f062e85d4c3cee1ecf0ebc855a4c1762ed10e8582c2c17b61f92b05dd9cecc8d6170d0f86826ec177e0cbf2b9dc7aec84d9673ba05582c2c3a161ecb147987e4c2fb61fdb0f858322c2eb61e4b379a85d0a9a7709a505ce8554cb87617830fc187f7c14ee0acf0ebc855a4f4765e3b231d87cfabc771f0d0b918336c41ea0c8b1e548c7d28c77438d29a55e8ee5da216e10e8587cfc1616726d0fad856fc2e1a1722ae1dc2694f3b617370aa7875e41016783aa21dc7b0499f1783bb3ed98c8c80760b4f27ed8753c3e1a2e6aa01dc5c34f80a5acd1e9295f6a9fb74251366597f32afb73259379a59f6ec6463e210ea79c9b4169e170d2c8e91b6c10a6174f2c60915443e9e09bb11be8571c2cce6ccb2d0e5e76e134a6adb2f6d875e45da2088b0645878ec628a6322af6dc56dc196e766d0a838599c3b8a5254a36dc26941016591d3f765ab6e134a765b0ebc8759416ca7b4b065b856dc12321dc53ead9556c11121f090ad893d6c16160bdb062987e8c180a084719f4826ec2d4a61b4a7adc200419121d0b0f6582604fdf21f71057887edc10920ab7066487c9488557d5b860082d043a820a593f2d9556e2d96098b061d8314c10a6567924adc5f8c7605715b8f9287a143fca3d6106235f96e111208710bdb8be848aa1765b860082694173a15533a359e46c16825c9b0adb8202cc64654bd2cb585edc8aa209bb0f5d8591c3a824b9b109887b2c2b960bcb05858322c13161f5b0f6d82f6c2cb6093b06298214c51fa15d31549825cc8bfa1d62a5cdc2e742aa608890f84876c42ee24e9b0f658572c17960b0b06458262c3eb61edb05ed8596c12760c5304298a3f42ba634c904b9917f29d370c8905449fbe410921fb70e94823c4156e1f250eac87a1412262bd9293482322b93709a50ab49926a99370c890424874344081649b840083224134a080b2cb59617411121f090560876c48a360b0b0f658316c1092) (ReplayFast.packedGroup 6 0xaab0f55856ac3ad61f9b062d828ec1676086b060d8276c3a7608eb0b229f23c3e6208b10f0082c043d121d370abb85cb4115a15690e878243ca31e17c333bb9ab8415ee71f70bec826ec61c649170afd85e9c16a61f992626873f41419518fb7478224cd51e0b0527d898a3add1f0b9304d285cb4115a15690e878243c951e6a8fbf7b82bda951f1de30bf19b2c4c51f0a2513518a092f91f4cf70b9b85cb4115a49fd0fdb85edcbc1e530f27879869c9b9a0ac50459832dc6d2e49110f76826ec82414f0f8644826948e1e1e253ce351c3e134a15530fb285acc2ba67ca131a454c3e10020c8904d282e742f8616250fb285f6448b209b90b5c8260416a21599042485b743f920bc90ea1856542ee95e0f855b9fbdc2f8671f704dd8281c2a8e6bf70bec9b03ad41f0c8904d28554c2b4a15250e9282124ce1a15d2b607c2694173a155320079403c3eca24590b5c85acc3f321f9d0eb15403e144a4a070ff25003e191209a50aa982e4c8fee15a50a9287494ed4d47f785ce89164d3fa16b8b5fbc3224134a17d936fb8ad8c2b4a16c52190826e2dbef15530f318298c2ba6531d1871879cc2fda17912e38527dee0d20bd8b8fbc541c2cce2fcd36659c1a2fdef1f253b7b826ec9def15073cbb5dbde151209a50afd8551c2f4e08170ff28ae34158a08c90fb2874a4123a17250f399013299ef7597192c8bb44189e491104dd923dc75d60a4ea47bc3224675a26a30664828942d4a08492fc49e2242ca217ed0ad459dde134a17c30f288589454416b7785db8583c193e75972efd8bb44169d7d7785f2888042fce08173abbc32ec13761e070f5d9e5de2cce5936acbbc20042aa6172d04569ee24b3227bcb0fac82364d76e747705a982d0c94ee0a0104cc87864142663b0a53bc20042aa60981042c877042d82517b0bba82acc1725747784008554cf94215d3303b8260410b20c1904f18758c17256077840082e742aa60a01045087a843c320a0d0f5e855cc17257bb7a7d88574ab76f096d16a85aede1002679105ce5ceded16e2200a9dbdb1c4134963b78e8587a2c1616098b0fad8256cdccd75b78e86977ec4faa4f6ca2dbdfe5c17e616e50af282f9444020a0b0f0585f9c3fce0817060b832ec2d7609bb0edd8781c190e1ec705b38261c164e0ce70f5d8599c110e6f370f0687434b16d74b7ab1b855daa96f08012a5e82604cc365e6aac5bd275c916d68b7a3b18fc0a916f5fad285b5c2de18523d0aa85bdf0b455ca414b3f9bd1d8c121a093eb79bc2e742aa669370b5187a8c3da6158f0637858fc3b261fdb041d8322c2d161e4b066d82fac8a6e1e7720a59852c197d4537be88832fcb26f6ccb2af95a4de10020c893a1b85cc43e6208b1065885e242eee17f7054792b9aac6f6dbb04d2598de134a08450ab49cb34cfae711714548228c19460b0b318a8316c55d56c378a8c87464bfc1743784d282e742aa64bd70bc187e0c13a60baf0fef8748c3eb60b0b0e8587b2cb7ae1d79192c82b3ccfaf09a504228bb44c5f55bd7853b9052cde954bd784d29475c3af249d734eb9d75cf11608b7292a832daebaf152f0edb855bc7126459505469e012d3af31252bab5275e18026ed70bce5475e1802179d25ab91d5ccdae6ed7848a854542b6e414b2be559b5ebf5a5ad6a36bc2694108a6aa2ad6bd8b5c2e6e414b0ea785a34f85962d784d282114c64664d71fe89f344498e276f3c605935eaeae1db7246b824fc151a4762a46bc5e7418467ecb05f794954c8160c590fec831e4eeaf16fd041155d5e5f9a6ccb3aee51d5e185e1d1f0b5b9052cbe954b5784d29755c2c9e156904229e79c8af55d57bcab9d65adaaf09a5042298c8c815662fb05859d3eaf2af7a573f2b91a9cdf2e1d4f189282d3c111a69ccbf2bc30042f3a09150a8a874543ebe779715b782d7af4af7af93b1c964745da25fad3e2b9895e189e49110ea75f15e180209a50bce85454162a7d2b04b787c74a0ae0b850ef783164123216d8a82bc214ccafa1ee32a225fe5e985675e6afcbc8d4cdd756f97aefd8f8829f2f1f5f3bcbc223498d95797862d8c65416160c511fe656e5efb2e0b0b052587d6c3fa26e6706288c652fb2f1d0b062d94bec4cd26e66bacbd2a5c8c325ffb22cbc2004173a1fd1062885944925a7a97058587d6c1146288b04e1824ec2dba098b20dc82f2cd12d7a9784008742c3d966896a54bc2004134a1ff30bb28c514b8c20a3b049d82c2c13160a4b05e59125e3fa20c510b289a25e99360980a44bc2694ec7267170bb28c5141476093b05858262c14960bcb379a59c5e2aa67707192c96c5e3d960bcb2ac482c2c13161f5b049d89c2afa2f1e2b0fd5899d2da2f23810aa191ac2ea2f0801064482c443f9217d12ba585484b35949178be187ae2e22f0a4b04f582cd4d7ce1d34bf0bdedb464b15e1785ce8554c2f061f830547829dc2e461f5b066d85b6c41ea0b0b06458262c2ec21ecb0ef58552c7fee0b34ba0bc269410162e6ab20bc2694138a3150bc0bc2694164a0c1d0ad45205e17b617db0fed82c2c3e160c8b0e8587b2c2eb61e4b066d9bcd44c4147e784d285f0c2a4a09b8b5f3c20041062443b0fe854f9e10021e4b0ae587f4418a209813ef09326aebcf164538f35579e2aa66fc106098574af3cf176b2b769c3ead3cf2ed119128c512e3cf08010644925ec3c1a44c7217385cc43e6208b1065885e242eee17f705478563c95cf1e01058087a242b125ab0a173c2694b4ce6f670b2f85adc2c9e1d79176885b843a161e8b0f8f82c2c1316088d0fad8256c193e080b37335bd9e134a47670ebc875943cee7aa6a3b3c2694173a15533ab385a8c3d461e770f678bb443a160b0b05ed8202c3b25756784d29399c2e6e5dfb36338f8842eca32590ea787b2c111a0b0b05a787d6c89216e67912982e729ccf46a73633993f43b6e088d24fe82edab4cf09a505ce8554c2f061f83053b82b3c3af27d4317685b19e134a7aa70ebc91a9c109e154f2efd8f8843a9e088d05a7887ac134a0cb9040582a24134a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2938b47fc30042a621d3134818768419760cb50ed39487416a94f7fb6bf9ddfe15121d7b05bd87dec197616bb0edd87bec154e1fa70464856743b3a091d25df5b5fe7e6a1eeea6bfc3004d2fe15310e98965fc2caa7bbeacbfc8f341801697f860082a2418461d7b05bd87dec197616bb0edd87bec3d0e08e7055387e9c119208230ace87674123a17a90fd492efc8f7d7c7f860082a242e5a08ad0fbf825fc185a0a2d0eea824743a82165506668b42c2f822a80a03fc300414065fbf84da87ad43bb20bd90fd0858843a8147bfb5df87502f77f17c1066656efe3dda2a8ab5dfc29643cf14bbf8600856043faa63bf9f4c832d418aa0becaedfc75ec3b4e3300a6dfc2a2411761ebb065d826ec3af615fb0a989c2dc3a6171bf8600826d43d6a082130f65fafe13762700af5fc5e7411760bbb3a10832ec2f761ec70f339d644136a1eb5042a87ff43a7962bfaabe824347ca663b70fad8236c19b60adb269791864f49a0b0b0f858322c2d1615ab062d855ac1836155b047585914134a1fff33ef87d94da7e493f06678233c19d23c410b9b857ecaa3e09bb312b5b4fe3c5a7adf39ce9f01465da551f2dcb9d6dcea2e15c4a49fc233c987d713f840083224134a0b9d0aa9995f483be15d305a1827142d6615b3042482e4c103a0be30f66856a42dba155104c085654b6f21774a61fc7ffc199e45b737778753c90be551f341fde47c89960c4eb81fc293c3e4a0c590ff29dbdc3c8e09bb065d87aec2a0e5cdeb3efc26943ffe0c6905328c964f5be5edf257187cb43a5a61df04678333c90be6cdf30925577e19120b9d04499ba84159216c90f64964243a864f4ab0efcc8d48c3d41df8af196622fdbf0b432ddb57b7e3ffe0ccf0b9b8233c3a9e168d1ae98f1caf5bf1e2d3f76995f495c63853296fc7ffc2e7e0c7f0f56875fab9bf720b0b6c5b37efd961e2d3daf5d37e173a09c30ee19f2842dba290305a182cf4112a09bd0bf49197a81bf0a890ea987ffc18da0a6d047f821dc167e168d0b4e5ed7e173a1fff06678233cddde1d4f242f8a7ccf4be09c30ee19f2842dba2903045982d0c167a089504de9b45c2fd21e6d232f8781c2a0e0cbb04dd85f9c2f4e412115c69f3328cbf255139515e97e19124a5f3e128212294bf0801064487ca42e520b29050695244186a4e95066a9b2c4e4c21d4304c082de41126676ea42fc3004151216e50af282f9444020a0b0f059d87c2fce1fe7040b8305c142e0cbb0b5d826ec3b7617bb0bfd8781c190e0b6704c38339c3d761667044382fec963e089d06568593c3d9e6b1f0f969e47c2e9e0a8d3c02957cc8b2a7b1f0fec859e418620cd10468823243a8215710a9458a7e19121553042487b24f13e0b5305a1876cc11267d8914815e27e173a15530ae9937343bc65e890f3190e22813f0c8904d28554cdcd2084904e285b142ba61de32f445ec7e2f3a0c233bab5ac7e195a431ea58fd147c195a164f0f6790c7e159e78ed192c91864bbf63e2122cb5547e912e76391f105147e7126791f865685cdab23f1e0d308f888042a1a7f3726485847e2a1a4c910486824fcee9643ef3b705d87e195a1576ab0fc572c64b253e6a30fdffbc2aa6557d3d2687d6c11b60cdb31b482c2c3e160c8b0a958316c2bb60a3b04958276c115653cb0fac82364f3de747705a99007e142665b0bff7d232c5d615fef8544857ec3e0e15870aa385a9c2f4e0ae7220882322d7df1d0d230c977ec4faa7e1722cb50fbe3aa62d532f51920f49bdf159d04f68fb62abdf0cad0b96874fa8bdf0a8d1ae95e7be10020b9d0fbe873f413323ec71683824d43b820980af77c2234839d6eef84d2974bc3af21d6505d283194fa5e752f0b4682234176e0cb7053b874dc2d6e1e773277933be17ca74ef910088b14922164ef8b9b85cb4115a1fb70bdb95dbc11760bbb065d85eec3c0e1e67366585914c089776f8b228da5aaedf16453db759dbe143209bca3b7c770c42c57b6f8aa98754c922209bb0afd8281c2a8e17a7040b8785c94de0ab72d97919bc17b617db058587c2c14760b3b0e9d9509c2ba608b305a187ccc3a461e1d04e187a7452062bf4a337c554ce0de7b2f28578adc294df0c010544831643e4a269d0ff28244c3f8a08c904049a62c3d0a0ad1062387504197615191d1e5c1be19120a890aa987ffcb65e7b2f28578574c1476163b0f1d82c2c3e160c8b0bc585f2c10360b9b0f6d8786c10b6088b0b2d93134fd5e1e232c8697e24123a08c906648212411da08f12db4857d4c8897eaf84008322415120b9d0ea98748c12861d430b6e85f8c17261fa30eb19ea643e661e1d0f4e879b43dda08c90e9482124176208290b88821d413020c0d065085fd2a15f1d530f398770c3bc65f89134e87ccc3a460b930b8e8239460997b2fa2868754ab65f15530ea987d6c16160a3b059d9509cca197d2f8f069d4baba5f0b5931179d4ba9a5f5b170aa95d4be1512612f04dd857ec2f4e08171100915442b3a402d20c8584be1802179d0f5d8571c2cce6ccb2d0e87ad4136a4191052a85954dd996a2f97689205a945f46192efd8bb448b2d622f8f0685a34111a7d770aa999d3c839e782f04e982a3cfd9d782f840083224134a654f045d82eec197617bb0f038799ce39e1f31045885e243c020b010f44874dc8132557d366587d6c16160aab0f55859143bb21577044c855a4b39e17c30f289d932b39f0c59057b92a3ca18171cfb96785adcc76e714ea0e7c56fcd6ed7ecfb9678a16414ee1f5b0b6d82c2c13161d0b0f658552c64b25a67297d5cb3eca9e08bb05dd832ec2f761e070f3398edcc19e44cf17689225a899f6ccb0b2282f642f3a5ce10e9e87464196d60cf8b9b955f48c321f5b058587b2c10561645267b59d3e2aa61ed30ac7879dc99c20bbf05ed87f6c16160c8b0e8587b2c3c963259297d8bb443d9d654fb5bb8f94cc76e7e4f0f7b85adce29f164f04d2855a45da25b96bf27c2004191209a505ce8554c813246192abe9e9343eb608db056d82c2c3e16168b0f65820ac2a56) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17bb0ebd857ec1776340cccd0c2004134a1569334894da41111f1a184d2875e42ad2577ac8d0c33a4c295e1a18f788aad3434309bb368e70686ddde45b6c0d0c7aece3edfea184d28316c485a0a5acf50c742c3d160b0b04c582f6c12b65590db50c5c0d7381d6a184d28202c2e06748726fe998db0d43080104508c9537543080145508322335430c790bc885b0c42d63290c550c2124112208a9056094edb25430a890ea99b474dd760c6d0ece7f286117e088d0edf772863ade088d0ab77b286d86e179cd650c20c43fa20b110e88906b369431d530f19824cd09428121769085efb0943080104d2bb4842f7eff210fd2859942aca31457410878ec12760c8b04c58222c179680a197689125bfe43a72104d2878b4108a972118c98316c12b60b0b04c59b24481559721b1918bb44daada721ff10b1c86945e09a505018211463260c5b04ad9b7b41616098b04dd8292c3d161fc705138bb44106240ab0488822b412fe1f9513487b487b242ad21da908c64d1a43763917689dc1b6a430c5b0b2d8256c16160c8b04c58292c2b961e8b609076486134a1fa50b3285594628ae8210f1d824ec1916098b044582f2d82432ed1379a60486111afe21855fa57042dc2a0211d927b886134a15530ff1942742ba6092529d0a58862d8a4d60f310c318c16f27bb6e310c30042f3a09150a8a8277c107e93c0f510c24b5e841aa21b0368292b944333f306006288611760bbb065d85eec3c0e1e67621068886f85a5ebae110c32243d960aab0f55a408410919c21852c9e82bd843155305a98318ced221724fa10c554c12c6a420ea10c7de42f261fa33e906908640a6622ce210c5e74b9c2316305ec6e086173a1f3d0b9e877e3d0433c5504d26a0862ca2d3c0e410f5f052b81882185ce8554c108615b4e810c5c0dcb8190218bec91f9bc0431d0b2b0f6808618b6165b77e08256bff8316ed0b8e93c8411ca0868f7e0c2c2c1916098b05258572c3d1697c0ebe0e9f04764997c1992cbcf03cf8349f90f4e69f0618b6165b04ad82c2c1916098b05258572c3d1632591f10bcf063fa27de169e0c3144925993c1a7cb82d7bc783179d0ea98568c17460abf23e682235dd019dc18bce8754c18861643045f82234b2f9b5c1b4bd8311bab8351f304bb65706df2e7596f2e0c7f5c2c6e79d8e2e0c26942c4a409f0fb26e706195a788aece0c5e743aa60aa30ad18768c174617a30f19878dc3b1e086f0f2f828fc17fe09dd0bee82f4c1866b6c1055f85c0c82960cad04e76db06139eae810bb8abe05e5821ec70ae3832ec1376177b4d8082a2418925733106c874c3e5830a8951a0bbd04189290c1060082a241846270104dd87aec2df61d410b04832443a621d7b05bd87dec197616bb0edd85f1c150e17670fd3856743b3acc010fe6824a419860cb50b10b1003a18308ad236d643061802158113808b42c13761ebb04638549cb77e73fef7a0c2a256e821da905d48d26c2b39b7418544823243df609fb0afd832ec2d7609bb0ebd8329c3b4e0afb0f5d856743b3a57330600858243a821fcd31df68d06151209a505f985b942bca0be50422a790419761d7b0ba38789c3b4e15310e9895ccc3b52e9410464827ec2d760afb0523a9903d2830c010544878a419220991061485a743a825bbf055d82d542d760cb5057d87f342c119e41845d873ec2e0e1e87062385f1c3a4e08e77d20b19054c837f7d0504719061846082310467e90610020c890544874a43b520ba90a9882dec2ef616bb04dd82a1c3f0e0c270bb38541d708209210ff885fc43efe091f0b968e6d4988e0bdb05858742c3d9609811098821243b620b08dc20c30043a82ef81782087824150a0ad90ffc7c1061846082d0b9a876d5ff0216910e7a9f4841585ff8186118330c808a1fd934027be07d8020c00d7c0c280d170215e505f2a1e043d8e15c7065d826ec1176b900c3c0c3005b402cf010ea0822ec9b7e0cbb0bc38201317030c010544b9604189295810f5a85e85db020cbb0ebd8769c3b3a1e290e987b60639f620d90b0487f342b3a1fa70edd8a1932b037ebf0ae37960736020c010544826d43d6a17a148c0832ec3b4e159d05d487f34119216091ae4827eb23030c010544822ec3df60cc70ea082324eefe082112887ba06c77a0926d740f1a0411761ebb065d826ec3af61d3114c687a443dddc68186008308d080216e50af282f95aa029b01444087505990282810ebd832ec3d0e08e73481ae803050315310e989a40c19761e7b0bc39f4841721cc818600be2042a6269030ed0832ec196a08fb0bc387e559101f88185bd85aec29f61f87049391f3591030b7104026220618020a890ac0a5c0418aa1691065a874c43af60cbb0f7d8331c3a4e08c9319087f539e030c010501826d41042162112f965c0618466d7f05bd85aec150e17670661901143ddd9b01860082a243d8e09c70ae3832ec2d7609bb0f7d8249c154e177b0bd3823242a621d31348185ea4104216910be085a74199a0becea80c2a24189299010f638571c197609bb5c80c7bec2ef6340ccc80c300564021d417880823442a61f1018ebd82dec3ef60cbb0b5d876ec3d0e1d270f538239c3e8e09270fd3a38043ae25bbec700f98042bda169d30ff828b43a39e60186008308c16aa0cb50ed0ae80610466bbeed00c300414061eb50ed087e842a6238c90eec6c80619221d310ebd82dec197616bb0be382a1c3f0e17676600ad003d80309b50b1082f63980315ed062a876d44a71b40186118330c100a0c010610b100611721eeec200c2a24134a270104dd8541c108e1647046385b1c2b8e15270b938591410160845203f9f1fc83fe0c49168596efce7fe0c910e9887dec3b761fa70ece824a4100973ff8600875049bfe15310e9887684132244a0a6ffc75ec3ef60cbb0edd87a9c3f4e159d0ece857b416aa0cb530ffc77543a3941ff86008322415124d7f04bf93dfc3a8268ff0ebd87dec19761dbb0f7d87e9c1192159d0e94824743f521f7f0b428e734123e213104249311c3de2) (ReplayFast.packedGroup 6 0xfbd1840099a445da254b774888d24b57a3080105ce87ffc102a0c15050a858543c2a155705ab82fdc3fee1e2f058f87b7c2bbe17df051f854043e0299d10ef28f104129e15fb04ddae74492221e6edce8c757c195a9990cce8e27443abe999164e8c32b4129d89d1cf68878b4129e09a50ab49d4bc3c1a088d0baf879bc99de1645378667b4618020a8904d2a16442ad2f2d10558826c4192e1f770ffba5c84c6462ed12a5bbfa4480761e0d0a878283c9b7a1e0ef968c2004173ab051040a83054142a16150f0a82b742aae1e2f0a8087c0414ba155d4cc8820d5a2a2db510af7b49442aa6399304d682b7c739a08f90622b5d442ba60a3b0585825ac2ed60a8904d2a0684137615fb0aa38205c44021e6f0ee287f94144a08a50fb2823256ea30cc90ae275d4619120c63062985f6c3e161f1b3cfea46441091db518502ad545a6a2175f2cb682eb4135ab511056f74d46191209a50b8682d0cff425acd19768328c16220adb042485a2c3c4a3a6cc6a8c7834111a42ccdaa8c554c2ba60a3b049d82c2c13160bdb05e58e6d415be09ad2cb685d7c2e1a1e6f0b229d3bdc0c1d15184d28554c16a6e25159288778c124a085305ed87f6c187653a105858322c13161ecb051d8336c2d96aa510570965b42ebe170d22ce8d6046c063c34d528c322447521f090ae488d2364a315ef6928f2144148a9850f128c32242aa6399304d682b7c2bc666111ce68214c17b617db058587c2c19361f1b0bad85f342b9a0cf105b9821241646504d0ba1661474442596d0f0690b3390a30be54428c8805ef420816d828c2005fb22c0510640ac4443eadc051ffc882ba5af21ff918400965acc64645b733488bb44a96efe911bbeba4443a7dd7918b1789ef42bca0be5110085f9c102e0cbb04dd8781c2cce52550ae772e462aa6205d2a7d8328d472215d31b0c8bd334723155305a98a1f30723eca117e67f6477322ed90dec8c7bc49f61dd918ea99e4850341ed91ea8882ba42c5e27bd05f2ad6464402d591840b8305dcb2309bb0edd8599d922185918427b664573231d0d72e076646129ee990ccc8d06a4d121e9918b22a264353231d4f04d687d3b13231d770fc7afa45fd221d4ec8c8c74344d19e1918f069187343230c890b4487e456b41fe918f869d05b7d230835040082694173a155322db98c8c135a154f06278e14c3e9e66111ce696c8c64b20bdb0bed87f6c16161f0b0645854ac15561eab0ad5831ac18b60a3b0ac587f2c1256086b0bad87dac2fb287110f3982d4c2bc66bef778885b752122358105e18749461c60b23122c8274414a215d1055e832f413022269053882f032123080104d2b5c44149e09255b8882de4786a6c8b27d87bc46173a1f9d1df88a6ec2e1a1742db88c258ddc41d7118f92a068413760817110089a730e2315530ae9822cc18c60b595e888293c6922509d05bcb8c44144a74ef135178c46191209a50fb282c14138a2414de88c754d034209bb0aa38205c44021f3306528ba336a2346cd0af775446100245b72cb598c8ccd220bad04d68bb44a96e1fbf7488c5bc4c9360980e488cbf34d9964290f888d052c2b6db111f2e094a8c3c1a1f0d233987c5b822309a5042298c8c134a08451fe891d73dc231f1f48d085adb9c2308010b00874043bc236a0eb08c2695a042ea110ebc85c0c8b6e0cad341f6e8468996791eed08c2a443fe21d40f508ec8455423170322db832b43e5a174ed908c26942aa6fc610abb85a5c2c9e0acf0f678202c2e065dfb22dbb6184151a0b4f05ac934bcf49a40992abe87d6c11b60cdb056d82c2c3e160c8b0b4585d2c2a560aab0f55856ac3ad61f9b062d8756c2bb60a3b060d8556c3a7608eb7870826ec2bf60a070aa385e9c102e93e10ed2821942d26099365f08574cf94262e10f3985fb48099cbe18ea9822cc16861f336a70876cb27c309a56f708293d8bc217a5315f85f0c2aa61d535af08574c11661f330652a63836bc31e73202685fb4964217d923fb71786134ad9e10fb282b147489d9e18544826942aa60a250ff29dbdc571a1d2504648574c989abc6105a185e44d41e5491148177b87c5c29ae167708289531c1cee184d28554c3aa61f65056287f942d4a1f332026822cc2fda15d30ef198b8335c31d5304e18770cf942290304599869c3e660ac512c678b86134a0b9d0ea985e9414ca94e104e18770cf94216dd1481822ccda2e1f336a70c79b4c14194e1864482a25d1c24a5f04248332411920aa54c70ce82c3fc9e8e1864498a7c2e523b4923f37c386191209a50f5d8541c170e08470b2385b1c2e4e16673a6fb75854ec20a4f653085e9414ca62bf314f85a242e52c220d3b0c2694173a179d0502927ddcac217a5315f9221c2db217e90bde874f42afa16dd0ea182254137a08631481879ccabbddd618b49ab58412320c4ed6b0c2e748cbe16d9059e822642dba4e95057e795861512b6616f308232417f617bb050bb458419721d53315f85c94e07e1e731b4674586191209a5473098afc164a09a90b5495244803dde6186448332410928e6105e29c0fb1cc309a50a929b9a36cc3091d040482295a8c20c010b0390c242f7609130e8b858b43d0a3911309072986134a264b0fbc8293d8b8262bf0ad29869c3f467d2106277f1862e06ec60de30c24741012ffc10f4e7b187cb820cad22db731863a0e4104c630fb284189df461d41087f4368c3b8610edb7518619a20868ca30cbb4412121d61063085c2c96c22920dc30d1a9d7f41d861cae085cdb30c30a89045c99d741461c8618f9582c2c147631450f958f12c1155e06184d290b342ebe17a5192c993337f430c0f0f8f9d65b3f431f0d4ae07be86149e1e970ebbade85ef4309bb40d06de862bf608171e2088804bd75a7a1c5d087e5b8f430c5930b987a1c130edba1865d85aec3c0e0a67366587763174309190ee2931745f99d3a18bce858c43af6177b065d826ec18ce150717e69b32c2e32370b0eec73686134a1d0b121685c2b6b4308910ee87568618ce16670f33832ec1376))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdca105d691bb35f130bad0b9773e264bead789065b85a345319d7898627826942ad209a50422b3685fd421e6f18c9b970429ee319317689d65b1713168d48d082674135a6410c9c4d58dc63263cc9058470e272ce2d488c1c4c579c17ce0cbb0edd8319d98c1ed89dff8876fb5b1309192139924831b130a8963d0831643b521dd90f428d1643c0dc5898bb587dac16160c8b0e858332dd3132ed14cd06a626134a1ef10b128e7441611b189860082a243f8a8a21046483344146260490b1c8750414b240a0f744c323467c5ae89a3539d65b9d132fb5043c63a26173a15530acd944743b35968984d285c342ad28d20e344c5eec3cce6ccafd44d65dcd6f9ba898fff85915c5120c697c44831dda5121fff62188333ba5131fff0501a3223c5131fff72448280c6326165b06458572d71120c77192c87ffd19130ccf4b38b382418fdd48984d2855a5e4e1e48984d287ffc199eb8894d847e226d0da400adc44d56341376177b7d84bcc2417760cbb0bdd8781c3d8e1e677044c5e74d99609b50f5a8776410aa5ccaef84c84c42e5a1ecb058582f6c18a608530af182f8c42f997098b968bb44cd22513d33d58f593f613177b0afdbac23b613a19104c066c2748620c76f584c3004151215313ef69fb83e61315313c819fb83a613ed092376b8c26134a165704fb82c7d5a121d7940d8833a43d6ded09841791bb35a138d090f2791bb31a130a890ea9923048dda1f4904a285d14118a0c5f04af859241066ba0905f982f942fca090b7e388c64c1406165b36f68322c137615cb0bbd884c5ec121eb74b3887a7d9c131f957604826d3ec1315313f7085a452b620cbb0f63826d43f2a085554d86e826134a94090405bf1c463260a030b2d8322c2b962131610487adc19d2e1b0e104e59c43d3e1f953416826d43bcaec098f6382f1c197617bb045d8319c160e55f2ca04c560c3c8a5ebf580487b1c3b8e0bc7065d876ec2f760c6705f382c1cc8c1f0098501b068360130c0168d8826d43d6a0cbb062a8781cff5a1d40dff8c26942f3a1d530fff82e0c18860a430b218790c3a660b33041b85a3c3b5e085f0bef85ffc3dba0bdd0be9828cc13fe741d6af8831a42fca1de506748f104da3a16770b6787bec13760cbb04138c84c2cfe084579388280cdbd9d5f18b6785915dee29af16938aa7c42cfdf9f18f438261c197616bb04fd976fb53e389f10ac1aadc313e30c01054482694101608450456be4c44262f2710b3bacbc4bd4627010ece85674137615ed0fd487aec118e16c70ae38232594e21efb0ea0832ec3af668fecd78c269417e616e50485821154862b2f18600859dcb0fa0b8d0456965adf26263231098a54c52ee209bb0f5d8541c2c8e16270b938279c2b1ad8f10ea0831542d221cf519a49fb83b1e308010490826043e820b090bb8b03c416fe15130f788587c3cb21e84e078c7754145a1d130f2c85b6412320aeef7b8c280df6e2167f53b8859dcdbda09bb4bb8c5deca0420aeed3b8c26942ad287718422a59c3f6e31f951909826d4184e16bb04e36adc716e28d7156b862dc6180208bb055d87aec197616bb04dd87b1c158e642d0f5a87f543b421fa16b386b5c61802d9710ea0635c618020c5504da8271c178e16bb0bdd8309c160e1cf50fe082f63b2e30a89573887b1c2b8e1dc7065d826ec3b761ea70f7385e9cc85a0be70ace8794c3a3a0b130bd487965ace1ae71860087ad43b421fa134beb59c62b0e0a78cb38c22b463260c5b04ad82c2c13161f4b0f458bb4411120871330d729c6eefe16913f707c9c6134a080b4718749c615da9dc0c938c5a742fca0a9cd138d46b4e4d9c2718488874341061fc71da388251414ae15f706178747c2c9e09a50422b38c368e3f871040785c7d8c427d2b0bf2898e4da39f87184d2a21c4130a084505c28213c3c9eefa0c438f81c42c6e0b8f06378257d9c61e0718544826943aa6deb10ba287d14118a0cc50b2b827dc3bee0a2f062f85924106616334dd8831a419d21eb70f27875e58861dbb1c5d882003376309a540d8a8ec5c7621eb6c5d8c5cb4b2d6632333488bb45d221e3b1d2188793b4763e1b105f2956341376177b3f70854c42d2295b1065d8781c2f0e517d3fd9aa6c32b630c01045d8319da3621d41366582f1c2b4217bb058387763536308fb0bc385b9c16e216e30402746c611760c6734e6786c62c8a57f916b095633036309a50ebc91e4c3d6ddeb1860082695b9621d79435887904166e1cf70674a5ac6a042177b04dd85914922186b1860085e75f96253cd3e36826ec2a0e15c70b339a73413d215e90ef48773c116e702b0f7285b63f9630ce9045b9d073b9630c010bceba2c413d215e9047bb92c42fca1de511a99b473c9637c6d04dd8541c2c8a16d8fc58c31a419d208b747188213bd1630c01509882cc43d1e1f815718833a5416222017798682c62fce0817065d826ec3d8e16673665b0cc3de63ab3106338299c2cce0cbb0b5d826ec3af61e070f6382b1c62c2a6310e9887dd42c8a5ce12ad66acc62f3a6ccb619882f1c2f760b070b229738451b20bd8e198c5e74136a1eb5042a874f4180616450eec8541c1376177b18b087dd43a619531840083224a97a0889272e87c23f2630b9d0f658572c16160c8b0fad82f6c2cb6085306298598c51fa760b0b6e684c79c62e5c10e8687c5c19d2726cef18ee6443e2d9e318fa58f12c1995ae31da1882cdb9c6351ad60d0638c6115a562b045698c8ca96d9631857687e5429e9a6318ea985e9c102e4def18b06e8c62a9e084f60d08779478820c4f4518da1d42bf5f23185058782cbf59d2318bf2877954342558cd118c78b4b2d663237618bef44139e1e9742187b0c6134a1569192c8e14c739aa990da18c325c3eee09a50ebba90c62ad2c4318e86928bb08631e2d2cb598c8d50620c977de8875db506380310acb8595c3aae16975828a40c63bca3c415018c7beceaee15fac018fef443c9e154f0427ba6443bca3c410f7d857ec3bf60cbb04dd876ec3c0e16673665a318417b1) (ReplayFast.packedGroup 6 0x1e170ebc855a42dde0c01054485e751442afe9560c97fbc11920aa51ac587f943d3a08390f1c858e417b21e07048382c1c197616bb0bdd8319c10f6096705e3bb0643a7a0a550b5a825f4169a1e210ea0876842f42ffc0f60cc5965d031ac198400833243f8a1fe5051287c942d4a1e1f2fc485fb547d20b0b0a95831acb916205cf40cc30041512179d2ff782324154a358b0ff289a7531d21fc30f3c8edf415a21ffd0ea0859542d69afe98544af7a42cb2e7e9046482a9461ba269cf3f4c300419921fc578f487f943a820a250f9285a9412421e1f2fc485fb547d20b0b0a9585e6440b9a3e9852582f6d594294610bc96f7a618020a890bce8ceb418921fc50ff2a23a42d4a5ba12fc4bc7a43a8261ff052c877643c0e0b07065d85eec18ce0bc73fb0874f3e3d315190ec894e8ba3d31f5748f4c20d521d1e1e9a4d0822e413760a870a8385aec2db20b7b04a3828c43f721fe4c774c32258dd208490478854243e9669e94f1871ba617964d2f04c5824ec6289dae9862d8596c16160c8b0fad878ec628a557cd974c26943af2c820c974c280ca815e2e98544874c4531a162966547f3a64402740b040b773a6134a1d797c747b3a687ba358d2005733a6134a1765192c8b0945cc9d4e98aa98754c3e665f89045985fb45291f8e98f86b208371d30b630f718294b31d30a890ea98309414e6e7c0c474c2a2482424f212dd08232321d3080104d282e743ffe1713040585c0d1cd20ae90b7487ba4132e1d9705bb87ddc3f9e082f0b1782abc3d5e15af0ed787ebc10de09010b2e87575e2d20c690572827943bca0ce91e2087cdc3f1e1efb04fd857ec3bf61d790f8685b84108a0cad065d85aec13761dbb2d6699354e59a1e0704c38599c110e55dd0585bf8a41476cb9105e77c5a6134a1f8f0422832b5bcd21d7913de8573c3e6e164564d4779a79cd215cf13de82f959351ce69cf6887cdb1cd315530fffbd1a415461ed30b1b824dc2b1e0b8f04af82bfc2ffe15ff0f6782694108a0cad192493384d2860bdb0fed830ec8b6e0b0b06458262c19d21d0b0f2585b2c3cee1f0d78d07d1a6134a0b9d0aa9bc1a43fae0a8f042e879743ea60cd3056782114195ae7a93061875e414edf069f03487ffc199e08cf55d4781a6134a08450656b9ea5ef521d790f86855a42dc292c923688b24dad41f7a98e9b87c5c2d6ea7a9257179ea63da2b6a0d3d4c26943ffe09790ebc875956d420c770b5b9b31b575309a50ea7af6a419d216970abb8593c2e6e1d794fd070ea6134a0b856a548992b7b531e4f04d2bdaa43af216cf04e78553d9d521d770b4b8213c3d2e45b70b9b8313c2c8aa9a8dcd4c300419a208696d08828c35353ba1164d4c5b942bca1e0b110085f9c3fce081722f7832ec2d7609bb0f038321c16ce09870f5d903cb9d531e2d565485cdbed5316970abb8273c3d2e164f0b678213c3aee154f5154878b5595217370f86bfa44189e09851325877159452e2a9a64588803455345b70a86a57042e6e485f0b22b0b23395374e321f77b2a7b3820976d654c7b44a3e5cca985448942c7b9a2b0b0464752a6151209a50ea9bf4a418da0a6d0aeb85c3c155e1edf0a7f82bfc1016ff29059f85c0c119e09a50422832b4e82e51f3043b7fca6134a81a104dd85e9c119e08457d94a5ca410ee0ce90b46826732e5309a50ab4a5c85c6521e2d49387eca6632635d104d2821144262e329493882674175a0ce9043fa59c410ede3298b468223410eead210f5f7f4a7ae923ceb4964b28a418d20ae504f28f10419d21efb04fd857ec3bf60cbb0b5d826ec3b761e0704c387aec2cce08877f148303c197e1f3f0edb824bc3abe1d4f57448280c93edfe298b81bd8a43e6e1f8f062c949543fb29aa130b97d8a6134a0b9d0aa9ba8a411ba16d30ac7831742ea61e770f67821150691ea29f964a47251b91ca2984d2a87259392fc290fd7824bc2e061f8f0422832b5af21fc29d5e48303c197e1db70eafa7f2568521d4f7a14e90c41349b42984008322463261593062d8596c12b60b0b06458262c2f160a4b0fa58572c3d161d4f192cab4845da208310fe8aea842d1209c9249687c842a119fc984d2b6f2463260c5b0b2d8256c16160c8b04c58572c3d1632590ea7821145da240aaede4c26953da2ebc984228753b57930b9d0aa985c0d9b9208dd0b5187a8c2b1e1e7765648764c17b61fdb1e7a82c2c19161761701073727e5928dc984d2aa724108a0cad2dcebe725fd22c11112fd91b5bf3930801064485cc43e624dbb0e9b6a7262aeed860e4e4c2e742eba1f5d0f9f85c0d23935e17065682b3b43930b9d0f68abb2416ba175d0fae87cfd6d420aced764c26954d921faf049785c0c3f1e084506569f30b4d930b9d0aa9acb242e068ac9046e85a8c2b1e6c4b6564c32b43d9d8ac9f164bcb26b09a094ed964c32fc3abee2c8c964f40843eade2c9e164a8b2675d6156ee164c5c0d6d4251f30f16874b55422157714f9b5844dd7609bb21f7977ec81320b4f2abe934bcf49a1f5b046d82b6c16161f0b0b4585d2c15561eab0ad5875ac18b61d5b0aed828ec1836155b0e9d823ade1c19f498f238551c197609bb045d8319c2a0e49f6eba4c2694106a81a104dd85dec2bf615470b538569c2f4e08171e20b45257292e3490ad787ebc10168e48f1a4cf3adba9216ef472460d2699c20bdb14249a8bbba930b9d0bae87f5c151e0a77173287d6c2db60b0b04c58742c3d96154b192cb6524159db9498ee28e913b29309a504228bb44c5f66f350f16856fc111a92a0e8a4c2a257c921fe56ec88229411921ded45c46f92615121d5305e285f141192256165246392615121d531d2282b143b8a0bc50be2823243e661d290a8e879cd9f128449065bb29262d1a91a10a9887d443a62099d05d6826b49022fb09798487dd415760bbb065d85aec2f761e070f6382b1c3cce6ccb055a8776412b21fd4c224c97d410020c890a7bac124150217e10ff09c1b4fa321696d824c313c134a08450ab4879bca7daad214b38887cc16de)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1dbb0b3390a445f99f8f98644826942aa60c715dbc82c243e9608cb066582c2c3e160c8b0f65854ac18d6086b057587c6c3a761f6b2af3a1de42b4a09250f12ae0842ba6084935e58558c3ada3312c3bcd4a9c64aa3052ddbcc26942aa60c710584aa6243e960ccb0f6282c2c191615d30fb58778dfaf1c37994b9885cd8af1fd7984d28589553122e014b107b5e6151208c9045285ea594921fe4dabcca5cdab4221733665859158af3540b04dd85dec2bf6e2e8ecbcdf5dd927199798b46a468562f209857804625e61802c1790bce6c5e61802179d1780826ec3d76c1798a838571c2cce45cadf3cc26ec3d7615070ae397efb5cf3ae890adb739e7f4f23c40c73cc20041912d9211768820c43fa2baa104e488104e799fa798aa799a2374f30c010bce87ffc2a8209e90af482e5c11ee0a2f0b57826bc2f5e0a6f0bc0821043bba083d6adc8280c85660a8904d28202d23d231930a978316c2cb6095b05858322c13160a4b0ae587a2d17720bad04d68213c3e5e21314b38822dc2d1a0ce904ec8781c120e15070583832ec2d7609bb0bdd87bec198e17e70fa385dec2f4e0bc71100854c43a621fd5055a82d543eea099110308267317739e39565c8779417ca084f1098af6e4116e70211bd0827637b73e9594b388bb44165e1f2f0fca82bb43b3ac2713401756e7e37242b304d285c4c101691e90a97ae8c513729689045b85a342c8aacb8c4dcdbc1dc971f1b98f1690acc134a080b48f498c8cb2d6152f05d6826b4109e1f2f0657b7c251c6239cd7c5896c8dc3229d39045b82f6c161615ab755c85f3c148af231715c7aae610021ef13add821c418e2098105bc82c848d95e2b985228c4943c0e1507065d826ec3df6177b0aa38e8e35973f23104d285c4c101691e90a97a92e59271e4b9da3882cbb49730ce9368e8213c116e09bb74ac8541c165ef3395a38722e62f3a1d53061187ecc3f7a0cc2c85cc30dd65d1e0b98507a2ce341730ce90b9b702e611e26760c05cd582c3fc9ff398e98854c458c6689d38df7bce617f666890bdd8285cb799f739a8cc823bb6e7321314e9c75ce63ffe91e90b9f79ce63aa60c230a8587ccc7a320b16dd9cc200419120bb10fd8b6c241091cb398585856ab16731713649c7cce614061ed8d99cc5e7496561d52c99cc26942aca6cdcd19cd7174a279c339840082a05a3d1fd39840085a0523d20c0ece9cc5cb4b8ba0888d69cd55f5b5d2090d38c89e9347ca61f5b046db218416161f0b0a958576c1476092b060d8276df511c93984d2a38e415d215970bbb830bc3c5e0baf0637a47a41016152f2fcba78e62d1a6f07045bba564109d8e39840082694173af9d90f4085ba43dd2099705bb87f3c2c5e15af0fd7824042e02165d0eaea47a41016092f7fec8280c3f1e08452a05826ec2bf60817064482a242b9e98390b1d824ec3e16098b053582f2c4d461f25055282f3c11922cd513a4660e62aa61d533286879cc3b86d711134e82f3c144a1de30e82b53a4cd9a166affecc269523421f370ebc87e3c108a15697968822b42e5a596d5110874bc3c1a7a4d76ec82c2c14960ceb040d87d6c172a08a30651a17642c76093b0ae787c2c13161eeb05e582754cfea15f5043a9f463dbb31d53051d8573c922209bb040b914342aa615d31136879cc4d3985d9bb868554bf3b3e2d9696cbc76593b209b72265879bb93b391e93265876dbe3b309a50f68875e4134a080b796c855a555b291e90f9f87d5c181e0cbf0f8fbeb655d123193062d8256c1616098b052587a2c5da2f460fd6cc7834c8d609bb49749647c8b6daad9861f906a4b09a1d5ef96cc253d23d21d4ee96cc205523d20b5ef16cc20d5d9b1a2d9860085e74122a15156cac6f3662a3e1f9f0b2fbe363d9b309a5065ca236414ae151f0e8f87e7c2cbe080b0b27bb8443af2f8d984d2821142ad2c1a122bd8c64c6322176ac46cc2004191209a576ac85a042e621f31045882e242fee0a8f0ac782c041016157779cc82115834291a105018580c63261d372a058316c14b61d790ab4826ec16161f0b49c485dac3a560a6b05b5822b42e5a0a930bcc8243c3a1e50c1057b87c94ededed598600826942f3af159040a824542a2a1d570fef858fd8c42080b0aa7ba565b2b315b73f348b8e3d2b309a50ebc85c342ad2ad20f8acc2694173a1553592c85d742f061f830feb8202d23420a770ebc82b3c134a08450ab4b06841406a2212cb69502c3c1a15bf04dd87c8db63217a70fad85b6c1616098b0e858552db291b25984008322526329459054085f843fc216974e2c9ae443e2d9c5984d2875e568b21e0d0b86b4c2419adb459f2e0aa884fa31945984d2a4e64129e080b69cc875e5e732a2212cb687834169ec3a960d08280c6326540b052d8596c13761f0b0645857ec2a8e0c2b0ae58c964af2e0c4f32ec8200419120a890424989843a5216510e8882324b35a1fc50e9087f94144a16a5374a856a3e73362b30f81b0683a73391a10b9b64e672532c39948d0826db87330c890544826942aa61d530405821158342319305018296c2cb61f0b064585cec2b961e3b48d09502c137615fb0aa38205c196e59c70424874a411921fc50ff2828959531a199864482a242aa61d5318c98296c2cb61f0b064585cec2b961e3b48d09502c196e09bb0afd8551c102e59c70424874a411921fc50ff2b2a663e4a16a5055b87ccca84e45f2c94cc26943da21d790ab48743410020b9d624c83054142a16150f0a854043e020a5d0aae90b351aa2a49985dab4c23893309a55110965b56632491104dd857ec140e15470bd38205dda425eef04228280c63268a21062d8596c12b60b0b06458262c2f160a4b0fa58572c3d169709176885afc10621fd15d50929bc56aa17eeed8cc7b2c2b960b0b06458292c11162ed156506cc66b2daed210eb764c66134a0b9d0aa9823742d461ea304d1858dc12ba1ecf04058211583420a030f8197f354442540b48d082efc3c1a09bb0f3b857ec140e1f070b438561c2a8e15a70bd382b9c102e) (ReplayFast.packedGroup 6 0xae890501b1a93234b09a50fd2859942aca31457410828ec3c76093b05858322c1316178b0fa58222c17968e78cb52c560dde72400b6352f53e4b79a1d532b05925f5071209530f2982d8cb5c18aa58afd8551c102e0a8904d28754c3ffe08ef0ee287f94144a16a5055287d943e6608c90459add43e94be4a54a5282cfba94b6ccb44bc652970f8a08cef252e1294113ec4a5c3e28793b094b3ceb5292878355e4aa0a504c282695214a084505c28293d10a2c3a8c852c242d0f8aff24d052f7c9412169bc57f92c79159cf28b38ef92e40c4faee16454a2c6bc97ca4ac325719285b942bca0be50f05888042fce1fe7040b832ec2d7609bb0f038321c16ce09870f5d8599c3a9eb6255c309d75bc64b1645459c68c961406f384e192c779419d23c410ea7876dc3df615fb5c30832ec13760a030f0387aec2cced624f292faf241349a525e412a1f14134a08457c12824fd024a1db70674a72a4abde476322db888041406f385705c8291417dd812584d2855a5cc4a1de556a2826ec3d7615070b33b10c56c4b0a036b12fce1493ee0beef312f10c415120a034b388c64de70a153f062d8596c12b60bef057682c2c1916098b052285e2c14961f4b0ae587a2d2e122ed10e9fa2ce444022ca1050b824742f761d0d05fd820c43fa208c90664aea83f04be9590edb833a5d04998258b33927dbd04b35d30b22b82e3904bb0250ef2b1f143a9db025c8128753ba04b0a0344e2640962c8aa220f012c7ffc3bbe0b5f43e28553bff8b15b7067495f2bbf8b0a890ea9831b414da0877067485a359f0adcc50b4e65f16111aa270f3e2c5c35ad8a2e64e3e2dd6355a8987c584d2821153789bbc5c59c99a2478819bc5860085e758b8a09150a8a85c7c13be1fdf0b1f826956b8a0ce91e20856dc3df61d79065d87b1cfa5616b50f068280d5cf1b5c584d2a8b658c421d790ab4ac5138b8b09a578e28257c15fe080b4818b06841406164544e2ff3a51671f1c584d282e742aa6cd45656285e0c3f0614ff4d62829dc3af215691e75a40c4b2da15bf0b8687c8dad8b1f5b0b6d82c2c13161d0b0f658552d8241bac584ddb6b163d764ef6cd62c269419d2080b4cbc72b16151209a50ea9be31418da0a6d66628202dd98a0877206fb3e15b98b1da74e62d3504d995ecc584d2875e5df09ccc584d2831a419d27ced043b87834111a1d790f5fb6485c651f8c5dda28f3ad20629f452cb6b06841406e0c574acbce142fde0a4549cc7831617ca220179c28205dd2b209bb40d085fbb3e8bd745459c82fcc4402c1a1040b8280ce815d74584d2829141016c1a14cbc8280de70a0ab6dda2c26943af20b6505d2acd13568b1de506748f10514620cb6d9a2f7514196e4cef41a28779514623c40c1a2f06841406164550cc7751619d29978cea2d44f42f623d64d6a2c5f94da39cd4585448754c3e92174504628331418be164904a4820cc2c6609a568a287adc3af2156958a282a7c111aec44d8a2c5c35da41d145867485a35848a81b10b37a3914d9960c670f33832ec2f761d7b05dd8ef331c8baa45045d82aed14420cbb0b5d82f94194e1da704d3856743b3a1d1d452282fb3548b3bcd1c70a25e3148b179d045d82eec197617bb0f638799c9d99c245f62282ed42c8a76052ac677116160a51490e827b1171a120a9ed622c2a243aa60c6d05368277c39fe16ff059f87c0c63260c5b052d8596c3cb6095b058587c2c1916168b04c587d2c17b60a6b0ae5878ec2f561e8b1098a3e159f0a087777c2fa565cd0a1ebee7c2c5a35b7098f858aa9878b4135a0bad0abf821fc3de21fe3519cbe3e5cc421792edc2e49c43b4e17a7065d826ec11768978f9c2c3225660a1e2d0f818c64c2c0615030b96822b43d260a93062d8296c2cb61e5b04ad82c2c3e160c8b0b458262c2f160a4b0fa587eac2ed6153b0e95829ac3c36085b0ae5878ec2f561e8b1098832e5de0a82850bb882bc411e232550424b8a14c34eca855342825dc2b6e1db705dbb9a16111a8d08d342c33a5740ac6214cbc854fc127e16450546bf3a4ee95ca858bce830f4147a1dbf045fbf2857fe1e28584d2856942d8a2834c142c2004134af4850ad282c143e0a5ea90bcc82c842a11f485840083224134a15530fff87d94124a1e250ae9858741092888505d885424df0a7d16c442c200419120b79286085e650d420b210f50854243b921db304918288c1419ef05864482695d2b22ed1558294edd360a1f650f12aece410920b7904e4943050d421dd0cd82c26942b4af304d582c200415e208f1344b7cc16d93a53b6d982c2004191209a518c98540c18b60a5b0b2d8796c12b60b0b0f858322c2d16098b0fa585f2c2ed6171b0f6d82f6c2a760a6b0f0d8216c2b961feb0f1d85eac16361e8b1098b701415e21ef1047882604131a08490ed8944f41982b6050fb2a17e4138a1fc90b26b9be36c0b09a50aa985694124a1e05157e8574c15661792dd02c5e743aa61e3d0ad18768c174617a304ee85f7417a60c3304bf87dfc157e09770b5685a355d01dc05840083224134a15530fff87c2416121f4104c082c842a42dff90ad2824943c4a15d3042482ec43b920b79286087f8c3e26161d0ed99869c12460a23441083033000b21930e9f965b42d7ddff9c2fc8c0533ff3168d7e74b0de35ff308010644826942aa60c71058487d2c11960ccb058587c2c19161ecb0415854ac18d60c5b051d87f2c10d60aeb0f8d874ec3ed633652af3b97e42b4a09250f12b6be42ba6084935e5875b42ac664170aa687b043b29e5f986448269539f21552c2fcc3224134a155318c98316c14b6165b058587c2c19161f4b0bb582f6c14d615cb0f1d87d945c0216c50ae98fa4c1091eef998c98296c3cb61f0b0b45829ac2f560b797d7c79be62aa615d30eb18778c2f25faf98f7887f8c6341daf98638ae08335f316a70ad385e9c102e15310e9888805daf20c490b148ac2dbb21c2f99c49b568444026ccb0b22b0de339f31f6517008c14c2d8a15d343509e05c1091d4f9840b8305c1376)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc890fff83204150217e10ff08325c2cae0bd7524cb48c4e13ae5c10501ac5e50f4a9c590b4b684d62cced4a4e09ac26943ffe1e0d631a82cc4192e1f770afb87fdc191e1e8f05c785a34166e1d797632875db8c6b0c010544826943aa61fff6032b0b543af21e656472a4b55b5aa17d70bcf831dc11de0c8d0b22b3d5412321dc5264592445f5aa400b04dd85dec2d0e15870aa387d9c15ced035051882a443d221d41046482964154a1e790ff2873cdabaaafd4e81ac300415120cd10468830c411921d4159eabfb5412e21e551c146bf5618020a890ea9828c415221e910ea08232414b2d6d50f3c8781c120e1cf3065d85aec3e661d870fc382eccd2d9b3d58fdd821ec18f60cbb0b5d826ec18ce09070b439b32c780209d8f6eac754c14621e7930b9873cc2c72dd90eaeac30041512179d0ea98308c3e667e99041285ecd9daa404504648750419a2d6d50bf8879e43c0e0823065d82ff494c181d5852c983a3fdab1d53061187f159daa53a90bd98330b9dab0c010fe287a44808a6bf8eb6ac3004154a0cd1051882a445f6a63f2fd6ac2eed8d128a20ed6ac5a34112e1f3704db87c5c3a6e1eb7053bbe3142e6d92d58fff82e7c2d1a16b6e16ac26943ffe94d504a28295c3cae1fcf05cf85a34101616b70b27a40c579b194d584d287ffd61cac8e5747287bfc17ae17d7044787abc2f3e15df063b83234101609bf7e8ab619411f21fff0667859159eaa400b5baa884c48b5a49fce7aac57edcb221dfafbaac7c0d5a71b7558fff82d642c8a8315050fa06841376177b0afd87c1c2d0e15870aa387d9c15ce081776ca9c645a182324b6374955f5b5d20c7f0fad8236c15b60b0b0f8585a2c10561d6b0ab58306c2ab608eb0544826942aa61d53065c87c9418b2d4550fb2ad95416a608b30b9287ccc3a5208c905e2875c43fca1cf30f3c831e418621fd9048c85b6530c2bd9504836d95618020a890bce8554c3aa61fff06118574c3ce65a69187687ccc1992172d0be28232411de8aa50ebf83344101217b30518879e4c7e640453d8f8208c3c0e8a2105fe832ec94c21d40ea2ac26942aa61d530fff82b142b4a1fe5389f875fd4f2a15d30f39b9ce42f660c01054485e743ffe0c23047785714123208b92022833242db20c3104648781c3cf20809065d8208c11760a7b64b269e5619120a8904d28754c3ffe08b304e287ccc11de08490e79824643a521e790b6c82324186209070eb8a61857b2b16bb645c87e1c1809ed958644826942aa61d5305018c64c18b60a5b0b2d82c2c3e160c8b0bc5825ac2ed6081b0fad854ec185615cb7a4a82b142b4a1f25062c87f943bb21e07065d822ec14f60c473905b6a5411660b4304e2856cc3e661f23042496da429e609f50afa9c6b43d09da95860082a242f3a15530ea987ffc184615d30f39b9ce42f6608ef0ae2822e4808a0cc906188750411921e790bf8a25941045f49584d287d94144a0c010544826942f3a15530ea987ffc18460cb9062c87764ac161e07048387f94197616bb045d8311ce4161f875d8a8574c3ce60b25739c8e9042f660cc90464823bc19a240450f3c87504104617f10efe87a13762b0a890aa987ffc16a67edf7f50831fc3a5208ef0464875c43d220c05645ca6183062b0a05468a7f45614761e3b05858322c3eb6165b18c9955f31a2b080104d2ac054158a15a5630a82c2c3a161ecb0a9582aac3d5615ab062d82cec16f2319368608c92caafa08db056d87c2c2d160b4b060d8276c11d6530f238793734172609c50bf1881742f320a010590879c51dd1c61585448754c3ffe0c2304b585dac3eb6557d0501823bc12322fcd05ec826ec3c0e09070afd85a1c2b0e1f670b8b832ec2d761d870a7d87e1c3ef249213e90b22e411724045061887a4456b20b71046482965154a0ce305528542c39e61e78d80ac2004151209a50aa98754c3ffea1e5058587d2c2f96096b0bb5833ac10361f5b0a9d87d94aafa0a250f12824941406150318c98574ca8160a5b0b2d8796c12b608b305a19fb7c13761f0b064585a2c13161f230bbd857ec140e0817054d8572c16361e8b0f999869c74821e8d0477a2a943d261f1305598332514420af3157e8232413020b955cd489794cfaa1d7f04fa82f3343cb0a8904d28754c3ffe1ecb0ad5831ac18b61d5b05bc8c64da182557d3f65831fc11b60adb0b9687c2c2d161d7f0ab5874ec11d61f6530d3828943c4a092504498e904a02229030664822cc2afa09c30477931c43b8a09bb2645857ec140e1587455287ccc11920af30e798334410d21e790bb882264a181e8e58b468225d0f49c8e58fff857fc2d1a1e76d872c2e743ffe1ed177b28237419ba1637049b8563dbecb15ff43e287b3bdecb1fff4bb28765c105e1eaf481885915b2f1976584008322530ca9365054085f843fc21fd772e0ad1643e063193062d82c2c3b160a4b670864d96100209a505ce87ffddcca0c15050a858543c2a0bf7058f8577c17be15010f80829742aba088d040585d7c134a094f0ab48211557a20a030b22bc59392cb1d4144b2c2ff410c1f165f0b28f1042bf6fe650efd78596ac9a2201040b8305dfccb09bb0edd879bc2cce8390f732c26943ffec665054787bfd99d2088d0405856fdcf8a0acee332c26943ffedc6504fb8223c1016157704228591578ca3c410afd877ec13761dbb0b338bf34d996eca10a7b6f197a04ac1a0ee32fd294e592ec658400826942ad2ae8918c98316c2cb6095b05858322c13160a4b0ae587a2d0141d86584228333b30cb09a50fff82f84152e0b570beb830dc111a080b056bba5643d2dc065860082a25df4a0c110b08879154f41efa58fffb9e94128a165704fb820bc163ec4a50bcf79e97574a090b0f22aef130f4b1f3704db87c5c3a6e1e77053bbd293574b09a50fff87bfc2bfe0bd7044787abc173e15df0f22a5a9418ee1d7978d285f942b0653613730826ec102e6da904a98794c3aa6b33905b18319c3e660cbb0b098781c17b29c210eec726963de2152d57fc7c696e592) (ReplayFast.packedGroup 6 0x156f6066b83362c8a44cad066e47a43b6dc0cd8af282f95c551ff4dc8f48303c16be089f0a9787cfc3eae8b4d63a6876dc19d209a504229e874c485c74d84d2855a5569a377d10c98202c108adbb0d5a6f10c4d3ce9338c5a6c2694598a080b55d474d3618020a890fff829042c820be10608828442c220a970f2b85f5c186e09370a9bad1343c5ab24d48f48269411ae09ad05d68275c3d2e16d7040582114b64639cd4f50b7c2417b60c3b05858262c2b560c6b0b65ba6256e7208970674858c43af6177b065d826ec3d0e864d755c8315c148ad3a0c326c2694174a1f972488985cc19ca0c57043c87f8c11323052d926c26943c1abc4d046b85a34112e1e970ebcaba23789b944d334a82b5b389b0897462685a35989b91e9046b6313723d2e9f5046b6d13723d2bc0d046b65136151a90b9044b69136134ab04d0bab85fdc101e083f0f1f82d7dc04a0bad0aa7bca3419bdb04d84d2b7e342e1e168f0607af034175a157779468243bbf1b0a891e75a3a24b23ae78d0ea48263c141e1d7772c6af033cf1b171363c669e363f5af4a4e3c6eae3411ae08bf055f82cfde94ae58d55d46ae37fb1a1e970467a0e343c5aea8d1c298793cfdda0985474660e362d9ebc0cfec6c2a252d12e58d62c6b2835ab1af4a50b3b833a42c8ab28ceac6c754c1266fbf4f2c6c78b55d19a58d8fd6af0338b1b1749051baf033f31b1fff04d78777c134a080b48f496474e592084520f6a58343c5a6911296f686362aa6557d7e8a9077c11b615d30f85874ecfdbdae8d84d282115f5198e8ddb4699a545989b68dc8f4aaea470a67eed04e7b0ea499de0c4efd46f430410a6377d2c608864bd51b09a505d6859fc2d9ef28d8422b4303651b09a50bce8754d2c1a8e0d05218790c3a660b330519a47a4117ea20d530685b3c426208456860859fc197229735c8685b94aafaf7557e8a90264f49adae90fad8236c19b60adb058587c2c1916168b042585d2c2a5615ab0bf58756c16760c1b04ed874ec115608eb4d868587c983a1e8704c3832ec2d761d7b055d889cb361b0c8904d282e74fd96172d6f069327416f2cd0d066487bb41092205d4938878957c1a17ed0a7e99e24ecd1cd0d854496ca413761ebb7c86875ec19761efb0f4398ca41191f90d9de682bbb721bf9f10ece85674983a1eed0b0f82a24fd96172d05bf8247411921efb065d875ec5afa0aeedf06f02e41349de0d84d28554c2ba67ca104929baa31c1bd60d0b7fa47a5e949d60dc8f4a18332c1bd739041aae8334c1b860d7106859db0c1bf4a55e0682afb741b1fff04ff877fc11fe9bf50b9f728363ffe179f052f8557dea69d20d8bbd857ec6819e20d8b86bf033441b1e0d0b46859ddf81bec650b676f036134a1d530fffa6fd4154615330f1b854dc3b1e178f04378797c147e0bff0effbefd43af23ceb6406822350fea17bee406f403418d21de563fa8273ba01b09a543fa85efdbfea0be504e7855a43a1ac720effae5fd4130a0a45048f8273d464ad48904bf82bb5c78197f584d28273c2ad2c7f58e86ad2830febe95904e77efd612ee168d0674b670337eb09a50fffb04d52bea0945052b8795c2bee1fcf0a8f82e7c3f3e165f56fa875e416caab454cbc85adb5beb09a569188202d32f216b77c6c8593b2beb0b9d0fffba7d411ba0cdd0b1b824dc2b1e0b8f6fb27a7d6173a1fff40fa85d743eba1fd7061b82a3c3d1e1eff43e282b3b03eb09a50405826943ffe9a750ebc87995b5ea17d7064785e7c18ee08ef669a826ec2ef615fb20059e7cccb41daf5860082a25f2eaa8f50608828442c220b490fcb8225c3c624cef0674875ec16f6177b0fbd832ec2d7609bb0edd87a1c18ce08e705438571c92221fa7366587ad4136a0ce50f72acdd57a6a159cd47aff5d561ea0ce9059baad1361eb0a894812829243c921cf7059b933bc2c8a491104dd85dec2d0e15470b538569c2f4e31610a98856750eeaab7532088ba330eeb1d53240882fb43fca0c730bdc8a33356eb1d530bd38205c99963160d9bac5e7418f20cd90b2c82ce410fa1d3cc1bad8f2c136dfd7585448754c3bee164904a4820cc2c661eb70b37b34d419d209bb472285decd9966c6d1de67e5d6176aa97504ab877dc105ee308d4bae85d419d21f170e9b826dc3e6e0897059baed1342ebbe75524c873dd2d620b36df3ac300415120c110508858443f2e08972810875ec16f6177b065d85aec13761e87063382a1c2a0e55d2cd3ac300415121fff783a82f8418220a110f0882a5c3b2e0b570beb876042c8a1e9704d28211588eac9b504dd85dec144e1e314b188225c2dae156961c4711d615aee959044b878c43af6177b065d826ec18ceb7356d5a7c1d63ffe953575da8223c191e1eaf0bcf8577d9a6a09bb0bbd857ec134a1fff7bdab61957511f7b58fff826fc199e1fff74ac831dc80161fff7b9c7eed63de21fe3777c905a4a181ebb5860082a25066a0b310558826c42a921f770ffb82e041492a1b50f07859143aee09a5042285c4d68e20a0318c98596c191615cb1098ac6d42a1e9671059b833a5936a09bb0bbd9408439edc9b58a838571c2ccee088d8dac2bb43f2a1f4d2276826d3436b0bb57f5a833a5cd69feb5cb5a888042fce0cbb0f3d875ec3aeee959059b874c499de0b90cb5af1ad5cd6b0b3774ac875db8d6b09a53139a6ad4121a80b4ed5adb32d61699ab585018c64c14b6165b0f858322c2e761e3b0b228754de96ab73504dd825ec2ef61547040b8c5843a6216ed28a982e43e96b1553585a826ec2a8e16a70bd38c5842b3a481105f685fb43fca08b30f92828942ba6476f0b7b6c2d62f3a08c70ae38bf34136a1e7d05aa602d6b23a1d7720f68543db5d26e670b22adcd4137608176d9a6dcd62f3a15070ae38599cd9961eb504da8776414aa5ccaed9ac754c2a8e17a718b0856742dda1f330f3985a943c3a1fe5058785cb47de58335fa9ab48c51a69bd358bce8754c184609f305fe8208b9a6b1ebb509a634d6845ae324fa9ac27dc105e0b1f7a52654d61002)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe19d8501859155d3abe9d444e822bb7d3b0acd0b96af035ad3aaf88d74ec269418d215690f9bb03b52341d69d86448554c2c8aa2ad5ac8b32743de21fe32860831ac14d61e6b058587c2c13161f4b05ed8272c2c76099b058485e4c2f62178d063182124179a0c1d0ae973276179eb49d0b46a2eb3693be6ed0f9b752763ffec89d0eff82f5c2f3e1ddf0b9f82d65781a1e2d0b22aa27712dad5ece44ec2d65e139889d84d6af033e13b08010644b54742fc21fe10b2b8755c3c6e1f57478e87c5c19d2168d31e5b3c76135ac2f8c78ec26942ad2b4590b868335d2f8a09ad421887b5c2c063193052d8796c3e16168b0e95829ac2f561645047ca8ab56b220b790bcb8771412322fcd04dd8551d72921fe5042b82895ddf21fe36e2275476134a179d0ea9a84743c7a1533055fba4742ad2d61d43067a47612ee0ce90b46bb2a43c5ab56d415682915464a091ed08ee32b43c5ae8ed0b2d8322c2b9621316b0eba8743bca0ce95066856dd12d9d61d8f16a0ab5d1da9671062d8256c6efa0b0b04c5aeeb44325ea1dc20e830042f3abc1d0620857743fbae0253f34856dc3c5a82ad5192a04b3783be4a50f16a0ab41406a3250b22b57b417dea41d04dd87aec2a0e9824d20ec205c4402a2c8c20ec2a242aa61d530ba287d14118a171f044fb28343d6e0bad04d6878b42d1a1e9f0acfa0ab5d1da0a030b018316c14b6165b0f2d82c2c3e160c8b0b4582f6c3a560a6b05b5878ec2f56a6ad05bc85915c7da09ef777c87f8db88abd915f06bb0842ba5e3edc0d0971cc1376177b0e988b18c3c0e0907065d85aec188e2b590f2c95ccc1909d5ed840082e743ffe9ced53768577c3e02155d04db826b415be0cb96d62826ec102e220168f6c23e52ddaa8ed0af782a6c3d36099b0f7887f8c3e16168b04c5876ac2e561e6b05bc85e64a18196ed8502b9bb63a1afd28d376e0ab5d1da0c5b0b2d8256c16160c8b04c58292c3e9615cb0f45884c5b9da09ad5192a0bb5545a0ab6c176fa5652ce297094002773b63ffeffacce76c7b443ffe08f967aab564521da213104e58572c3e160c8b054d8596dd1da15df04d6bd5b551d9e8ed98c9a0ab351db080105ce828543c2a0adf70d0857bb21db1fff40768577d81db09ad65d6603b7055a0a0318c98316c2cb60b0b0645878edd6dad76d04d6a7fe3aedb1fff6d62826ecac16177b7744826fd8c2a340d7d6a823bbd6db1fff0502a06853e9209bb0bbd85a1c2b0e1f670573bd5b418b2ee890eec826fc3c0e090d065dbb6541176340cfab6ed645d399b56d8bce8754c2b4617a30f1b8763c3cbe0a3f04e7a0ab414061eef048c909ccfa41896d84d28754c3ffe0c696b36824cc3c6e1d8f0f2f828fc3bfe09cf5e06833a4175a1e2d04bb825fd0ee282aceb36c26943ffea26d0aeb85c3c3b3e1edf047f8233de94a0ce905d6826b410160845043b821fc2afe96716dd8689b6134a1fff5e06878b588da09450b2b827dc163e179f0f27833a4175a0845415687add2ce21e9ee236c7ffd70daa2ad04476e1b63ffee86d515682e7bd0db09a50fffa8ab417ae15df0667afeb4143e1d850fffb3d548016ffaddbd6831db7f5b09a50fffa0684137615fb2005831dc108ab7adc156a59c4632652df062d8256c1616098b5dd6c292c3e961e8b4b847aeb7975aabadd1d6829db975b168d70e662eb6151281a14fa4826ec2ef615fb4d7c68eb6134a15690e868b9943eb6284933eb676b6121aa18cf6d6c75ed398a220ae6d6c2694139e08cf0f278553c129e1e970ebbaf03410161e2d04d68313d206289ad0b9b85a35839989ad8b22ad64412322fcd04dd8551d7292264b1a48a26441406319305ec8316c3c0e09070585832ec2d760bdb0ec387e1da841a6ad862d8596c3cb60b0b064585a2c3c561fab05ed878ec2f56ea20f956c548d2349b2ad841aa9633a55b0bb50b86bd333c55bfca176c468ab79eaa3c40e156c78b5781982ad84d2821150959bcade656a9e33b95bd7397f66a7e85ab81acadeac896f33995b1fad7012632b7c04af4a4fa56c7ffc2e7e0b5f045f82cfc141e0abf5e66612b6134a17130405a47a4b2d663237016bc2b4157efeccf856c26942f3a1d534696878f42b461da305d185e8c2a66872d74ac8bb442ad2f271511885efc9c8e164504bf8247cfefab5c123e661cb612ee0ce90b46af034135a0bad0fbf825fdbe12f9312d91a54c417b60b0b0ad5baae4123e0a453fbe8291c2c8e16bb04dd82aeda4198d2d860085e757c5a171f0620857743fbae02504d682eb42dbe0cdf6f84b6ec5f2625b234a98b86442b6e0bdb067482c2c2b56eab94096c77bc148a2ff8df16f9294135a0bad4916a88c43f6e1eb70bdbb7c25f2625b234a9882f6c161615ab755c82adc148a81a11074aa8b7034209bb0aa38205c4402b949065b648b615121d53067485a3585f21f45046283314129216330acf87a7dbe12f9312d91a54c417b60b0b0ad5baae413de0a4540d0826ec2ef615870573854c418b20c7904689ec7c6c8a34c4f016c554c3ffe1dff0bcf8777dae72f429063bbcf35741ab5cd062d8596c16160c8b0fad82f6c3c760c530429b2f34a5be0c630b228574c3bc6f5cce5e6c7ffc3fc695ccf9e6ee8356b9a8dcd0fad8336c16160c8b0fed8314c10a6edcd362e94b7bdb9b0b9d1aba8598c70f98dcd8b22a1733eb9ba5cd050f6d7363bcacf55200565736143e164552e6e06841376f9ccc2e6eeb15f39b1fff7744955f4137d99cd851bb4d33d39b81a11ab0a06841376177b0aa385a9c2b4ed148f0e6f5684d9969ff8e0e6c313c99deb578ff66c269523d20b5f045f8227c167e152f0fabaf3343af2156f0edb833a48b6ed4cd064eb8333f59b0c7104b18314c17b617db061d82c2c3e16098b0ad5821ac2d9615f90efc82c2467460af12d656f337c94ad4cd45a68783568c20a8d049fbd3378dd276396fc6753363c5aa4cd7266e47a43e3da4cd84d2bfd343af2a8cd4c668227d919998cda0a587add9199a8cdf88882d7b919ba0cd06749052c2a5e) (ReplayFast.packedGroup 6 0x67f35f7e832ec3af60c87676a82ce411920ad904fd8c12c2d760986cafec2a2593fa0cbb0f7d87a1c2cf20c7906188334415b269b570f4727f618021d7b06438791c3fcac1fd0b9ca07542db1c1fd86008546412726bf8df7ec2a243df61e8704648c12c3d220ad970f47dbf63ffebafd0eeb87c3c13be08ff0b7fa1bf7bf8afafdc8f482cfb75fb1fff757ea6bf63bbe960cf57ec3005dcfa0c01697e859042a6e9c4ce97ec30042f3a9cfd517ec24542a2a171f0f1fbff14106ad2d8ce7ee47a5781a089f667ec5c4c157e156f0edb833a59352c938f27ec7ffd82faa8fd4c7e82e0c186e1e8f7f3e663f71e7a0a03647e6a3f639fece7ce47ec300561fa094140be6c3f6134a179d0ea987ffd4afa0a3d05218790c16660a3704ff8f3ad23d2084518c9822fde70a165b0b0f8322c2b96213179bea2df5bcfacb7d0b3baf5f47a922700e5bec7435d8c98b7d8f06a4df3e6fb17e572beb0df526fb168d7e50ad4842cedc37df632859dd6afabd7d8600bfce42ef609bb0a838571c3bb2ef811d006d5f6157616bb04c393073cafb090d6542695f62e2609a50fffaa5f42fae080b48f482115ab39a97d860082694101691e9042287c0de13a08d70b20af03382fb0baf5d3c605f6131eae7cff3ec2ffdf77a1efeef3ec30057cf2ad44f73ec25055cfb91e94b3e739f63ffe1dd70f87823fc2dfee67ccb3eef034141de67de53e8575c2e1e0aaf0f6f8277c29fe0aff48f4bf8f41349ca7d8400bf1f43d020b770b1787ebd23d2092f0fc7acab5f979fc7d85ce8554d7f7a08dd0b5187a8c2c6e158f04af858fdc8fa91e9065f791f6134a08350405af0343c5a09ad1a2987b3c2efe08450bc982f6c18760b0b04c58742c2d96e9890f3bb239419d2c2f8dfdec20052f7a088105408755d23d21f5752c682694101699dccbdec2e75d77a175d054782b3df77b91e90f9fbf2f43f5a87c4f5deff6f413ee0b1f479e8793d23d209a5044faf2b410161f030422a8473fb7badbd041abf4e523d21703779e6b6f610020c8970de85a042e621f310bfb8780416020c0f479e855dc134a084505ac981b43b161f4b615682694eda20b090ab485783c37b09a56f5e8205416bebcad0405ad973bd7b80bd515e8757c3a9e0b5904d28202da579b6bd9768831842e160a8b0f8585a2c3a560a6b0bd58c95450299abdabc89062c3e96cb3905bc62af6134a156962c487d93a57b09a50b8982115aa39a2bdde5ea9e359b5afcbd9e75be973797b080104d282e743e02155d425e82fcc17ca090b0f81b36b4108a9bf50f16aa273097b09a55e06878b43f5a09ad04a782b7c108a080b0f81a82f4136e0ce90b22b57b3417b0cb90b22b47b3017b8f3d0eaf826941016943d66d67bcf6134a080b4a1e8253b1e7b1fff591ebc8f5667a0b31064b87ddc191e098f059ba6cf5b9d20a0ecd9ec20d59b5a09a50ab4b10c43a1a91a4d99ec26943ffecd3d05bb858bc155e1eaf0ed7a47a4125ebc0d0fd6ae8f43f1dcd3df29e820dc2d1e09a50b678202d2879e53d8fffaa4f417ae088f6c9e831db727b08355e06764f63ffe0ccf0e86aba23527b09a56f1e8575c2e1e09df0b7f821dd7c7a1e2d7f66820d5fc7b080b601e6f8f7b9d2f4a4ef1ec2004191209a5431e85cc43e6217f70e9b8202d23d2fd395e06878b4e96d863def18a47a5b479ba3d8405be973b47b09a57a56b28f42aca97dce51ec26941016fcdcf91ec7b45c479b23d854485d243b2e99ccf11ecf3ac134a1fff461e82cc42e1e088f48f48303c2d1a5e0146ee630f7487a0c970fbb875dd287b09a50422bf373487b1d530fffb20f43a6609ff48f4822fc2d1a5c1d46ee720f63ffebfdd0aeb82abc13be08ff0b7fa47a5807b0b3f0467a9e35f4b9bfdd84d2b6f751bba779504d2a9f7463ded7dd48f4bd2b3afbb08354beec5c4df4bacdacd3eec7ffdae7208350b89aef77f4ba0cceedeec7ffc3c1ae5c14eeeb4f75ae720c8d7cc6826fba7bb168d0546bf775b95a1e2d696ca3833fbbb093f63749d8e548999ddd8fff87abd23d2168d0497637778bbae9dd05bb876bd23d217137d2e87e3b8bbb08010440820dc2e2691e94ceefe9742d2de9dde4ee85fddf9b9c9dd84d287ffdc5ba1e2d20a5965ad79bafcdd04fb8223c2d1e1d8f444e833a4175a1d0f04878b24cdc825b230532a4b74649673b714b9885cd15ba346d0ebd832ec3df616453600b32a315bb08bb065d875eca04214f6c96ee76b42c1de2ddfe6e85a3d23d2bc0d5e6e7f3762e269cdcde6ec5c4dfa729cdd8fffa0374102a1ff7058f87b7c2bbe17df051fb03743da20ce94c6e820d593a2150d3448663763abe168d444e8253c15be172d05aca0dd4175ad5ed0522ad44381bbabd104db603762f3a1d530fffa47a56cbaad5d061e8790c131e09ff045f85b3d76ba16776956b5225c55a0bad0b3f6ed7619d2168d49ae82dfc135aed890486977ecbdc2324b532e64d762e5ac35d32bebb62386bb0bad0b3f9010c3b7e0aef0ee282464e055ad5dc6ae8283dccb98d5d8fffb5574191ef65ceaaec30041512f65d66d685ac43d621d490bc7af0343c5a0bad04d698c8cb2d6150f0587be4c4b6465d1d6f848591417b60b0b0ad5baae42dee0c593afc8311db7420a46fb2efe9758cb9b65d8407820fdf4ba154ef32efe9743a9da65de374bf6338cbb1fff66d68333bf4bb0a8904d28754c3ffe084569ce831b42cda15d705578277c11fe14ff0b7f87f4c167ef4a50f16826b4175a157f043fb7e74c6465b236a44b8644b2d6df093308be4c56e720bdb043b82c2c19d215ab755c8307c148a81a104dd85dec144e1f6775ce8260c3e6a557d2ab187afbbf3b0a0318c9ab11418b6095b060f82c2c13160a450fa587a2dd3120877067485a35034209bb0bbdbae7618b21dd90f03832ec11763bcd0fb774e76173a1fff6ace87d743fae0c5f0fef82ffc3dfe1f3f4de2878b4135a164555d6833a5d759d59d840082e743ffed49d0b7487ba4132e082f0b1787abc10de092f70ceaf0343c5a16455156ad6444f79))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0xa4c384d287ffc3b5a15830bd6875fc18fe0ccf5ea1831dc3af21569479ebcab544daacad065c82a24134a1d530fff90f74137615fb0f838551c102eeb430ec28287ccb6a1f250fec87f94178a17c5046487ccc3c268d88f5a1e02e43aa61fff051287c942d4a0a1f0f9987bc5934ab6bd4d5ea0e2571d1bd43f67487ffc87ba09bb0bbd857ec2a8e08172de6823bd14427df30b52ac6243fc9854384d2a250c163e0a3f733e875e43cde9e8304db6250e134ade430f1bb99f43af217970f8b833a523d21f571d34a990bbc8709a57d218557dccfa1d790b3787adc19d291e9044f85a354c8716456321fb6b5f5aa3bccfd21e47a4134a8a43733e82afc139e1fad5d1e6290e134a09790abc875e43aca0b6505d2831943ccafe8305d6826b5c886a0b904e78313c2e6e168d5a21ce24dab426ccb4ec17910f67060cb70fdb85edc12ee0a770b22a40c499dedac504dd8551d9f06150318c98296c3cb6a6ad0f8585a2c14d617ab5ca482de4156e1ef1359873e0e19125b231ce682f6c18760b0b04c5856ac18d616cb2bc8beb3416f2776f5ca483324156e08490ff1af83367070ce90b4685e743aa6c2f90ad185e8c3dde79f328eeb48333b070c010bceb660cf3e615190e8cb4834f37a1d410e9e826ec17aa08c70ae382d541569d983860085e74f3e6d20d04dd8541c2d8e15c704ec8596414b21d3d0ea08795466a5fe83855f855bc3b6e9e83867485915935244cae741c5e743aa61fff05c18310c14861e430599820dc2fbe17ff04ffbf20c2cee0ce9057792fe413761ebb48f4822fc2d1a3bcd05bd85aec150e38ccfe41c26943af28f3d0b67855a5b9d208bf05d6a1dc42cfdb483d281b120c2fbe17ff570185b3b890709a50fffb420c3bae1f0f0b5787b7c13be08ff0b7fb39f43af286fce841f020c3c5e0c6f57018213b81070c016f81825043feeae7cef81c7ffd9e0615df4d7e6bc0e106ad738e781c2695c60683035381828fc136e1d79733e69c0e134a179d6581878f415460bff04bb875e5b9d2860ce581c2695ccfa1d790adba47a5781a1db6f181c7b4419d2bd034181c24ddb2061e96de81c30042f3aa2fd5c9ead40c163e0a3f4f01879bb6a07950348f48227b2a07164548f4b33f34a0715970eab8575c106eb93d619c7640e134a1fff57018205416ae1ff70f1782c7c3dbe15df0bef828fd2f7a1d790f37826dc19d29e038b22b26a51671ae038b2283004134a179d0fffb93f43af2920304f4857a4172e08f7051785abc135e0baf0bd7829bc116eacb90b46b480f23d2152ec901c5e743aa61fff7b7e828f417060c4305218790c3a660b33051b8263c3dba0bdd04ff859dc15de4bf90674826ec3d7615070eb3b2884140697fd045f85a3452e63bcd0ebd82dec197616bb0f7d87a1c150ecffd0b728579418f20ad9059c73ff7c7fa23730b3c87f147a023de0cbfec2a241846083538858760c165a090b05bfb8ff593fa95fd065d8a5cc2b3a23730f7d82474d369e3fd854482394154a) (ReplayFast.packedGroup 4 0x1e5b04ada75143e16168b04c5874ac14d617ab0f458bb44112e0ce90b46a9ab416f2164569d0b988c18ada323860082a24134a1fff4d118250415621eb10aa487524192e1ff7064787a3c131e0b8f0bc7b688c175a1d770a87821154c4609a57b11875e439ee0b370b46933bc2c8a491104dd85dec2a8e153124908771412321f870ff285aec3f726ea4fb11e3cf41406164556c4873dbcc47fbb504006988e134a0c69067482cdc3af2c388ed11e47a4141d9a2384d287ffd38461edf04ef823fc39fe16ff673e875e43ede0877067485915f5fa168d63216708e180209a50bce87ffd9786171f0eef820fc2c7e1e3f0620857743fbae67d0ebc82d94174a1e6504b7856dc19d2d2d90fd6826b42d1a16df047c859143b8a091917fc877bc3fc6b7c30b6c82f6411320a031e1a6df0e15121e0704838541c197616bb04dd8761c3f0e177b14c687de4422a17f8e5e1c2694173a15530fffb3a0d8b860aa30b5187a8c1346095f04ae857fdccfa09790abc875e416ca0ba50f3285bbc3cee0ce9274585e4b8b871fff42a187bfc3bfe0bd70bcf8577c3ffe0b59578185cfc2c8a0c010544826943ffea4c30405a330c3af2f4c30477831ddf5aadac576d6b190c137650210afd85a1c2b0e15470fb382b9c102ee2c33ef985a943fca1fc504648334414620a910b1cb3a23c58716e50af2ab30c3aa60c596aea8774c1232d03576ea6b30e1232d03557ea6330e3ffebbdcfa61c26943ffe1d79063ba80c48015)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x1fff7551825142a8a1d45052b8795c2bee0c2f0a8f8747c3b3e0b9f0fcf8217c2cbe1e5f7266820d42c9ed9a304d28202c108af1a318c9a3a8bb34709a506348779419d216b70ebca89b3e3470c5b058585daddd46c1a3067485adb834709a50422bba8c2d6e92d5444eb0be3dd4709a50ebc855a460698ea3e156826948b6e0bad04d68593c2d3e099f042285915975a16b70ebca2af3d54709a50fffad20c3c5ac4a30acb82e5c11ee0a2f0f1785abc135e0c6f60be875e43b9e08b70674b480c2d1a1645189291ccc2a0e1e9104dd8a63389470c01054487ffd4646164105f0830441422174905ab85f5c186e0a37049b854dda69acc4d04d282eb4135a1e970b6b8275c101608450f818c64c14b6) (ReplayFast.packedGroup 2 0x80104d287ffd20c61e8105748765c3eee1fcf0417858bc155e1eaf0ed7821bd23d2092f733e875e43e6ebc0d4eee833a59e399063840083224134a1fff65d185a0416621789054b85ddc13ee17f70b878223c2d1e1d8f733e875e429ee1d3748f4833a4181ebc0d0b4682eb4135ab442e5d1c32242aa6))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [58, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 0 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), (sz.lift (by decide) (m.bitC 42 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 4 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103)) (b22 : f 22 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b68 : f 68 = false) (b76 : f 76 = false) (b84 : f 84 = true) (b87 : f 87 = true) (b88 : f 88 = false) (b90 : f 90 = true) (b96 : f 96 = true) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 79, 90, 113, 121, 136, 152, 169, 175, 176, 181, 193, 206] := by
    by_contra hno
    have : (pos 22 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| pos 68 ||| pos 76 ||| neg 84 ||| neg 87 ||| pos 88 ||| neg 90 ||| neg 96 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 44 : Nat) ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 136 ||| 2 ^ 152 ||| 2 ^ 169 ||| 2 ^ 175 ||| 2 ^ 176 ||| 2 ^ 181 ||| 2 ^ 193 ||| 2 ^ 206).testBit k = false
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h136 : (2 ^ 136 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h175 : (2 ^ 175 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h176 : (2 ^ 176 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h181 : (2 ^ 181 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h44, h79, h90, h113, h121, h136, h152, h169, h175, h176, h181, h193, h206]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 136/2=68 by decide, show 136%2=0 by decide] at ek; simp [b68] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 176/2=88 by decide, show 176%2=0 by decide] at ek; simp [b88] at ek
  · rw [show 181/2=90 by decide, show 181%2=1 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b68 : CertH5.Sinz.extAssign p w 68 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (68 : Nat) = CertH5.slot 3 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (3, false, false) (by decide)).mp ⟨i, (coord (q i) 3 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b88 : CertH5.Sinz.extAssign p w 88 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (88 : Nat) = CertH5.slot 23 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (23, false, false) (by decide)).mp ⟨i, (coord (q i) 23 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b90 : CertH5.Sinz.extAssign p w 90 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (25, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 25 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b39 b45 b56 b60 b68 b76 b84 b87 b88 b90 b96 b103
