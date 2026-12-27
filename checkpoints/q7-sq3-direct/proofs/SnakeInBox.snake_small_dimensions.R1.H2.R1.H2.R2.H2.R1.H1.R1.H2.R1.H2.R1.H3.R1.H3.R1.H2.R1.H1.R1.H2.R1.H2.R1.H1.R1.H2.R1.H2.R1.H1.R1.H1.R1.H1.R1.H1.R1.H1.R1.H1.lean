import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 1275109379) (leaf 1275125763))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 13087318147)) (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 9866141827)) (.fork (leaf 10939883651) (leaf 13087367299))) (.fork (.fork (leaf 10939949187) (leaf 13087432835)) (.fork (leaf 13087563907) (.fork (leaf 955748349207967563039883952259) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 37934560485379) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 108311090339971) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (leaf 12644987756547))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 78624276406403) (leaf 83022322917507))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 40133315338247) (leaf 40133852209159))) (.fork (.fork (leaf 40134925950983) (leaf 13745036271621)) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40134925950981))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 79790579942186610048679940)) (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 110510650499207)))) (.fork (.fork (leaf 92919001325703) (leaf 110512261111943)) (.fork (leaf 84122371432581) (.fork (leaf 92918464454789) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92919001325701) (leaf 110512261111941)) (.fork (leaf 92919001391241) (leaf 110511187435657))) (.fork (.fork (leaf 110512261177481) (leaf 110512261243017)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))))) (.fork (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 42333143965709)))))) (.fork (.fork (.fork (.fork (leaf 42333143932933) (leaf 80999653353768227677749252)) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893))))) (.fork (.fork (.fork (leaf 112711552966797) (leaf 119691183188135269071143044)) (.fork (leaf 17043571204103) (.fork (leaf 43431850270727) (leaf 43432789811215)))) (.fork (.fork (leaf 43432789794823) (leaf 87420906365063)) (.fork (leaf 96216999387271) (.fork (leaf 96217938927759) (leaf 120295719893927177397289094))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1187857) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 79724190736521))) (.fork (.fork (leaf 114908697059469) (leaf 114908697059465)) (.fork (leaf 114908697043081) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))))) (.fork (.fork (.fork (leaf 120900256599710839184916616) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 116008879808643)) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (.fork (leaf 29139004497941) (leaf 29138736029701)) (.fork (leaf 86321931657349) (.fork (leaf 117108525703317) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117108525670533) (leaf 122108149311589196837830788)) (.fork (leaf 122109330011296305306026116) (.fork (leaf 122109330011298504329281668) (leaf 1237015)))) (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 87421443301511)) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (.fork (leaf 100615582834823) (leaf 118207768879239)) (.fork (leaf 118208171532423) (.fork (leaf 118209782210711) (leaf 122712686017380005652349062))))) (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (leaf 1253401))) (.fork (.fork (leaf 48929945346057) (leaf 84626873552489231146975240)) (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)))))) (.fork (.fork (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 154) (leaf 1946378259))))) (.fork (.fork (.fork (leaf 1946378251) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959644179) (leaf 3959644171)))) (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550660251) (.fork (leaf 10403078283) (leaf 12550627475))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410))) (.fork (.fork (leaf 1286173) (leaf 18143888236557)) (.fork (leaf 51129505521691) (.fork (leaf 51129237069837) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (leaf 103914386186381))) (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454295)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 35736342749209)) (.fork (leaf 35736342749201) (.fork (leaf 35736342732825) (leaf 35736342732817)))) (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 106113677910161) (.fork (leaf 123708011454623) (leaf 106113677893785)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (leaf 123708011454617))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 55528088969221) (leaf 55528894275589))) (.fork (.fork (leaf 88255274378863047984037892) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 88859811084653856798556166) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059377319) (leaf 96218610196615)) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855)))) (.fork (.fork (leaf 127004935774343) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92919941079177) (leaf 128104447402149)) (.fork (leaf 101716168319113) (leaf 128152926073696271925018760))) (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896)) (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 103915460059301) (leaf 95119232770189))) (.fork (.fork (leaf 103915460059277) (leaf 103915460010125)) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (leaf 91276186993368266130636814))) (.fork (.fork (leaf 105015105904783) (leaf 105015105872015)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783081) (leaf 106114751783057)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106114751766697) (leaf 106114751766673)) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)) (.fork (leaf 1499191) (leaf 93694038668630720082395158))) (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453874649108426571926)) (.fork (leaf 1515577) (leaf 35737953558581))) (.fork (.fork (leaf 35737953558553) (leaf 35737953542169)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537))))) (.fork (.fork (.fork (leaf 1531963) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))) (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68723839311901) (leaf 106115557073053)) (.fork (leaf 139101174472877) (leaf 139101174472861))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))))) (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (leaf 106115691307167))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))))) (.fork (.fork (.fork (.fork (leaf 4362592305) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 17248559295) (leaf 12953559225)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (leaf 124807791796355))) (.fork (.fork (leaf 124807926014083) (leaf 124808194449539)) (.fork (leaf 124808731320451) (.fork (leaf 1613893) (leaf 55530505183301)))))) (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55530236715013)) (.fork (leaf 97926681115943859833552900) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941))))) (.fork (.fork (.fork (leaf 117111747289221) (leaf 136617030250594996665729156)) (.fork (leaf 136617030286623793684693124) (.fork (leaf 136617030286625992707948676) (leaf 47834058006599)))) (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 47833655336967) (.fork (leaf 127008023060679) (leaf 127007083520135))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 48933166964805) (leaf 40136939708425)) (.fork (leaf 57730333745221) (.fork (leaf 48933703852041) (leaf 57729796874249))))) (.fork (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576))) (.fork (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)) (.fork (leaf 137826103698209809360273604) (.fork (leaf 137825513366366805143617672) (leaf 137826103662177163849269384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (leaf 1679437))) (.fork (.fork (leaf 100344827939109294114947140) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323589))))) (.fork (.fork (.fork (leaf 130306155323533) (leaf 130306960629957)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))) (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109789777520525452)) (.fork (leaf 61028197556295) (.fork (leaf 61029271330891) (leaf 100948774286038799349235726))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434573)) (.fork (leaf 62127843434569) (leaf 62127843434513))) (.fork (.fork (leaf 62127843418185) (leaf 62127843385361)) (.fork (leaf 123709085556937) (.fork (leaf 114912724066449) (leaf 123709085556881))))) (.fork (.fork (.fork (leaf 123709085524113) (leaf 140244250521373594172883144)) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (.fork (leaf 140848787191138354948751506) (leaf 134705007206611)) (.fork (leaf 121510330785941) (.fork (leaf 119311307415701) (leaf 134705007206549)))))) (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)) (.fork (leaf 1761367) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126))))) (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804116164807) (leaf 135804116164759)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106505241) (leaf 103972048137830297584173080))) (.fork (.fork (leaf 123709622509769) (leaf 136904298930391)) (.fork (leaf 136903762043033) (.fork (leaf 123709622493385) (leaf 136904298930389))))) (.fork (.fork (.fork (leaf 123709622493337) (leaf 136903762026697)) (.fork (leaf 119311307448473) (leaf 136903762026649))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 136903761928345) (leaf 138003542139035)))))) (.fork (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 138003407790235) (leaf 1810525))) (.fork (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)) (.fork (leaf 123709890928845) (.fork (leaf 139103322218709) (leaf 123709890928797))))) (.fork (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 140202833862871)) (.fork (leaf 123710025162911) (leaf 140202833862815))) (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))) (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))))) (.fork (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (.fork (leaf 15772459235) (leaf 16309330147)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 64328209031237)) (.fork (leaf 64328209031205) (leaf 55531981545509))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 134706081079523))))) (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (.fork (leaf 57731273482279) (leaf 61029808365639)) (.fork (leaf 61029808365607) (.fork (leaf 131407277777123) (leaf 135805324288227)))))) (.fork (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))))) (.fork (.fork (.fork (leaf 62129454243913) (leaf 62129454227529)) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945)))) (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1925227) (leaf 67627415068771)) (.fork (leaf 138004616012003) (leaf 138004750229731))) (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 68727060930637))))) (.fork (.fork (.fork (leaf 130307497500845) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))))) (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (leaf 140203773452463))) (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913457)) (.fork (leaf 62129722695729) (.fork (leaf 70926084153425) (leaf 62129454063665)))) (.fork (.fork (leaf 111225898279994892218925104) (leaf 1990771)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 138005018599635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727329300533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028053)) (.fork (leaf 136905641205973) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 151729562420147570182111414)))))) (.fork (.fork (.fork (.fork (leaf 2039929) (leaf 136905775554793)) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))) (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816755)))) (.fork (.fork (leaf 17114816747) (leaf 17114816699)) (.fork (leaf 16846315755) (.fork (leaf 16846315739) (leaf 16846315707)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))) (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 141304224768237))))) (.fork (.fork (.fork (leaf 139105067245805) (leaf 139105067245789)) (.fork (leaf 139105067245757) (leaf 139105067180253))) (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (leaf 140204578824415))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023743041) (leaf 70926889525313))))) (.fork (.fork (.fork (leaf 70926621089857) (leaf 141304358969537)) (.fork (leaf 141304358772929) (.fork (leaf 141304224751809) (leaf 141304224555201)))) (.fork (.fork (leaf 141303956119745) (leaf 4210947)) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276483) (leaf 4301323)) (.fork (leaf 4334095) (leaf 4342019))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4227337) (.fork (leaf 4276489) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4227345)) (.fork (leaf 4292881) (leaf 4342033))) (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4210971)))))) (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (leaf 4227357))) (.fork (.fork (leaf 4243741) (leaf 4342045)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227365))))) (.fork (.fork (.fork (leaf 4243749) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4210991)))) (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4210999) (leaf 4260151))) (.fork (.fork (leaf 4227393) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4227405) (leaf 4243789))) (.fork (.fork (leaf 4292941) (leaf 4260175)) (.fork (leaf 4211027) (.fork (leaf 4325715) (leaf 4211031)))))) (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227417)) (.fork (leaf 4276569) (leaf 4227421))) (.fork (.fork (leaf 4243805) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347))))) (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4276581) (.fork (leaf 4309349) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (leaf 4292987))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4292989) (leaf 4358525))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (leaf 4465183))) (.fork (.fork (leaf 4473219) (leaf 4497955)) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))))) (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4440453)) (.fork (leaf 4440461) (leaf 4407695))) (.fork (.fork (leaf 4489615) (leaf 4424081)) (.fork (leaf 4456849) (.fork (leaf 4489617) (leaf 4506001))))) (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855)))) (.fork (.fork (leaf 4473239) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (leaf 4489627))) (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (leaf 4424101))) (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4424105)))))) (.fork (.fork (.fork (.fork (leaf 4456873) (leaf 4473257)) (.fork (leaf 4506025) (leaf 4555177))) (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4555181)) (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4522419) (.fork (leaf 4407735) (leaf 4456887))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4424125)) (.fork (leaf 4440509) (leaf 4489661))) (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))))) (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (leaf 4424133))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4538829)) (.fork (leaf 4424145) (.fork (leaf 4489681) (leaf 4506065)))) (.fork (.fork (leaf 4407763) (leaf 4473299)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (leaf 4424157))) (.fork (.fork (leaf 4440541) (leaf 4489693)) (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4489695))))) (.fork (.fork (.fork (leaf 4522463) (leaf 4424161)) (.fork (leaf 4456929) (leaf 4489697))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4424173)) (.fork (leaf 4440557) (leaf 4489709))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565))))) (.fork (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))) (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (leaf 10201686040))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11543863340)))))) (.fork (.fork (.fork (.fork (leaf 11677319179) (leaf 11678081070)) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (.fork (leaf 12214951990) (leaf 483339)) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (.fork (leaf 13422362635) (leaf 13422911560)))) (.fork (.fork (leaf 13690830859) (leaf 13691347020)) (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14362435670) (leaf 1794059)) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (leaf 11677319187))) (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13690830867) (leaf 13691412556))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 942099))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10939990040) (leaf 94568200896536)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 10201030680)) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (.fork (leaf 13087473688) (leaf 109961363914776)) (.fork (leaf 112160387203096) (.fork (leaf 116558433779736) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (leaf 11543085091)) (.fork (leaf 11544059948) (.fork (leaf 11677319203) (leaf 11678277678))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12215148598)) (.fork (leaf 483363) (leaf 1531939))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 13691543628)) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928)))))) (.fork (.fork (.fork (.fork (leaf 1925155) (leaf 1335403)) (.fork (leaf 1925283) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 112161729380396) (leaf 116559775957036)) (.fork (leaf 117659287601196) (.fork (leaf 14698250284) (leaf 123156845821996))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (leaf 16308863020))) (.fork (.fork (leaf 11677425710) (leaf 12550783022)) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))) (.fork (.fork (.fork (leaf 112161863598126) (leaf 116559910174766)) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))))) (.fork (.fork (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (leaf 13087703092))) (.fork (.fork (leaf 112162266251316) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916))))) (.fork (.fork (.fork (leaf 15772057652) (leaf 16308928564)) (.fork (leaf 12550848566) (.fork (leaf 13087719478) (leaf 116560447045686)))) (.fork (.fork (leaf 117659958689846) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16308944950) (leaf 548923)) (.fork (leaf 1597499) (leaf 1531971))) (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (.fork (leaf 13690830907) (leaf 13691740236))))) (.fork (.fork (.fork (leaf 14227767355) (leaf 14228611156)) (.fork (leaf 14362001467) (leaf 1794107))) (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))))) (.fork (.fork (.fork (.fork (leaf 1925307) (leaf 942139)) (.fork (leaf 1990715) (leaf 1532019))) (.fork (.fork (leaf 1990843) (leaf 13423370312)) (.fork (leaf 13691805772) (.fork (leaf 14227767363) (leaf 14228676692))))) (.fork (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072)))) (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 112163608428616) (leaf 116561655005256))) (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 116561923440716)) (.fork (leaf 14698512460) (.fork (leaf 123158993305676) (leaf 15772254284)))) (.fork (.fork (leaf 16309125196) (leaf 117661971955796)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))))) (.fork (.fork (.fork (.fork (leaf 15772319828) (leaf 14228021332)) (.fork (leaf 16309190740) (leaf 14698594390))) (.fork (.fork (leaf 123159664394326) (leaf 15772336214)) (.fork (leaf 16309207126) (.fork (leaf 15034179680) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 15033262176) (leaf 15772418144)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x2f430200212591ffe46f44407811b0126c0729074f01d601d6c076403b321da00ed842a844fb813f009fa075343a8b1a340988075d5f73a1620169c05a48ccf0fff2373a14601cdc075903e581f311f3c07d103e9018c00cb8241a79b70fff2320a16848dc49dd51e3f0fff236fa78903a243ffc8db89dcc1d9d0fff236621d040fb20fee47f781fe00ff242e4427f014e414dc0f6e63668f50c3f24c3c1fcac3ffc8d92a5bc1f6f05cb47ff9190c8d748b9f030e81f4c0ff8c2a844fb813f009fa0f5e6346816b07e7c3ffc8d2e0ff603fe81d0c0f9a0fb607ff813788d5c07e547ffaea787ff8158c145c05021b6a01eb109f8420248fe21a551a5c8698432f019840cc8066c03388198c1ffe0fde47ff816ac61361de6448c468c439b01d24855089f7027e013f40e609ab542b1b128a34023e7c0fa842a8427f014e414dc05ae03b931a0480a81f1a61e01eca0b5c466b42b182d3c8ce8077c03bd10aa18ada09f7027e028b9e5bc1378145c467043ff425683f91089913ee04fc1b6a07a9a33410aa10b581fa20b59191a08881a9116030a3c0080285cc632a29cbc099a04ce1f4028f04105c8bbe435682afc0dda06f2055b0adf8200a17314e5e3e80435681b441bbe06f20272a136809b20bbe441722ab89cdc1f980fd006197f370fff0f460ff782e6231b91ffe4594230c21768176c0bb703010180c0c0a0640032083a3c0ed407dc07ff03fdd8adc0ef64261918a41f9c844380a705630517011080cb80502206c216007a3a84fc03d721e853d0c86ad035601b445b52c51e8a1f0fff2305a1d940f1c07d907f721fe485c8c56e04fb81de1098805167d8b4608478701e5221ac1005125c8fff22f921054127c093f075b83b390eda076e22b701d35098645f703af30079f3bc18c0145c065c2155a27dde59c3ffc8b9607fc03fe81d100f9a0fb607db915b80ef284c20517811080a043b7822ed229f80a823b7e1743a1255092886ad0afdbdcf8200a24b92e2297770b6301ab4092a849446b70bc008b9884b302408c128f134f72c49741005125c84c422dea104c0892044a03a501d2c8b7c8502051701971f96d1608395c13780a0445b643e201f800fc206307aeb420122d521f0c1f7c0fbf2154213f00f4c879a45170c3c80c60f36e125c8c6e5f53828b80b988c6e62ce218740c3c0c3e032e102d057a845820ef942a8427e014e414dc459547af2c3ac7e7c1971da4c10011ffe0406022301ca00e580736039c01d040e86874603a490aa113ee04fc0398308046bb239da1ffe456e42a401ce41d6e0f0e03e181f641f6c87dc07df9096113ee04fc03d321e6909880a2e1879018c1e6e428ba2b5c13f40bf5080a1ffe447344fb813f009fa04fe029c829b88ab6872e03a801e140f1c0f1f43c901e562504173118dc8fff227922ed80c0006020301818140c800641074781da81fee87ae43d0a7a19098806ad035601b445b52933305f7914b41f9c858809ec04c050d6a86b6435481aac0d8206da06d7114c914fc054104f7a13844ef5147827bc84f9429084058868424b90ac6288c42d1019700feac51e22823143c0d5213d802e4a4f790d8205c24457092e429e014ac4ec644f9435481ad40dac3ddc04ef2128d09c206c24a69a1aac6db424b98a0886a9036081b6809f289ef4232022f809c2222b65a90401435a81b581b9c0a8f627e0277d7bc6138e080284cd02769e8a849721b040db404a34a69a115409c2cb521ffe44ed43b283fb90988fb161ffe447d226f81ff40e880ece03e683edc0f58c4e242b1b0eb87ff8fa6d08881f960802892e6269a1054127c093f03b701310869c8563032e0f19e0eac1005125c8c6e6251a104c0892044a0225812840e963f88472fa1cc517de0c3702620fd8d0b100b0f073ba18c023f88695469721a610cb81e265e56219780cc206640218019b00ce206631d1101d011cfc9a6e4313018940d5a3a4746db81c8409c00642429609eea24f21f100fc20630032e3cc58497231b90c60065c224b228dc0a3807d47b3305cc46372131079b885d5063b902d01ebe87a34a5e2a8cc1c6e871c438eaf9f90d5206ab035681aa00e280dae0389035b853b43de251470fff074701da41f3e07dd03ff03fd90f5aabfd187587e687ff910d488d4446c430003a380ed3108684048bef88d307f885c90401449723ffc88be8415049f024fc1d9c876a03b7434f87ff9116d1fee865c886d0c6e47ff910d90cac0546032e032d80cb207fd03a201f341f6e0642471fa1c850d5206ad06cf81ab01c3e443942b1847f10bf205fa034aa34b90cbc06611b6a01a100ce207ac488d431f87ff8fa6d44c61f960c6110d20f22f36a0802892e47ff90fe10b004426420a824f8127e04a0076721da40ed4076e86a30fff21ff10b90883e8e8e07cf81ffa16ec24b91ffe420245f7830d8882c84a103a221d2df3343ffc880007fd03e683edc863c856308fe217e40bf40acf034aa34b90d30865e0330819900cd8068403388198c22350cca8550858285bf05cc463722ed80c800e8f02c140d782e6231b91ffe43a242ed02ed80c0006020301818140c800641074781da81feec1c8210122fbc87c0911a4338a19841a5c11fc81af3fd807e7247f10bf205f8034aa1a591a5c8d2f434c21978197e06610331019900cd806840687034fc0d4a0cee034801a800ce206a3068f0198c222c43b1428102c3c1faeb8fe03faa9a78876e0635438ea1ab40f429e864d3b062103dc218480f5cbecc1b8a8f7e8262014083dae0635431a218844d3c3a2203faa31781efc87f05e8481ee16e2a3f5e0b988c6e47ff90b9086b485dc030f030f8187e0c7f03a581db80ffc05d503fea52f184048e37438e21c7917de06a90355835780d5006c1038001bb01bfc06d2082b10e050ac7082e0802892e43f4247f10bf00695434b234b91a5e8698432f032fc0cc206620332014082666066c068701a400d400671068f0198c4d12aa3304e7a1fb1559a38fe03fb21fc90b22859445b781714107c04a356d58b3e8200a24b91ffe434d420a824f8127e0ece43b49080917de42d41f73875e87ff90c741fec074403e683edc84048bef218f2158c23f885f902fd01a551a5c8698432f019840cc8066c0342019c40d460663088d046f4222c0fff02810db500f58a7e11d1101fd11fbc9a6e561ea1ab41c6e871e439081aa41abc2beb038701b482666aed61fff0b720802892e61542104c0892044a025083a387f108bef1fad2158c23f885f8034aa1a591a5c8d2f434c30b787ccc865e065f819840cc406641e5622c3c0cd80d0e034801a800ce20d1e0331813100e7ab8fe03a02b5d485b60c6e473f269b9587a86250356838dd0e420e4f0354818480c8486ee0398a17042c08b4661ffe074203b283fb90ff50aa280481fa2795d09a684ac3fda7dce1f960e008701435481aac1c6e0e1e03901b7782b1818c00bf011fc434aa1a591a5c8d2f434c21970145c065e065f819840cc406640336034380d2006a00338834780cc642ab488b044683b9842b642c001312158413108560ad57058781d8d71fc3afe4d9c3a2203b1a1d854458f98e0e9a84c302d73c148497231b984e48b5f02d8016c40e82076403c681f640fb40fef03fc908097e1691fc434aa34b90d30865c0517019780cc206640336019c40cc6428203bc2130c0b5c0b8f4384a1c2d0d5206ad035401c39db0c445822341ea22139a1c250e14870b435481aac0d5a07000387037f8822830981edd04c4171f2f432134a1f4c0fc0065c0517109a84820f2b657bc415a0800c258420301cd80e700745210122fbc84ba0e764517100a439f4158c145c04c4028101849d7e5094d1f3e0630032e09059e6dc24b918dcc22e451b814700eb007c303e21080917de42316119247f10d2a8d2e434c228b80cb8065e0330819900cd80671033184468222c04c415c8214080b420a8f5e9e0babc3dd4fc283e341dc90986065c4915420a42b190844844e0630032e050fde6dd08148404863008fe21a551a5c8698432f019840cc8066c03388198c22341116032e1085074441cca79b705151e6da2d3c3dac1001101e0eb60318019702a50ee1a44c6f9de8410bfad0fab420609c23d9b85174024831801970448cf36e83ff08020ac6fb9e08c107ea0802892e4208812880e5afe920802892e47ff905ed0cac0658029c046f50d4286a3432f0198419ec0d0e0330034b883a08415049f812801d3e0ece43b501db8098841dd42d0816b05186feae83b63ef80ebd05631461a1408145c3cb342d101d8d0ec29dc243568b55df31d06750ac62f431461a1684835684c420e1a31b90c80064103a301da1e9c507054824a90618dcc1bb20dc231f818fe076c7a710eb603e201f69e96506d50eb00764770d092e4637306bc7a588b5f02d8411e8497231b9146e051c57210fff07fb81ff40e86076603e683edc1fdc0a2e07ff906780a0436d42bbd058279770fff20cc83edc7dd81f960988419443c301e340f21015a83188736039c01d040e8c0749073b216b1492c1731830e8bb603b40fbcc7e750608830885ac7f573eee43f0bfac83ac03ad80ec8076c03aea16b00b10f99608008fff20b5a203808d80758075b01d900ecc876803b6105b8826c1d760ac60630202c28c38200a24b91ffe4146420a8237c08e00471049f812801d3e0ece43b501db809883ef542b1818c04e5485a1032e1054c0e9a8a2f782905a203b1a1d85829c8a2e5aaf05cc5f31a1ab41bfe0702070f81c74145cb0660b988c6e47ff904b90bb40bb60301818140c80064103a301e401fee84c4209a83f390b110426145c05022084a1600161e0fd758f93ed98497231b91ffe410a45af816c00f1a07da07f721fe80988410b42b189ca90b42065c05c7a1c250e1686a9035681aa00e1c06d1038e828b9609c17310b4407f343f7269b958200bbe431302f382c8cff0c3f2418c206b504108200874e03c181e4207e410010808073603a340fca07da3ad80f8807de031840c4a053103dd0ed00630814b092e463723ffc0c6040d6600ea19041fee84c4032e1035d0a040a2e206c216880fea87f05e8483f5d0b0831f21f72a4ccd0d5086ac435481ab40e1206c302e5246842e4c92a877b4ff607e75026c814a40900497231b91ffe40c4451b814700f0607c303e201f350fa8401d4262019700b42921e1ffe40c003fe81d0e041413108176854803c301f8604f502c90f260fbf200ea19700b422a13451710008999c172d815285d1032e0f36d0b4205ae02d60905c3b9d00c85e863f947aeb05a1803b040047ff82038101e075803b321db0803a865c02d0bcdb820023ffc0b002a412048a20381d3c075803b32162202ed023d098b00c21ffe408643c181f0c0f8807cd43ea100750b42fcb2810884c480f90fff03fe83c781f6c0fb71dba300750ac700aa0b100b0f17a1901d0803a854807df81971dffc168480e28fbf7aeb065c1f94901a080bc85cc463721878187c3ce20ef9405e43f421fb10b4431f20281028b87d88a3335dbf93339dc13d9682002203c1d6c076c1fc8219700b42ee1a1e1e93027dcf0b4e0f930c6e47ff9012c808c864007cf03fdd0b5afc0a18dc8fff031f01f4880841ff6808887cb805b0fff2018be77a01ea16b4806c403a2019be7783bc01dd02706f9de125c84a20395a16b5f3bc1ce80eb807e1805f07fa805b05637de905ad7dcd0f0e79b53d7e42d6877487ff81d947e083fba0b42fb9e0b523e6e5131a1ab14ee2edb60b98865c02d60feb50bb83fe7297904450e9b0fff20052158c8018401753950ece87ff900514e541d9a1ffe3cda139503fdc0ffa07cd07db83fb9dba43ffc4e541d0e1ffe4001439601ce00e82074343a30fbd073b4edfca5e43ffc7ff2846c074f01d601d6c07641f92076682e6231b91ffe3cda1fd5aff950bb8061e061f018f818fc076e03fea2ffc145c065c02d6018c97ceeadb81c6f040147ff8ff507f463fdd420a83b390ed4fbd21ffe3fd947dba1f79fe34fecd18dc8fff03208fc547fbc173118dc8fff1fe522ed80c80076a07fba16b05b5cfc0a1ffe3fbd1fe2a3edd0b58f5fa5b5c3fc147ff8fc287f743ffc7dcebee902d607798200a24b91ffe0415025003b390b583e7742228b6b83a6c3ffc7f5a0fb707f703f790b52fb9e0b583d7e7b3b0fff03f2a1f541f9c07e403af01fa1fcb43a3dfc443ffc0eca07da07f721fe00ff43f9b5461bf0a939501f541f9c07e403c40fe51ecdc16b83bc4168448343f8d427f3f8f9461875d85a78a30c3f1cfe240fcc0e7611fe11ca823028c38200a24b91ffe04120209811180892044a025081ca41cdc0744474701d280e961e241fb0a27dc09f804fe029a029b80e6284c41fb1a1600161e0588039ea39dd4e54865c051707899086004421e46072b91e9828b93254fd710b000582073ba1111f324fd607eb21cf67dce39de161ef99a0ae61c471f8ea158c0c60216e58948197009883f2e488b016881cfc8740431b231b97ccc8a2e16ba87709795886ad18ba053c40c4206250390819090e648c9e02e082e3d0b663d0311e62c3f00d388638465f8303c147e06a6191d2ac90e5704423c4d092e46372f525ebac1ce80eb807c403ed01f85ebac1da00ed8075d4ab5819700b1004c47ccb092e5f7b831b97e228640032083a3c1f9c85ac0262028b80a04fb6a125cbf0d42510fbd073bcfc250ff407e442d63d9d89c28fa507b30be9d422207e883bc216b5ececfa507df68ef642618110c0b100a2e7d213d985f3ba110c3be41111f37412800ed4075e42d63ee78497216b07ddc84a20747bee79f4a0fa59ea6c11101ffe2ea77d37056305af01111f3bc16a87ef4173118dcbea45f63217680c0606050320019047db20fce432e3d1c82b1885b97daaa69e7d8f3ec7488d016880fea861203d72fb301efcbb870f710c5e02940136013de93321b6f3d1d1ded3ec4432e1ecd82e6231b97d3a85630318085b97d52065c1c7e21878187c06200a5e2af501c6e877c4354844680b440dbe03fb29a280c240f5f5b8d81f01770e1ee6125c8c6e451b814700fa8ae421ffe0ff703fe81f341fdc3b7442b1be9b9eceaf9dc3f443ffc1fee07fd07f70f9b83f2c1fe00ff4f6761ffe07cd43e801f51ecec3bd95b80050203d0afa090d7a8d7e435481ab41adc046b423524a4008aa8ffe092aa2c909290d6e036192cf8200a38dd0e3c86a906af01aa00da44fb618dc8fff1f37231fc0e96076e03fea16200988a84e1ffe3de61f32214601cdc075903e62f5ade9dc28b9f0fcafcc3b041409f2fc31b90e160721147790a88200a24b91ffe3e1e422481128089604a103a221028081c3e2a42a18151014fe3e344234217310d6a86b646b7235bd0d5206ab0356835780ddc070e0366036b80da206f203860a3c00b94857142b82f8500aa6057902b1213c017dcb70608d086b646b7a1aac1abc0dae038901c300b9496b71cbf3e265f07a1ab41adc11a208d086b546b721aa40d5a070e1ef7bdf683183d7487ff8f85c1d9c07cd05170f67d0ae6f72a125cbd9d449fbe0c82e62b6c90d5a06f2070fadcc836881bc81c3eb7aa0988065c051701731450a926a035681c2c0e4210a842e4a2ffc232a857042b8a49501c6e89ce44e7a1aa417dc05eb47a128f002e621bb40de4130542b8a17ac55b417310da206f2070f8a3c00ae0857144e721555478c3ffc7bb085881d9d04d935170c6e430b014847bb89a324647860a8200a148408aa1f483d150fff1eeaa16203a243ffc7ba485880f9b0588051702c39ee541ab01b3c06d1070faba8982a04a385ff8140876f0277f1714024b92e1c17770b88a1ab41adc06d506d781b980e2607211ed688f157b5e852a02948128d34c40635431a26125143c5ed61ffe3dac1e7f053c5d4d0fff1ed4a14acaef424b90b988c6e430b0128d346404550297213a40c724a4e1ffe2de41fad3d9b5eb987e49ecc2f5fc3e341311243cf6050b1004c41ec1229f80a82054402a3032dc20048e3f439021c850d5206ab03568367c0dac071106db01ab00c24a6a6145cf0560988065c47bb06127ad1040142e623ffc0a96054c03e201f681f6e84c4523d065c79b7065c796d092e463722d7c0b6004c402c40f5197aae2e3a0a86054514a53d4c9eb121f100fb42931022201311aec4f52c0888092e46372f55116be05b014f48f55453c4bd464384a558147841621163cf4ed0a860545082b21b0d0d5a0588446506587a710a8e45af092e4637228dc0a3804c45721044402c401409ea142d383f74b6e90e12870b435481ab40d50f4ea0a28c6ea0888a7120802bd2f0b99065608dea1a850d46865e0330834380cc00d2e7a5906d103790387d4804173179f885da05db028b8098805021e8e03f3923f83d13077b21108292885801af707f08200a2ffc0b100444080da1ab40d5806d103792a0f82b1844584e5487f042d101fd57a023d0907eba1611e81c8a250b6c06ad02e521ab0266691560800bb8e0b97040042e5a1600161e3b8e1faf040042e5a173118dcbcdb42ee01878187c04c41e7101df1145c05020a5e28f3c1c6e87e84354847f0222c06a809998a84d546605801dc707ec8517852f11c6e86a9035406a2575f44889e5c428b9e62c10050b988fff0263026380e5c075003c281e381e3e879203ca8f31117de0630032e028b83baa229502722af6ddc041311dfa4f2f80c60065c0517013100a04ed6a0b4205ac139507888937826f95202d8f20988ed7a6da81dc20988050213253b5e8200a24b911be04700edf874d8747312a949fbb7282e5af13513ee04fc027e814e40a680a6e02620f1445e863c9b45cf81d280eda0fcf5aec8f5e9e3d211180e720e8e073ba1cc5161e0a2e0f1321cf5086004420395a1864518685a203a0239f93b8486ad1e3e81cc9790085641e3e074b1210ef1960ad48a9f0fdc9d2c8687219780d4274b278f08eb7789d3c744394039d96bb21cc20802892e45170b55c7692846c046f811c00ed2075e43b1a9b400e9a85a21878075682e5a3ffc0cca0ccf068701a280d26056a4f862157008ea05d246070132c2d22883742bf0c41008a005b50ae90e6e03ac81f44145ced7a78888e6e03ac81e080f8207d10262028b80a04d8ee0800af431e1e21018088c072803a40ee0c73b4f0250a243c36439c83adc09888972781a040144972f06908960e774262014083c4c84420395a14500e68bc2345f7818d51c6e86a9036d3c1c9461a16880e808e7e4ee121ab41b6e292f0309073182620f0557828851503ab3b8283af3c048200a24b977048502046f811c04da01d360e94076d026201409db1cf00d0e94076d0262028b80a04edca77fc8739075b81310145c897277f48e8e03b48ee0c3f34ee1809883bf303af039dc145c050276bd040144972172d18dc86161dd5a112c161e0502051701cf53c4c84420395aef2c5122b17402d101d011cfc9dc24356836dc0e26072103928393c0c1a0612060f01cc50ba4a2b0427ca6cb8177e04e0029e01909748e546a0c6c8c6e45f7847f10bf00635434aa1a591a5c8d2f434c238dd0cbc0cbf0330819880cc806a90336034380d2006a0033881a8c1a3c0663071f81c9871fc07404309074a0398c1005125cbb82446f811c0161e0502051703afd4da02d570f1321d350ec6843002d108ff523f88695469721a61346c865e03308199012ec066c03388198db1ec3078185e05d2454f815a90aba2d9d081130fc6229046c039481d7509880a2e0281370e882b3b5e8ccd06a8835ea35f90d5206ad071f81ba13f2c1b11338486b00391227687ff8ba043f2c172d0c603b5e45cf81741db1c1aa10d588d5f4ad5a1aa40d5a06b0071b81c840e206a0e44323b601f9f06d161bf04de1b6a112c97a18ed690a900f0e44b9399c427e013f409fc053905370e7ec7692878403d221e615df02f18508c81ab453a285213b753b261d94a158c76862ef81aec87a88200a1731098c098e04c7810300f128eff43bf2ebf9161e28b55198a22b8091629304356822f846368bef035d043d1535a852102d1011e51ba4ec91161e23c45df105731d8e0a4ac44320f3747a7a8f755e30a11916aba9c082b18eb4075f83b0d077f81d4c75debb0f14d6a1688740407a9508ba08285f78ec0cd33c10050b98b6d4474f0207c0bb23afe42458eb3d76041e2e741ce8be75f4294843568377c2b0c3b790884d74a0e58358a0e61040142e62ebb475deb6d4426302638131e040c02ec8778c76f43bfc5e701dc209163ae603a98e809741c05a21d17a9ad8200a17316da8ba2142630263c1d3c081f05d7017640efc8bef1d67aa6b50ac285a206efa1e310d5a3a401d23a11988f241e45b1f410050b98baa15d070e8bc535a85a21d012db51744284c604c70263c0990040c040f82eb80bb2077e43c621e2d748011e4423281198748e86ad037001bb40e3a371b02ac8e9d9754c862505b7014880c6684ee42cc841bc6d74b0bd0b82062b1c1bab0c0319c10050b988c6e54a421ab40d5806ba036881b800dda06fd06ff8387c0e3a2c13426302638131e04c802060207c175c05d9077fa1df90ab23a7642c5a16316e44371b1d3e81909272205c10afa38378637218e43bd693d305b70172962ec8aaa74c22948435681ab00da20dff03810387c0e3a040142e6231b9582684c604c70139117de29ad42d101e3163001e2e080285cc5d070e8bc535a85a21d012db51744284c604c70263c175c077e43c5a1e31748004e3423281198748e86ad06ff81c0833fa1d2e585f0c6e430b036bc0e2609df4277219303054367d0da086d1436921aa40d5606ad06af01b040ddc0700071f81bb01bfc0724038581c7965d42fbc23f88695469721a610cbc06610332019b00ce206631d108e8090b44d8f6080285cc46372db51098c098e04c7817640f1684e44368a1b49558886ad06af02dbc33f6871e1a469a0d8218044590cc086634330819900d46069808fe0a6b50b443a00077f8b55c3d54db510f1891e44368a1ab4e96410050b98854b02a6015380bbc0738075b01f080fba040d0208017580bb00f4e479b2a479734c857302c20e6a9091639a85ce58a6b50b4407d847d7ae755222cb2b4033023dd90cc20528026c031780d46e73272deb965033623dd90cbc0528026c031780d4213323a590496463722fbc23f88695469721a610cbc06610332019b00ce20663088b03ebd734e85a203ec2c7b864d0b1fb025202dbc0a4219fd024e216490c84847213f8212350a50047d1eed0774422135d39cac0c3c03d9c1f5921c40b0f085b043f808d6844203d9a1dd172b0c3c2080285cc5b1d8e3f10a96054c02a7017780e700eb603ee81034082005d602ec0e6190b002948435681bc80b0422ad0fab394d14d6ae5450916397b03eb22c3c5290b958035688ab83eac15cc63e41c47088d0e5510b44111603ec23ebd5b68395848cbae5941eec8c5e1cb1a1ab40d8606ca037401c2c0e42b69e0a140514655f0dff038102cfd3a5c08f704870bb980b2487b3423901454246ca5210d5a0dff0381318483eaa698c088869760ee8844208cba13c9ae9c2fbc726a2948435681bc81bfe070202b701f5523f88695469721a610cbc06610332019b00ce2066318cc2c610222c111a184c07b3823002c3c34c687d642fc017e423f88695434b234b91a5e8698432f032fc0cc206620332019b00d080d0e069f81a9419dc06900350019c40d460d1e0331846f41f5eb91103ba211080c2435861e9d0c6e488b0446871fc07d858f70c7ec33fa0642471fa1aa41c6e0634431aa31780c420f7643d9ac3a5b8ac2adc0b44d96e0802892e42e6231b90c2c3717426302638131e04c8039603a780f22040c040f82eb80bb2376a42c00e1f80f18878b5c6022fbc09c88d9f436821b450da4aac4435481aac0d5a0d5e02db02db816de0d76036081b201b7c0e3f06d701b880e240d7f038f019090946860a031aadc642c5e8b1f02922277d08cc0464024a812255b84a6b5161e058803c4a1e2162e831f202d103b79092c892e46372110870f891e446cfa1b410da286d2435481aac0d5a0d5e036081b680df80e3f0376037f81adc0d7f02c601564092ab3ad0cfe811c80946a2624321225780a5a04b30b34258bd0b660c9e03280127113de08ce428f03bfd089a3881453b08f312fd8869c4607832fc0d16339015dd2c944c13832bd4b84165870f41e2e088429e809c70c6e5c2d83b7970d48bef1c378de780c6a862503212af7471fc31b90c7205c103158e1a031a43ffc6b30a6b61c6e871d471f21aa40d5a06b003800ade52d1686c0024182cf90b1c988a09160588063721e217050863902e0818ac161e38331c278e0fc3c0c18586e32852a06df236fd0dc086a9035581ab41b9c0709039001b280e2c0e4f16d3963e830b01428706e86a906cf81b580e22060a6f9f0d76036d01bb80e00dcaa0d8286c2435481aac0e120e3706ef01c04171e863342c6ac9186372de880f0285141bdf8df396fc60642432182db80c4a063545f782c3c0f129c470a7888fdc222c380f4360a1aa40dd606fe02acb80d9c020184877fc16453bd68599023908911640086ad025201ae823cc18586ff237f0437f237f90d5206ab036d01c500da006146fa30400454f015a90ab82d9c42ae830380810ad9d2d1b092e42c8a77ad0b320b36059b811c84488b2004356812900e041de909470e3f435481ae01b3e06d6037581bf80e220c6e430b02c3c0ab237cf4305218313bd6864c18bb04ee827c211948f24df048f2431b90c2c06334312819091c7e8b0f03548367c0dac071103050138d08cc09df0efd0c6e430b038dd0e38871d435481aac0d5a06c1036d01b900e280e3f06d701c480e4806e8112221909450085c2030a01930151e852e4587813e10c18846409dd0c5e1bce22fbc0c68871e4cf184e4863722c3c0f129c4711fb8b6d0222c0780428a8dde80c6686250321238fd0e408721435481aac0d5a06c506cf836fc1bbc0701037e814450a2085610271a23dc0a78116648e78119968b431b91c6e871c438ea1aa40d5606ad06df038fc0dd80dfe1122214450c84855902cd19fd94a421ab40d7406bc037001bb41bbe0dff03810427d0916371a03c4224b918dca9a0549822fbc535a85a203c5a1e316e44373318bd019090b9486250384a1c29544886a90355831780d8206da037201c501b5c072414ed0dced13de852b027c2128d08c6d666125cb71e424e81df90a4410ff02ac811e4ef5c31b90c7205c11b8c818ac0b928709435481b680e28092e430b015840b40890f4259812d0b24438fd581a86a905b7936a84972128d0a5c693a18bc8fa217fea4c20c58052a0a21370e110cb71498a6a96f83f1a734443d221170b88a5c3946ac158c0b0436a907ef81cf80ec036f842180dc04535aa8901b782b55cd32c17e823f8869843320198c222c36f91b6a2da19b6a2f38826f0db506dde29ad54480dbc15aae134034cd121e1ddd0bef02fc047f10d2a86964697234bd0d30865e065f819840cc406640336034380d2006a00338834780cc62f3802300bbe034ceb6c416ab8db4c777413c9875c5c453384170e0356835b81b1c06ca036a836dc0dc606e6070781c2c0e2c07216cc70c6e4999a21d80d5086aa43562357d516806a9035581ab40d600d9f06e7038dc0d9c06e5039081c400c68863553fc82a3d0ca4052e432121924b1a4d7b8422e11281b2d0da885df0061238f304de0b88a87a42e1c06ad06b7036380d9406d506db81b8c0dcc0e0f038581c580e42294856ab811805df0367f4219821b86d0691fc434c219900cc6111643090c11c3a9ca6b50b4430e708ac36609b3e0a6b50b44d9860800849642fc047f10d2a86964697234bd0d30865e065f819840cc406640336034380d2006a00338834780cc636634236811b861ce62c22234365f03090c11c3d541688613007b4455b818409f541001092c888f1520a1ca90bf411fc4b88a87a42e1c06954356819781adc0d8e036501b541b6e06e303730383c0e1607160390819a459760612182387309aec87ad9174238394e2accb824b218d90a32051a051b01cd41d5e078403e101f3818de221903e2ad7c86c3c84301b1422b3c159ca6b60f90b5ee03b8a44590cc69a6543320d7990d3005a26bb507c842c1010016bdc07714e688bbe0422e0f8e50412d7990b440ab710af22fbc0bf011fc54a601a550d2c8d2f434c21978197e06620332034380d0606900350034780cc6056942c501540081088ff02cc2313c0c5286344285aa56409ac1e920b0a35dc03e42d7b50916c3b20ee284bc14a60d7950b4407ca5870ab55c3e54a6b523f88695434c219780cc8066903360198d4a9410e05d801dc623f8a6b609bcc4a2080285cc42a58153034c646920ee885cb5ae4a1738173c079103ee81ff84498358a0fcd046017a18d2a46b84854807870a29512d4d6c50b00294854658468029e6918f4a1301ab41afc06d103790d6c823c8140a0c170a8f82c129369ad5a1cb00e70224c026f0c3ac73b410050b98b59744c70263c0bb211e44368a1b490d5a0d5e06bf812550f1688ee0807068350a58cdaa48d61dfa2fa2168e6b12358c43eb22c3c276e139808d008f08218c046b445713ca91260a3a509bcc37a0ae634f30edea1005125c85cc42a5815300a9c0eb602068104069ea8faf59d68cde06acc8a6f029c014cc6ad031f211e621a71197e0674197aa14f0533e84d815d60128d69b03cda17de3557533f354545f7847f10d2a8d2e432f019840d4a06710351846f46aaa851e029e0d33d201c04d8139d0496431b266dc65c0b2fe464f025782c58163d431c212710c6a85b30607814800c42323a092c8c6e58f90d454336e32e047bb2cbf90c72052c04af022f82c58163d4b17a5084151e849c42d981ab4119c8dce46e7a35f80da2044d035481aac092a8494436d01ac808e40b1f047b811650f66863353a3228f8189e065002680b07035fe23cc495c214c4c13c24b90a3c053c1a67a1428201c04d80271a13246a0611bd11e6234dd0d38865e065f819f019fed3f2125c86a14351a19780cc20cfe033e84d640f66abac02832128d08e4176c0d8307d54d31a91a8200a17310a72053a0298014d014dc1dbd42a5815300a9c0eb6020803cd91f5e892e59d68cc1d66f007d8455b8d3390a7834cf426c0aeb0094686c14361a1b110d5206ad035803738265a8722271534a31eed04964637266dc65c08f76597f218e40a58095e045f058b02c7a962f4a1082a3d119c86ad06e7235f80da206a9024aa12510db40b1f047b89d190f6686354319a134017de0c4f02872d0780d06b4495e0305cc4637217700bba061e061f2bd49a4ea1600161e348f42a403c3912d4a5212cfe14f34a02898e80d5a046a435e022f80914aeb802e5217250b82c5ea671c336a691906500c690401424b224b90b9685cc431b213780c6033e742b18c3ad0a96054c02a701ce01d6c040d02080cde0675a33e5597f21f610a72053004af022f8156e0f3658da21488161e07b343eb2d020683c3449024e2337d0ce08671433921978197e06610332033f81a1c0683033001a900c1a0c1e03080a28d0ba48638435682a7c0c440d7e02b528b115d8684b5062786000b43c186018dcb4404350a1a890cbc0cbf033981a0da09424b90b9686364306830780c2028a342e9218e10d5a0a9f0311016d01afc0c8e516221a950d4c8d4e46a7a12d40cbc0cbf0330819900cba0682068781a000cea056a599b2bb0d0d52b6b2092c8c6e434aa1a591a5c865e065f819840ce60683033881271666c86a9036401b681c7e064242e1812e10c1a2dac25710496431b231b917de11fc430d01a551a5c865e0330819cc0d4a0671035181271666c86a9071f81909193c063842da032390c420635438ea1c790d5a0d5e06b701b48119c84ed139f330714529dbd8200a12590b98ab8b42a5815300a9c0eb602080cde0561c07d843eb2cc1d61f833a9434aa1a591a5c8d2f58ba21978197e0661033102fbc0d08068a035281a400ce20d1e02c50ceb465fc895e024e23cd96770296f4310818d50e3a86ad0306a8a3824b21294094c0c2e19c9a15d90c1a0afe02b30a28d0d5a6a0a11dc0b6f024aa64502c9412590c6c91fc18f90a5c10d38869e465f819880d1606a603428ce3d0c20063846078ce406726049c44af0cccd0a423cda092c84a502530aee8c0c85cb988507b38200a17310a740a7608dea1a850d4686a4432f019840cc806730697019c866a4336a19ac0ae2d0a96054c02a70cdd96592aeb82c11040142e62cd2911dc0b6f024aa1af92d8c86ab02a5815381bfc164a080285cc44c70263c103e11e446cfa1b490d520d5e06bb01b040db40d7f04f728b11546808be09150496475b024bc0932224c15c79843824b21cb00e700498024d0a905449811fc30870401424b217316666895e045f01271666c86a9035401b680e1c0e3f199d22638131e27ba66680f3608278a560e1841ad42a40cc1a0a44ccae0802892e4251acbf90d86881f020801ab55d1c125918dc895e045f01271661808ce435aa35b91ade86a90356835780da806da071f835f80da2071d038601909092aa2c448f20170c11ee110e45c7a1340163e1f405839044d02760cc190d5206da30391a6326eb092e435e81c24092aa2c44239012d44494253e125c84a34360a1b090d5206ab035e835dc09148b12092c892e46372cb810c72052c0a1082a3d5d0e8dce435681aa41afc06c1024aa128d08e4095e045f058f561fc1272125cb2d80251abb980d82961e435481bf8cfec31b90a56163d53f814bd8b4bab0450d5a0dae436881aac09c686b606e78233909ea2a3e18dcaeba175c0bbac657419fd0321214b00c5605c10e9722a3d0e0092dc03549687837f237f90d5206ab036081af951a444590866048c065f2c49ce23ccaa93a5c870243568393cee0424b918dcb23e18e20ca6463e42db4192a0bb98094686c1436221aa40d6006fe0391069a02c8c14c00a683263193e219b10cda8cde432f032fc0cc4065d034101a5419fe06891925274b10d5206ad035c01bf80e04327d5936018d50c4207b3430c2ee29938092e84972c9a10ce08cbf0341874b163c086ad035d037fc0e04326c17730128d0b2286253be705c202cea18c408f21652125cb258435481b0464a8128e0d4286a2435221978197e0664033601a0c0ce4324a435481ae00dfc325417732456824b225780a5608be02e101271335804b8447b8b3803d9c24b90c2c06c1036d01c000e2804a3430a014ac3bd285c2175e12b884972127409480b6f190f21bf91bfc8dff58fda1aa40d5606ad06bb01b040e000e3f0385036380e26072511222243c167e97da11402bac93e92865e03360c40d3a5891220ce5092e4637218580b2485914239012a009520621031281ecd0c848e3f435481b580e22060a1900214d01e6cac1142648142519fc8cff432f032fc19be06a10336b1ea824b2c7c80938847d16da048d837f237f91bfe86a9035581ab41c7e071c1142224483392a6ed0cc806a4237b062b0e97218d133341c02125c849d02908c40d0d8a86a906bb01c001c7e090f3b21092e46372185863880634431aa313c34ac0642471fa1c810e4486a9035581ac00d7006fe0364836d80e2a06c4023c816490c2804a342e2814ac117cba22125c8e37438ea1aa40d5a06c1036a01b680e281d9b44890400424b2b0d50920847d047f1ccc98cb8a30d17de11fc434b234bd0d308cbf0331019900cf40683033f0198c634685ae1896877494a421ab40e3a063446278c66161e0111602818c5b50a60af864cd61dd20b422948435681ae80d780dff03810c6100ee884420a79a463d284c3186024524bf5117ca49a3a5c0483340b0c6e42d101f611f5e9d2e18bd017290b228709431291b9863722db816de2c0d0c85092e42540479834aa34b90cbc0661069b81a8c237a8f3217de05f908fe21a550d2c8d2e434c21978197e06610332019b00d080d3f0352833b80d06067103518198c237a314058a601dd1625a2948435681c740c6a862114b7a1ecd147ec47e0b5c044214ff053cd24a809ce431a218d511ee04d00627818854cec1f59626a077442d70110853fc23c20a79a18d121fc11a53075048b18968a521478406ad035d037fc48ae3ebe0b420b4f02d2afd0827f2ba2827f2b5b851730eb865f814c00cf406830350030780c2009ae245f0400424b218d90c70862305278a5bd147c049c423e8170187ac8f311a6e869c434f21978197e0662034a81a980d0a05cb460f05a350ba48a3f0311296f82b22daa824b2129016de0455168b849c8467216ccf1141a850d46865e0330834dc1a5c11fc52e104b2422e068c0246c4009466abb4e518691fc434c268d114fc16a15cccc3795bd8bc620a2805150f6105a1175ea16880ec0876256ab877090d5aa5220e3ab04e1ffe0460178c21ab41adc06c306c701b280daa0db7037181b980dd00df6070781c2c0e260716039081c9444ec304707fb01ff00e860766183181de5615484300999a1aa11abe86a90358038dc0e20104f18558a30d23f88695469721a610cbc06610332019b00ce20663088d309982d0abda87ff8c22d612e85a11461a47f10d2a8d2e434c219780cc206640336019c40cc6111a088b03dbd0a2a7942125c8fff030b05ddc259eb08d0251a22f8119cae891e7f0fff02908f3f8497231b91ffe0a8f4294014b00a5607bd43212128d0a2804a41838a16842eee0fde4967a68c834c4062505bb818d50c9caeb242bc0b90c4674a30d23f88695469721a610cbc06610332019b00ce20663082ca4468222c685e125c863646372110860980a8f4294014b00a5606424251a190c60a885a117c128c38200a24b92d8c2e83024aa12512bac84a82db10fff18248f3f820e97b184972ba35115c24b95f52853c18140c0d10b5c05a5180b83b7d512885210999a21d8094686aa581aa1aac1aee12263b344b5e18dcaef814a42bc700c84afe94827aa2400e2086b006af84ccce3cc24b918dc848b17e28c04d09b03017178e0a2d00c8493330dd2813a00a4889ef42568194c5c7c16840b4a28c345f7afbd8200212595ff2846e046f03b3c0ed6040307572c00d0b4228c348fe2bdbd0d2a91322a470c6e577c0a5215e38064256c68bfa50ec48bef02d128c386372bf685df02948578e019095fd28bef0827aa30d0e2085a203580b55c1abe133339a7092e46372bc7d0a4204ad0bed013a0171e86344329838dd09f286a9023281aa14acc1684169e05a51461a1cf81eeea41002e5a18d90c0211fc57b4a1a550d308976032f019900cd8066303f6a4458d5a414500a2a2fad1461a2fbc5f6285a503d8213605e6c09ce46cfa1aa40d5006dc0dd288f910a0a045e045f11d2977c0bc705e3e85211e5d05a102d10a5215aae1eda125c8c6e4547a14940a50052c0295819090946864302dd012905f2e8bef1461a16845290af48171f2f8142d0816b80b4a28c357c2abdfd0a28073303df03dfc1d5c07bc48fe247e108e404ae422a8f2f831b21de81dee150823f92f630999af5382002125909162f624237023781d9e076b020183ab95ede289142d08168834cead8d0ec511fc434b232fc0cf406830925152782d082d3c0b4a28c348fe268d83f6cafacbd74bd651cbca894508b84ccd10fc06a8435481ae17a24bd3c512c1bd4144a81e805e8e0b8f4bbb85fc952b0b2f6422e1333443f01aa10d5206b817a2079d96ab97f282d087c1134b0a30e08aa4a521ffe04c5039683a7c0f06078603c683c790f200793032e2efd82d70bbe178b41360125c9333443b01aa10d5486ae435481aac1abc0d9f06bb836fc0dbc04e457910128d117c26e353c084e88497212740910bc0a53a29cd1108ba06a8497231b90a46064d558b06ac0999aba38200a31b934ee844203568713c3384170e0bbb81b980e0a070b024aa12512b6e2f000417257c109020639591305053c470cbf38fd04014cd92121096b4bbdc145c2418028108765161e8d320a8610564360a1b0d0d8886a9035681ac01c6e0e1f0391070c03c5438fd0e4486a9035801af575dc24b918dc8b6e05b7916282002172d183c05d2454f815a90aba057e02042132c0a1285e4420d01a69230c422a14fc0541065b840091c7e87204390aa7180d5206ab03568367c0dac071106db01ab138cc100152ce1f270811241c15cc87c882812bd496c707608627859d83622a3486e72bad837441c250e1686a9035681b041afca8d20b98861602f2860c86e721ba10d5206ad035401c380da21333536f05a91fbd0fff0aef2ae8d0d5a0d6e036185f490802892e4637214840a44133155df8128d5146865003298184c117c08ce4cf3813b0105c84d92c8d0616045f0678908d488ae0b1312b8097106c3037401c8457709f9634eeabec58290fff02300a30d0b422e2c07eb228b81ffe2e3d03bca16880fe88fde5737a15144efe86c1571286c397148140857da0fff0aef224b93b8493330b87067080d5a0d8e036a836dc0e42072509b42b93009d02e5711e2ab90c0a5611213c4d0401429e0b94508c804540f7709ee8200a789908bc082e42ac28218497222b85c90a2f53c4d092e463722a3d0a56052c5be50401449721178117c082e56f704a3826103ffc1fbcae36113b014080884a03a1c7e8721439121aa40d5a06b0035e81ab00d881a893567057305170b8790a8c2276471fa1c850d5206ad06cf81ab01c3e0fff0999a87187ff8b8345bf807f442d103f790ef28401449721408088416c60bbb867082fd004944c4204959704ab7d14efe9dc30d87050207ff818581fbc9dc24356835b80d860df603908162457d613335bdf0fff03f2a1fd10b082ba102610a30d0b441de61ffe04c41fbd04a3432122dd8d37c4b3caef42dd808f05f220d5a06c34eff05cc5478015c50ae089ce42a9a8f196ee889d8145c29f607ff82ffc452cb75a1c7e8721435481ab40de006ac070fa3cb96e4a1bc10de686f44354835780d60070e038f01b4cb5ec15c50ae085532f7f040156db215c50ae086a902aa0367c456220ba133e13960d50952d024a212555400854654130b8e454705c6835481aa1131c1aa00e1c89b60cd894d80cdd0c6e438581c84539042a20978058353750c4f26870486105d057e43f706ac0999abc08497214a0151e92dc0251a22f96d0418483b841708121c2b70171f0fff5b3105cb42e9285c524be34ba195e11bd4350a19780d14069302bf040950aea84500b6b2b990e992d7516be21c391c3c8e1f435481aac0d5a06eb037f038dc0e460dde038081b0c0e422cba0ec1104f15fe014085adc87214356877083b041c250e1686a9035681c381c7e071d36ef2beb0dbbab0501c6e871c438ea1c790d5206ab0356835781aec06e4037701bf00e000726035901b880e080d6e037401b4969d4b0d10d5a06b406b701b0c0d9406d506db81b980dd0070b038981c580e42072507278b2f91c6e871c438f21aa40d560d5e035401b340e00070e06ff01b4968a42c3c26662bd60a52aa6dc57aa2d2c05c7ab4b556f28b6e05b781490b17c162d695417080b82b22618dc85c51692819090c56b35e0802892e4637218e40b74064d0cd0a2a3d096804b60f13210796814b2450c266cba08fa04ae4239048d8497231b95a1c8a37028e01d69243cb3e50802892e46372237c08e0047103b0ab4110b82adda4488862b167d05cc4a52a5795119c8459426702ef90c5a0bee167f2cf3028104ccc294a904f15ea879d84972b3b0448885c20251a1408266668f608028c6e431c818ac0b820b8f55bca2dbc0a5a240f432aa102566fc11d0246c17310a0413330af2a413c536e2bd602fa04dd8497217312ffe858b024e8473d167cac9142b0017cc121e852a0cab06a1435121a8d0cbc0cbf0330833d80cf40d2e04dfa26f9242c2be7135f2c515951063456350635827f11058200a31b95954064251222189416dc22845140218cd0bfc059902c8a164d15de083f0ab3062b0aebac769636a413d0bfc0bf70387238790e2086a9035581ac00dd606fe06ef01c041abe0b0f028104ccc3da22c875917063644a7a4568339c10050c5605c102cea2cf910bc15862f8e9ba50f3b092e55dc84a38497231b90c2c2c76032128a3444888b6e0319a1708450085990251a18310b22a744022a97cd8315817040c668b8f55bca16342c0c859d42430561831a218d50c560c5e0200a31b90a041ed115f586ddd0c8493330387219280c480649035482a3d2c6806cb06cf814b9139c89cf4dd2813d4133e841e119d040144972237c08e00471049f8102c103c1b774387238790d5206ab037581bf81bbc070103b0aadcc58720634431aa18b40c568a3617ee0b0f02ac81584eb1cb07834c41ab00da20e1f038eac1a82c6a2238637218580c848e3f561421aa40e22182a1c7e8720435481aac0dac0db6038a813c553b4053c09f506640d19a383829905ed08decb055609c69b956e60bbe4316aba48ee1076189762b9e899981408b5ec1404278c17310c5a05f00b3b092e471fa1c890d5206b0038481b108b441c391c3e8710435481ab40d6006b503618357c967c131146341b050d8686c4435481ab40d600e37070f81c88d43461dd0d5a06ac03790387c446262060d5891cb03542357d0d5206b03921040042e5a10a409aa056a42f185d29453a143111fc492a43d21fc60d520d9f09c910301b3f0634431aa6a1834ea487a209ea56253561732578285730f9fa19700c66a229071ba1c710e3a8e3e435481aac0d5a06b0035401b040e0806e803601e4e951987ec89f7840183542357d0d5206b006cf81c415d7c14b8d2ac24b9097a097f09470fff14db81ef51ede85260808114682e625f0026c4273e09b004821494aa79424a41005574615e54815a50482f80b3f84ff232a956329d887ff83fd80ff8ad6e573897be209f17c60bdf067d4d434ae590e6c0746571d092e46372ae3d146e051c03e801971243cadb0088429b50517888a439a221e9111221ab40dd0070503908adfc303e2b0e02811e4e835ea1b010d5206b00387038f8e18424b90d86070b544b064242e2818942c9c17310c4c17ce0b290b6e02e2858bd0a7812e20b988c6e43000180c0c0a079007cf03ff80ba80baf031e018c00cb80a2f15868ac380884ad4253a691fc434aa34b90d30865e0330819900cd206710331aad891148ac9d16de2b3715a321aa40d822224435681409587c1005125c86bd071b81251092a88ef058f820b90c66848402408317d0946aa3e0e35092e435421aa90d5886a9035581ab40d7a0e37038d01b0c092884954251a2c7c09045292171eab21435425eb90d5217f52f850502158b21aa40d7a0dce038181c2409289e4e4bfa8ab2c361424b90d8207061112217110d5a049d0cfda69d82db2aac82cb01108542486bd435f235f91afe86c0435481aac0d5a0d5e035801b040d9a07000376037f80e1606d2071f0abcc54740fff07ebaab550b741005125c8bef031a218d518bc2ad702810406d139c89cf55668ab7916de058d02e28a390094684dd42418217c2cf424b9171e85c202cc8128d11dc164a20e4a4f60b6c2a320f4305a34348a1a490cbc0661035081a74237a6082080284200ab306ab070705c48517011080a04789a557447f23b362e3e1b3e86d1436921aa40d5a0d5e071f81c2c0e3c2284171f0695469721a610cbc06610332019a40ce2066308c2841c808c297df045b22a98497231b9552085b002d8816c80e84078e03ed01fe00ff4063a05c7a1c290e1686ab0356837bc1bfc071206bf02c3c547a0a2f151fa12550c4c05904a0f040144972a9d508240413022481128089804a1074781d2c161e05ca485421c290e1886ad0355835780e3a0a2f06f781c481ade057c4234a1405236c31b954b0878503e201f400fa80c760587817290e12870a4385a1aa40d5606ad037a81bf01bde0dfe0389035f80b182a3d05178a8fd092a862602c8015c9283c173154aa8bb754752a4605878a2d50b94a273035681c250e148d7e06ff81aa40d5606c106f781c4921cc28bc2978871d435681c2cb03c1d140e906e8644f242960d561b0a161e1a894bc105ca82e6231b9176c0602030202c3d228455e849742c3d509c24b90d7a86be46bf21aa40d5606ad036081b180e162a2608b38b8f8477297388bf0b8f9510218cd0b8415670e3b092e4319a38dd0e3a86a9035681b041c7e070b0251a8c790b948b6f0fe1050254231581303f065c0517268982b8a15c1139c89cf442f81080417424b90d5086ac435481ab40d6a06c302352a6b0235c1aa121088b06125c871d471f252e90d5a06b0038581b00a51417310d508d5f4ad5a1aa40d6006f00388061280ae2857042a9817d45df427f83d5c12510da48d5e1aff06bd435481b70282c24b918dc8fff05af816c01fdc87e442c40b8e82e6218594d148af8230a1aeb0a77841c94cdca61d388e41ca125c86c3036a836dc0dd00705038581c582fe2128e0b9285b8232d0b0f275705ee0b9729b614dfa27f8145ca6f60d5a769a0a0406125379058852970a2e4435297a0c6d1aeb0a778444d4cdc68e84e7c15114d0c151020048e3f4390a1c890d5206ad03582173832e292e82541427826681338bf4c3d3d0f100f37499984df943bc8b0f3ddb0bde0c2905884529139a52910f76428987b38287229794b7c10010b968461445b022dc4552298b432f034dc29828c1e0352217490cc81c580339298882002197419be293c08111c4714bea29d8237a86a14352219780cc8066903392222831b2a599230a8cdf4339267280cbc0664069b81a90a53411600b720521095d13870b970496431b229dd149c0a4f024e218e10b685fda303010020c6c9c4714ada19780cd20d371111218710ce499ca06079123866f81a8549cc27f81c6e871e4354835780e1c06d24e6704904248a100108c48461420d115d828a87b194a421ab40d58a4fa0dd0070b085421725125c8c6e5115243810ca84b7a0a001e8a44c688ca230a888a092c849c42c19053831b2888935c847aa080285cc42a58153015bc1f5613fc3d3a24a8139213fc9b8e08c028c31491a1e210b108f120904049448c08a1f8a02846a82c4028b9462c10050b98a90242a58153034c607d54281011108d2424b908860ade48d221bc10de286f24379a15080a0206a9035581ab41abc06c1071f81ac81adc070b0854235fc0b928495425511c5851728ed8cf005cb82b8a15c151f6842002f5a2648200aa3dc09ca885f105d05cc5478015c50ae084e5455702fb85df45a302e64172516dc465a51cca8ea108b87e382c4185687a7a1f8913fea2960a04221951b3092e4ac08607d0d7a86a9036081b200946852b045f017093f8c5c382e2297770ce101ab41adc06ca036a836dc0e2c0721030903d3d374a3cde0d5886ad1115243810a584b960b1005020222223487ff8158c5122861d03a501db40f2807d303f001fe41ffc07fc42620140945442c3d159c1aa10d588d5f435481ab40d600e37039081c40209e06354c248634832e289a8248287a8286c2c3c44e68b42125c8d6e036181ba033f684a3445f014ac3036233a145c28920896213c944ac2c3c9b441e8938408b0f467721170fe311285119050202d701108501c7c961ffe272a07fb81ff40e86074403b303b381e3e07cc03e683edc1fdc27da028109fe850780a2e07ff8a1b94efe86c14361a1aa40d5a0d9f070f852952bcaa8501e7f285747ff8a17d0c2407ac519521ab40dd0072109b4289d84ffe8a8f428a014a03dec3ffc0ef2a858513b21c850d5a232a2bbd0fff50450fff07eb28d250b081c47088b0a1303bcc173142ea84ce026e0bbe87ff853c4508ea27650c695de849723ffc43100568455b81fd10b4c24874ce105fa0483e677a125c8fff053f815000a82282807eb28d250b081c47088b01de5431014f102b422adc0fe885a60ce105b18dd3ca0911ffe27e11411077987ff8a0092bf2a03a125c861606b701bd80df007130467215c8117c04a342568148c0952057d4305a5f99133c06d048ab04218200a24b92eee19c20b6305fa0092884a34240812cc105c84543c4d0fff03bca8fc9239c172d0b0027dd488b253c5275c10c13f24173118dc8634431aa19283092064253f4a22f824184b8871fa1c890d5206b006e701b104efe2a3e0b9885d302f501374272489d8547c3ffc088427e00ef30fff4fbd0fff1239a14547b7c160029e21c594e170fff04fb813f00a720a6e03d623cfd145c277c42180110810fc133351fe81de50d5086aa43562357d1fac86a9035581ab40d6008ae035a81ae00d8a0d9f06e7036d80d860721038809dfc44ec092e463729ea9117c04a3429082a3d0a5804f6027a019090c127a1a125c8c6e4234a1600209e279b429e014ac0a5804a34321218240b7811d94d2b84ae84972172d0b988fff0547a14841ede84a3514f825784f0204e4426d02ef9177e05d242ae015b11a1c8689432f0198819be0cde082ca11d0248c138009d427ba125c84c0025f04a3849729ddd098004be0dd984a393a5a22b84ede99e2422f085d50d5a072144ed0401449729d7c33c488be022f020b9099a2175435681b0c44565a5e0802845e027a84b54417424b918dc86a8435621aa40d5a06b5036b037380d8607210467222f8094685210547a14b009e80642430484f087ff83f59469285840218274184f7213ac271c35b80d860721368b0fff030b081600ef285161398a16250df48df6435481ab40d50070e0368a32784e727c084e7c9cbc2bba4c06125c86ac494121ab4093a4b52098826fc42c002c3c3742216e137101f580fd80ebe03c483e3c1fae07ea07c701cf40cb89c623dda877a145c27011388227dc09f807a843ce284643f4c53c44dfc9c591385a1409382410010b96856c42b6a91890ab8083647090430088b241a1373c140838801c77483d077642811c40937009b88485423f403eb01fb00f120f8f07eb81fa81f1c073d0517014080cb826e50d32a16b8483ca3fc427e01ea142401e720860211747c105282355072811fa0ebf8200a24b90ae626384289029b84d9a8414020a8237c08e0076a03b7014080cb826cf42d71dbf83a6a14543ab424b94d528e6f03c281f100fa007d4024f09af10cb81333435421aa41b9c1ed144ff818483d2c10050cb805020f68a37390dd086e9435481ab41abc06a8035981c380da20d6f098e811a9117e842d2bcb05cc463729a51176c0bb7032003a3c1f3c269c0281052510a2a1ee20c241eba0860065c0999a1ab10d5a22eb03faa1695144c173118dca68542ee0177418fc074b032e09a1c0ef885150f7314bc4a4a901b82d709264a5e41970125c8c6e5339a2d7c0b60074203c701f680b908709435481aa04cea0778428a8f6e8d4481409171410054cd4848b13362104c0a0404423e3d0502022114a0933081dc41dbc077403958998908602428463f050229410514028a814084c86264a1159a1ab40da206e003d9810050b98a34c426401e100f0291e4421808bac0f188c5e030908fa077fc1005125c84120209811240894260b08d3073202d281ecc0f0007b103db28bad08601b011e5d0401421610f5917281005125ca60112eaa1050082a093f025001da80edc065c1315222b83a9498913b980572437aa1aa40e1298320a041dcc4c430a2f09270a2e130f0982c235c28b84c188709438521c2d0d5206ab035681c380dd80def071781c7444f025f452388976425642bde218e172a0d6a8d6e46b7a1aa40d5a0d5e0387038fc0e3a070c27ab04014497210480826044902250112c089804a1025103a3c0e9605024bdd0def0389091b40af88af742db24718234a1ad50d6c86a9035581b680e1c0e3f06d7037bc1cbe85cc4637297640c84a5d705df218480e62852c026d09ee82dc018242be41820099c277e080285cc529aa27dc09f825b842a5815340f8807da07a7243880cb825c30234a1ad90d560def4b75092e445f096ed0d5206c10251a8f09169e3ebe1bdc0af642db0faf8200a17314b3a84c604c70263c0f0a078e03c9010301dfe877e4457096790884065c1198a8c6d117c06c1435481ae00dac246b023c88dbc3c5c939c9b44173118dca53a12c0a18080c0606040302819040ba807ae486981e853d0c86ad035601bb42666046b435b21aac1b5c0def04efa15f115ee84cd02db055a8497231b94ab8a571451b814740f329333445701aa10d5206d606e7013b909c4065c3da31333443f01aa10d5886a9035681ad40d8a06eb06f701c240d8606f603908957c20040a2e0e68a2e787afa1e8d0cb86dda0b988c6e52a808ced0c3c0c3e07afa4da10d5a071d032e028b92a441005125c8c6e451b814700a3a063d12a387a58f24863383cca22b808d686b5435b21aa40d5606a8036d01c501b5c1eeb4f7392fe83fc01fe81e7c8a2e117a1b01929621f2c0cb8252e117581fcd0b4a94b649a00502469b2510428c01e100f840f9e03e90947d4a440771520da31f824586a25483a89ce4a38854612879002928c01dc5483a0516311d0401520d889cc45669865035681b440a04935e0cb8940e125c8e3f4391245dd0d5206b0035a81b1119f4185815eca3480af5042e09bb092e46372933d086024d0127ba28dc0a38078503e201f400fa8921e49e087de03f088f0821fc05020871046b82e6293a9176e0502122aa2b58e2c9c559271a1e54456686ad036881408145c479249bc8502122a817290b6c1fca44e622b34c3281ab40da205020200a8d1d48d485b9022a043f8105ca3e708d5241b484b24c6474f01d601d6c076803b60931d4836909a0a048f2a4912848b1249016b8497e24af43c9242b83ef01f84478410fe051788bac0fb093290281011080c24046b49cc03d39115c13b7279522eb03090140849528a2f02211494822104e602036a4550356817250b9486ac038e816e0493a8a2f29790c6e5168019090b821eaa1c6e871d435481ab40d50070b0d44a2ac8497231b9146e051c03c281f100fa007d402d724879241a91cc3b941408145c0a8f499aa3c5923009201483690a20b96a47248dea1a850d46865e0330834380cc00d2e02c1015b138a4542a46fa918a0a0491a2080285cc420e05f3c2ad441d8220242960a4213ba08d69178468f05820a78871d81dec077c076f23ca8200291702e5c10010b96877451be8160829e223e20e2c870842b6416d808f2164a0e12870c4354835781ade900e0b6c05ca4384a1c290e16870c435481aac0d5a0d5e035401b041bde0d7e06b786a240af4857c4f6da156008ac054211ff846a921a890ac351205163db7040142e62152c0a9a054e02eb015e915ec85914457110183caa2da8dd0a161039e48bac0b4a3bbe0b5c1d32086005ae03bc01d340ee405022943052d094723f40eed077142d407c8920ca2d3c3e44905d169e1e2a22509056169e3f7e482287480dd0a160873b48ff1169e1fc60802892e463721aa00d8206c8071f88ffc105c84a3432121218839c11a908d68454022b01005280024ba0ae68d26169e05a503b003eb847e68f7e14ec111a48efa3cc82c2216e83f1a44590cba86604331a19780cc20664069b81a8c0d308d2a09b08f9a085a8f960a501442145c57960da806da45c705820a78a32491a487e983f1a8bac3f6c1408145c1a674827a387d0e2086ad0358040891abe4cce0a8c10024f6d046983870bbe8637231fc088888720b026082309489aa4566a273035684ccc145c5c46145c5c3e45c80a2e24bb0456216d040142e6231b9088823a109b4219090d5a05b8035601b441c3e082e498ea117809b206b5435b21aa40d5606d4036d01bd41bde23a30274027b90a7a09ce4be0117a845701824959c14b0080285cc422204da10d5a06ac070f820b9263a845e026c81ad50d6c86a9035581b500db40dae04f7213e909d086130c02a22b8177c8a7f030401338278c17490d2a8d2e432f019840cd806712283040051ac229d8237a86a1432f019b01a1c111b0923236f03f801e2c0f3aa3220fdb04014497216d8169e05ca4384a1c290e1886a90355835780d5006c10363035bc094684560234a11ad095c842a029081df841748ce922348cdf4338a19c90cbc06610332034dc1a5c06a446950a2e3d9b186508279a6782c114c182c222188457060b84972172922808709438621aa41abc06c106b7811a908d6845d22430a2e465d040042c1062b829e213380adb072143569ccb83fb21694a5e422b84636903108d31b0103cb24da10d5a06ac03688387c294a904f0f8109ce82c1015742b6428b80b4a1b01513993338497231b90b4a4d2a125ca2fa435681bb4461886b5435b21aa40d5606da06d7013b90a780521096889ee8497211a5117c04a34290813b90dac8dae436c21b650d5206ab06af01ac00dea070a06c781be4dbb424b91adc0daf0234a13b9117c88ae125c8c6e45af816c00f1c1333432e01aa1210817220b040ab70a78856c8e67849083cea6dd83d4c1608dd0c11103c4413a04f7424b918dc8b5f02d801d940f1c07ee428b20908200a1731131c460a125c8c6e436181c2c20ac8b5f02d805c6916624dc0263aa2c2280b131d49aa2509887f44b1d41581fc2151c0543115a05c682618145824a416e42e5424b90b9284b5253d0cdf4338a19c90cbc06610332034dc1a5c06a4298316030b9522330e17072108012260842f89ce827c214f84fb41bc817fe15ba0b9485b9297510d109dd0400424b234b90d3086610332019c40cc6049c48298408834aa34b90d30865e0330819900cd8067103319e5082800f3f8280077e82a3040091c7e8721435481ab40de088c20b988c6e4313018948ef424b90d86070b0c3505ca837918678637218d50c6886252323092e4637217040b8406424251a18949b4c2abc2c8c16d8349070c218dc8cb6032c86428356245550d5a06c30390862408544173144c6168c0200a17310ae2857042a98155030f02efa445c1006125c86c3374506c3038581c84351442a2449285000f3504014497269dd389e170e0ce101ab40928849546b701c140e1615b70ae797b182c406854c08c16cc5c7c891d422e3eba448a8b4f1f5d22412e230c6e438581c8495f41ab42e1c19c20bbb835b80d9406d506db81c580e42079a4dd2818483d3440890d5a06f24461185408031af1260b062a177d043d0220882e83569a6e829084a38d0b10e08384a1c2d0d5206ad0360835f8f6dc42105c7c1001092c8461423122278113e49ae2978956a0e3b0eff02c41a9482002172d1ffe21f642a4015240a940739075b83c380f8207c303ec83ed90fb80fbf02b6a34390cbc06a108de887e113ee04fc03d321e6909880a2e108c8fae831b2303c0c8a15d20c6c953b22fb0fff10e9a13140e5a0e9f03c181e180f1a0f1e43c801e4c23fe8782220419b20d8286c3436221aa40d5a06b0071b8387c0e4470c209880a2e43b5040142e627d2040f820ba0cb821d50896a13c842401df626669cd10f15063647ff885b81fee07fd03a201d981d9c0f1f03e601f341f6e0fee108e23038153e056d46872343d0d12865e065f819880cba0cdf035081a9819bc11bd10ad227dc09f80539029a029b80f588f3f50bf028b80c20063843218868d088407794248a12413c423dbe125c8c6e47ff86ecc431a0642432c814b04326852107b7a128d0c44095e0647216d082cc185828488a8f42c4a1ba51abc37de0c2c0e3f49bf21aa40df4162608008fff02a803f79081085ab021105b182f6288ef092b092e42a181300097c04a34361a1ab40d581333376706ac09999bb9835e81b10f6dc172d0ab813df30410496431b21378422c8518028c828d81cdc0eaf03ac81e100f8407cb07cf01f4808c004c402810848c42588566153e45320cb80a2e10aa24ccd39a21f2242529c4d468721a210cbc0661034a81a7442508538053b084e40f4887c845a7873442e1c19c20b88a1ab41adc06ca036a836dc0e2c07210dd287988200234390d12865e03310197419ee0cde02482124522dc0408423a87b18218028b840b01f250ee3061c4607041ac0f309c200f4904fc03d2284783cc41970145c7082145c21190f9105cb4e26a53806874197038409cd126670400424b283b908d8046d0237023780e520e9e03ac03ad80ec8076803b6010080806092f1078a122c316204c40281083f10a7205340537196e8c5a270b808601576454f815a10cb80a2e0cb221694156e1d8a0e9884c3028b1c7c8e6407b9508601f00028101005125c84c4106b21050082a08df0238012800ed4076e102c01d350a2c0492435ea1aa41c7e1002389f20ca429d046f5388e06a14351a19780cc20d0e0345034b82a0a172e145c05cc463727d2d414c85dc02ee81878187c0c7e03a581970169e0633471ba1c710e3a8e3e435481aac0d5a06b0035401b040e0806e8038581b003c9c20580ef906b546b721aa40d5a06c106bf1ab38200a24b941288412020981124089404a20747823390d6a8d6e435481ab40e1c0e3f038e84008e184820d0f1c07da03fc208582d402e390e12870b438621aa40d5a0d5e0354035f81ade4b2640b01f250ef1204c41030b4f34cb205803ba03b781dec065c40ef04d9022f067b9139c8bde09f505cb502d234dd0d38869d432f032fc0cc20695034581a640d10206930351ba50a49040042e5a18d90aca042502ae07bc50ba4882f020c830380bc88aee43228456ce3cc608109f871e60b9691164437019750cc6865e03320333c1a1c068a034c06064f86c10050b988c6e4245816a03ffc8bb605db818080c06060505d7818f00cb820270c10213f00f5c87a14f4321ab40d5806bc06bf052dc092a84944c0f866ed11de06c24810020b90d56160a022f036d8a69c1001125c85cb431b23ffc1a6e869c434ea1978197e066103470347c0d2a068b034a01a640d10058a0f41a1ab40d86070b0fb6a1594084a0ab702ae07bc50fea85d2441781064181c05e44577216cc0c8a05b545c7a12908b3c1970080285cc4fb62152c0a98054e020687e6d09f8053407a723cd93f5c1fb803ec27f840ad08d0e4687a1978197e0cdf03470347c0d2a06a1035301628eb0c10010b968a9f02a807bc5084614e0024b224b90b968636468707ee4183c05d2434b234b91a5e8cbf0330819880d200671068f01628206a859842df02df816fe0c4f031c212710c8604a40b43a18340d521343436099e18fd985cb82e5a7ec00ad08a9f0e9ca1a8d0cc20d2e24c10d0e432f1f9d82002172d084a0ab702ae07bc50fb0882f0fcea19780d141d394351a19841a5c05d246071f9c83509d3982bf108a8200224b90b96863647ff870b830408d37434e21978197e0695035081a2c0d2806990fb6a1594084a055c0f78a1749105e0419060702bb90bc885b30310819140b22863842daa1bf91bfc8dff464f012900d5206ab035683cd90d8206be0998a5894251c60682e5c1005125c85cc4f92a1318131c098f02060176423c89f4406cfa1b49304086a906af034dd0d820d7f032f012550928868e068f823b811ee058a0251a120c2cd0878c462782adc2cc47c551f5e7d1a0d427642099a045309e31f1e03c59f42827e0778c77fc7cfc0fe07c96189e18ce125c8c6e463f019700b5c14bc471ba1c710e3a8e3e435481aac0d5a06b0036081ae40e0806e8038581b002b6e04954b80212a047b41060083214260cb805ae0d3ba5c38338417770f669cae8200a24b908240449022503a3c0e96065c02d71e26873f03bb9222c9c47427e03ebc0f1607f03e1705684f8385cb83f9019700f5287ee3db1055c02e9215f8e55c16940fe6734e08029a190b99092e4637228dc0a38078503e201f400fa804c4028101970145c0a8f4b8722d3c3e4c10010872922e081104d9105d06160bf3060a830b027b909f284da0c2904cd022984ee8e58227dc09f80539029d014c00a680a6e026201970f6cc16a0d59c457835ac28b8f62470803cec38dd0e3a86a9035681aa02666406e125c8c6e451b81470547c24b918dc8b5f02d801d080f1c07da03fc01fe8f54c24b918dc9c4d46872343d0d12865e065f819880cba0cdf03470347c0d2a06a10353033783d428b5f02d801d080eca078e03ed01fe00ff41ea205c7a1c250e1686a9035681aa026665c46169e1fba0b988c6e4f3707921176c0bb703010180c0c0a0641074781da8175e063c03d721e853d0c86ad035604ccc3d168b4f0fe11e890fe112fe119d1e7102c507a0c77b436bc33f68521346f06ac06bf038d8092884954c0f823dc11dc08ef0cdda1fd5204006c1455b82cb918be06a902df16878248212453c421ee20b988c6e42ee017740c3c0c3e063f81d2c0edc1e490319a38dd0e38871d471f21aa40d5606ad035801aa00d820704037401c2c0d80133303dca1fc93c9c077c424827884248c1005125c8494424aa56dcd3e42d3c3f9424b918dc9e34451b814701cde075a03c281f100f4a87994547a37390dd086a9035681aa00e1c06d109999c168200a24b93c3a841202098112408941e240f13211080e5684904248a78843994233921705c46169e39fa09b0668a089a253e08008496423a011d489541001080284964497217313ba88416026302638131e075002060207c175c05d9077fa77540f169de3076f21241092288f702390733c0f189d2c435681bb41bbe0dff0381015640ac21de90ef5877cc094684a4024e211f034601e0218dc86c2436221aac0d600e4e03910770032142db80c4a16560a5608be02e1012e10b40862b3359092e46372110823c89a1406cfa1b450d5206ad03608683533f684a34328166885a7878b8200a24b93b148415046f811c00ea89dcb45a787618edf81d35092084914e6781d850ec69d2c43568387c209e69ba0c1a6cba088416c609271a774bbb86708e57c7081266686a8435521ab10d5206ab035681b581b9c0711071b81c8c1c1c06d5039087235151e96b10bc715e4849721b0c0daa0db7037401c141c1e070b038b076593b3204a3429594c88497212740a42607618dc99e545c7a18e40a581a640b7b06364637216790b820642432192d08200a24b90b98858a0e932152c0a98054e020683cd91e9c8faf45a78758509208491447b811c8399e07d84eb3861dd0d5a0dff038101c740b28859242cf22cfd0c620b6f02e10465522c0128e3a5886ad06ff81c080b2485c50b3d092e431b231b90ee884420e9c81f61156e1d46447b812510d7a8d7e435481ab40d820e3f0374018400c7086430321214b0151e85210251a22f897c412590b968636459722dfc16fc049c431c216d0181e0c8e43d9a1888930474b10d5a06ba06bf037fc0e040494424aa120c11dc1a054315817042cec18d918dc87210727818340c2071f63a3204900a1f8744539a213330ce105c382e2286ad038281c2c394c71e611ee1d0d0a1f8744539a213330b6301250e3cc1ea50f3a8eee42211c208248a11c8399e1cca02e6273c80f52879d43f6a7081266686a8435521ab11abe86a9035581ab40d600e37070701c84391a871002e9817f8350a5712092c892e463727344266619c20b88a1ab41b1c070b03908393c39a69cdb024e21290094685c205c7a2db80c84852d0315981e824b224b912bc04b00251a70190a420b6f2d4107aa4e10079e83562472ce4fc1001092c88ff224d1124081106ac26670b4f02d287ed8200213f8388e10720e5e870b83932856d42b621540109c102214ec11bd4350a1a910cbc06640334834380ce4046242b62227c113c424a29e271362e1c06ad038281c2ce5341259181c1025484522538228c1005125c92ec0e2785fa0092895b7310706a846afa1aa40d600e3703881c308e472461519be8671432f019841a1c0d37069716ab871b81c40dbbc6b70230c17310d508d5f435481ac01c6e0710082782ef90c68862a031684cc533ca852b2fe5067009391b2e2b7104420ccb216a03b041dc138403b7e0a2a1ed2092c85cb431b27164389c865e033601a100d0c0d37030e230780c2005d2469721a610cc20664033881a8c0cc6111a031c2445809228490432304d582240127238ac96f443031510888b1c528331a19900d3049820800856d4a84856c82d716c68a6f85cb82002172d0ada856c454f81540e1145441181e0636433025ec90cc2060e2a2f04014497211080b5c1a774ce105c382d8c17770bf4012510d5a04a3438281c2c09026e8e169e104f350905cb431b234390d10865e033081a540d42069d030e23038181e536a0aba055c205f1bd44aee86ecc117c052b0467270550d5a06d1070f86ea0ddcc1b280daa0db7037401c580e421ba54547a1aa11abe84ed035481ac01b3e0710294b092e43cea2d3c37da84300999a46e00d5086ac46afa1e790d5206ad035801c241c6e06c3039081c400946904f05b784b700c6a86252bc9092e4ce105c382e2284a3435681c2c0e260721039282d3c2eee061605b782e3d0b7c11b403cf24b700b8215e44d31018942f1c060c26d3092e4aee86ecc09468521022a8233908bc1bb94356836380daa0daf037401c4c0e421a324b4ba2a3d0d509777426685ac40d520b4f02d701ae094a410050d5806d1070f820b9099a52960b9886c14361a1aa40d5a0d9f070f8413c294a89ce426712b9882792ba8bf4055dc24a4100536a024ba2b6e20ba2d16128e0800849647ff81014080c044604470223c08900937039401cb00e6c073803a081d0d0e8c07490d8d227dc09f80730472f2131036d09333435421ab11abe86a9035681ac01c6e0721038804008145c104f0d5b018d50c689a750e7d104f350d092e4457011a5117c05720251a14840b7204ae42e5215f115ec8608058f055a832e028b82bba1b610980a11a9117c4a0a0802892e48a7a2c3c0e789b4342d085ddc3384170e0b88a1ab40d9406d506db81c580e421b45429602a3d0a4204a3445f0532033ce04b84417210b8c15424b9366631ba125c8c6e430c01834183c1b2b455b839fd0b4a17770ce105c450d5a0721072786cb80c8493314291014ac3464128e0b82052c0315865582e5a6c980ba4908a454f9230834aa1a590cbc0cbf034501a340aec8aff42d9816f80e7c8b4f33d505cb426206bb43608865608dea1a850d468a2e032f019840d140d2e028106c1d161e0c1e039e26b302e946a541cec97e336071ab636010e5e439e25774960c28b8d7c41a090d06865e065f834dc0d2c06a22983065c028105c450d5a10224d4d26aa4d5941731319c8bfe02f585718d5b06b2cd71419a50cd6865e033201a540d420d3e29830c0f0cdc06388999a1ab10d5a07210801028b8d6ac19a50cd491ea432f019840d2a068829bb133346afa1ac00e20104f091522c3c3534873c46071ab282e5a1958237a86a14351a28b80cbc06610345034b82666844406afa39d90d6007100827848a9161e0c1e0d1c873c85a7873e89b88e76824004908cdd849585878453d0e78908a454f81a292d46865e035091bd86070397924da073c4587822b808d686b546b7a1aa41abc0e3f03860400822f0172a0b968b0f039e25a35181e538a0b5818560935061a080dc10050e42937e4356821fc10ee44ce08a620ba312017260802843a021f082e831a269ec31ac18d134ea18d61afc071d024a218d111ee0c4f165f08ee310705cc4637218ac0c5a61160d5812ec2e2305cc4637218980c4a0bbe43150642831290ff82e62387c0e3a0634431aa18b482841894321448a82666171220450521151f05880fab0e37438f21aa41abc070e347d040142e62152c0a9811a90fab1a3623f9062508f506251f5f0c6e4b8702a3d0a460642471fa6700390c691c151e892e46372148c095a45ae210a172a18dc8dce437521aa40d600e3f0386819090b74172a0da4104f0d1625295307e273a0ba48c0e2115045509e106984908219900cc6445a08028455345f04750811169744672133497f438dd2bb6040142e6231b91c6e871e4354835780dc8070e071f81b480c8489ce44e7a148c151e852e426c81368c1dc11f424844ba0637450988c7c13f01dfe877e48f22148408aa16980da3092e430b01b0c1b6e07160251a18500a5627be125c8c6e4251a23d90d8886b00391019090c4a0b6e0b23092e4361836dc0946852b045f04f9871ba38f90d5206b0035401b040d8057660b9886d1070f84d88271c2e3d0e12970c0e1715dd022988ce8cd0a14ac998c357836945774467414ac251c26f9339a52fa18dc8fff03fa25ef82f8c16c6082781909092884850ce8a563c0c4818d60b9897be0ce3218b45df41001137c917f30af0cdf4cd821978181c4ba62f7c048508278563c31a41b050d8686a903568367c1c6e0e1f2d7b092e4a5b823b8251c183891f414a02ffa0a8f424a243d837445b18333212520b9686714330834b899bc31b90d9086c9435481aac1b9c0709039002a3d21a82e3e0a50287e125c8c6e436181c2c0e4204a348c38b8f83548e3784972120821f054ea0b96996344fb813f009fa04fe029c814c00a680a6e03a9a1d4532dc848b032e05fa0302218160b6301d751d7c8755424a265c10b9a0a9f0cb903ab932ea865e033303438087215b60cf2068204d7050b829405fe8bfec172d29c0655a26fe866d465f819e019fe152e42e5a1d55268e85e2141d195332bd04de032e0654c32ba85380c6795768c67855d90a6c11bd4350a19780eaa8cef067f013309a3c2efc09bc18a50c6f263c0322618e442e5a651d0a6618d80a9319218c9181d31316884380587814081d7c8c0e054f818710d38869d465f819840cd0068b034a019b80d10137f42b422adc0ec49712038581c84325685b332490c6e47ff82e3d0b8206424321816d429ea2bba0916191d0c8f2303808c0547e161e3afa0b9685e302f0017840c38869c465f833fc141e1d5621041afa125c84300c4621a750cc2066e0344062c00e988445097621d750d5086ac42b6a15b10d5206ad054f02a7c0d7a06fe038481b0c0ec08ebe42db02e3d156e076242e10128d11dc059242cd04938657032bc0a6c053808dea61b90d42848b032f019981a1c18e302c4075d8c70015b508c010e60b9685e12fbd18c00c5aa1ab40da20e1f038e98d082f1817800bc2061c434e232fc19fe05080eab16bd428007518200a17310d5806d103790387c177c92a142fe015c1157e0bee04172108027341005086018b903aea1104087a18b7105d18b4497621ab10d5a18770ec1074c4c58262b90a7061ba091c8a6f123f066c4337233790cbc0661033101a540d3a06892d5705800c50a11100b041d760b04075d4200a1731312286ad035601bc81c3e0bbe42fe04a850ae08abf0417215583b041408ad1c24b930b431ba0a0417e8302d061c4824830381d7c858603aea54580c20413211de04a34240882e82e62612830fa17c10ae304014950a61280aac0570455f882e8497231b90d86070b0390842a10b928b6e05b79858853b046f50d42913226ff05c942dc916783568387c0e3a614a125c8c6e43872387d0d5206ad038481b0c0e4210a842e4a16e40b7010ab094704d308110401491c821dc10fe20ba0b98984a0ad1218d50ae0857142fa817a45df448602e64173118dc862e031602ef90c48190a092c87c503ae839d824e410050b9889b704db057cc5df424b918dc84a34360a1b090d5206ab0384838380b92859c032885c48497212d00946940d0d8309ee4274213b0467412591a6e869c432f032fc19be0674232114e60c3910470803060d0cab17f2151f060d09f304ec151f0568454f926082118109028742c3c21c094f348c7a43f8af9424b90b1015a348c7a53cd0d5a06ac06bf04b1d281406b5495810e382e621b441c3e13054be01362835493438637216f496c424b9090405282263092e4241013602630128e181e323a125c84b50a9214b78adc8c6e829585320151e8b8f4ad60c6e831b218e1183c533e2ea02efa125c849d2fab05cc42f2817a04e7c172d183c0c2f084505d2883911e0876781d5526c293192099092e4637212b40a461191171f092e4bd6212a4b63c3ffc79fc1a4529b01a4a0bd20bce0c6b04014587823390ab28409117f08af095d06120f530e3f4acfa1aa4090a06bd09290555177d04da20470abe177d070e470fa1c410d5206ad035801af40d860d5f2bb311bb0e1d050e491906a2892405cb8200a20b92b1e5c260d5096020d5517034200a5e3108120476024aa1af50d7c8d7e435481aac0d5a06b3071f81b181adc06e80547a5e49125c8c6e431c814b02bc884ac045f88ce8637219090b74118d095d0624083b064e863725ce02f0c86390b90a18a8b3d45d2d2ed6977142dd1781884206a88bbca121421000bf70ba822e3d1abc07080b890401441721aa11abe86a903580367c1c6e5c1218dc96e24321223b81c7e952d092b04014637212510d7a8d7e436021aa40d5a06b0035401bf00e000706071f81c2c1c7c082e4321216e8171e85c4431685d490c6686250b17062d02b00b3f8200a1ab80da4082e426e09ce82e622ef92dae870e470f2387d0e2085ba035481aac0d5a06b0035e81c241c1c06c306af812552c1612520b9885d30b9085b5d0c4805ba0b9805868319c5bb820ec064e48ec81c8d0e488725435481aac0d5a06c1038c81af82bfa16f0092b092e4637218e42c488652032882a3d0dd086ea435681ac01afc070d024aa12a85c7c1ab40da20e1f2de50a8f46e721ba10d5206ad038716f383542357d0d5206b006cf81c40b5ec3ffc2d8e88ee1fbd0401471ba1c751c7c86a9035681ac00d500d6e0360020b921f2233a2de218da0da2071d2d7b15070cc104944ade0c5f8200a38dd1c7c86a9035801aa00e3206c0041721251090a048418bf05cc4637219092dae8e3f4390a174c0d5206ad071712b1821608ce8200a31b90c848e3f439021c850d5206ab035681af40e3406ac0810055990928956818bf0495435ea35fd0d8086a906af01ac00e1c06d2071f01731209e152c031a227390bec2efa0b988c6e430b013c109dc864b25230c6e42dd019090a5804e90b5507968a6e861c8497217310c2c05ba025605a7d252213ba0c38857548a3869c822a84ae8497231b90b7404ac0321213c10a5813a60d5a0d6e06d781ba0119c84ee427a0a8f82f2214251a6c86620d0314e40c6d0bfe22d30c6e438581c8421562e3e18dc86bd038181c241c6e049545c7a59f0319c24b9095204ad251f0649058f85bd8497259b50d5a15e4425502dbc092a86be436021aac0d600e2f071f139d86bf01c600e3a04954aff06338637259842c58163d4319a1924273458be0a7815f84497231b9096604b50b2ba19280c9a15250c6706160b2321ab40d740d7e038e812550c6688f6458f82e3d0e1286a9036d01c50268689ee0c2b0c6e430b036dc0e2c07210727827b80c8486150cab092e4b1a21ab41afc0494425a012d4151e92a7171f092e437401c2c151e896f171f0c6e437401c84995c24b90e3a8e3e435681ac00dd006c0294704b40929092e4ab32572c0d5a0495425515e48637219091c7e96020e41092e471ba1c751c7c86a9035681ac00d5006c1038301c2c0d800495424a212a82b78476a0802842e091505b6058785ca82e102cf90b1a2e3e0b6c1fc20d5206ab0384838388ed423b8627412550928892e4ade902082d58fde824a235fd1abc06d223c910840b93099e105d06ad035612c78200a24b9085c04810251a12a8095215e4435681b441c3e104f139d0c6e437401c2c0e420a8f48570b8f830907ac835aa4ff90d52070e209f04954ade049485fb86348200a24b90946848a423b035dd27ac20ba085804810251a12a0467417310d7a86c0435481ac00e1c0e3e2ac705cc43542357d0d5206b0071b81c40ab1c1208ac841005125c84852b2506540b89107a0c71092e463721255092888ef023b0128d096804b50547a2e3d0c9a16f60b9886a846afa1aa40d600e3703880486031a4162081141c742acc8bf60c6904014497238fd0e428722435481ab40d6006bd035601b10092a849444172120c08ec128e08028e37438f238f90d520d5e035801aa00e1c06d20360020b9294a883e092b092e435421ab10d5206ad035e81b0c092a849444770120c251c1001092c8fff0236811b811bc0e9e03b201d990ed0076c2abf0b4e0ec105880356901b8242882e885605c982e62387c0e3a0bbe431a21798319c1aa43874172d0cb80c1e02e921a550d2c8d2e432f032fc0cc2066c067f034dc0d0606a3030e228b82a50154a43b0254f8a7e41d312a46153e080da1ab42a82137f4aa0214d4a9941450a9fc14342a743aba0c6c8b0f075f21840a8c417310da20e1f038e854b0209e0bbe43170634831b2327c0c7086442a4310810eab06a90d7b05cc4a52a413c0bd418d6169e1d820a28142e0a2a1d560e3a90ac171f0a5f0298937f85070755822688ce830e245290d3a843943308cce830602db83274303c31c41a8c31c41a850d46865e0330834381a5c53760cba8660432f019841a6e125e0c39055c0ba5055123510d2e433081a8c9684498108008c0e054f815a10afc042502baa20bc2044406d231e86ad047701ab01afc133c28c1049642528451880da43d824a4343929b01a220cba86604331a19780cc20664069b81a8c0d3053060c6c8c0f060f01840a6f418711a6e865e034a92608a67863882e5a15b523fc15b20ba4860e0c71065e033081a540d42069d298305cc46372180c0c0a13e20b9686a14351a19780cc20d37069710e58497217310c2c05c304b704cc409d04c8a0b968636430812bc826a05d285b7064282e6252c4637424b91c6e94af21c704014356035f80928849542409044830f030f8319c24b90e3a8e3e435681ac00e1606c002e4a12d424a4502c31c4413c4e7c317c319c4a8c24a4409024ac28b80b988c6e4a4a051f90c3c0c3e03be219700b5c101b4319a1ab438ec24b90b988bb605db83bd90cb805ae080da1ab40d580d7e024a21255258e9426035aa35bd0d520d5e036081c302544128e125c8c6e4a16851850ee88faf432e050fc2044939808c7a1ab411dc0d7e038e84cf00928846a42598128d0d8286a90384817290b928b6e058f819090ca218ce0cb8517e258e1252287e1022435681ab01afc06d10a2903b7d0f3a918f424a223b826784b1e0802944842908501408d4846b4948013b4105c842d09c7143d422a8509808d6918f035b23bb90d560b6f25bb0b4f02d70eee8497250b81ddc8b4f099e04680267c046a4547a12d8094686c14946a1aa426b4459a0b5c505e080285cc44c701e2d1dbc85a8213f04b30947092e4254135c863724df8216e4f7a125c8c6e435aa35bd0d520d5e0360838fc0dd2132b0947092e48112463d256006ad0251a4a081afc06c1424a21aa40d6a4b1e181e1872125c918f424a212a4258e8c6e46b7a43191abc064d21f506a8036090048200a17310d6a8d6e435481ab40d50070e036882739139e84ce026682ef909b820ba0d5806d104e72273d09b24b9a08009116088d015a50aa0058a0204223fc0b308490428a062988838d37897e82a3d241286e9422f035789aec1c2520224dc20d561aaa0b94926c0b930c6e430b014f00c9a05ca4384a1aa40db40714234f092e4637219090a580a8f49de21c290e1886ab06af01b881ade05244255846b8497217290b9284ad02e1939c8497216e00b948709438621aa41abc06c106b7811a908d688be2243040142e62185814fc065a080121c8126fc86ab04c70263c0bb20db6038a91a78627063389c104a382b10adf835681b448f2438fd0e4486a9035801ad40e1206c420310c6e4296019400ca209ef42e4a421036d431b90a50062c265d061c4607126082d602d3c3f1c2d3877741b050a4886a90dc3134e0e990e3f4390a1c890d5206ad035801ad40d5806c4259f040142e62152c0a984d96169c1cfa0e12870c4354835780d820d6f259f07090b950523266d0d6e096a21158235c1f5523488b4e1f5f04ce177d0400424b211b411bc283a1ade11aa095412c008d70709263d0496431b214682824125912be44ae263a86b6487f21aac0b72045625bb0400424b211b408dc247a0b9285ca42e1122082002125908da08de0a0d0c6e471f81c9897cc49e50b8445562036912e26030d6f48632357816dc43ea106c12460c1c174a0b74193a1b9c9011084604018356932d863721ba00e4212ed151f06dd0370131f8321214b4547c24b91b9c86ea435481ac00d82070d22d104f944f7217d030a4141428842db82e54100508d4846b422f116f896106a182e621b050d8486c3435481aac0d5a0d9f06db036fc0dba0e1f0271a1414099c04ea028822ef90be427be0b9886d1070f917c85a7078a8200a11a92520045e105d052b045f02a3d254a11aa0caa190a18dc86bd46bf21aa40d5a06c8071f81ba009708a8f42e181488321410050880043c105d0d370c39072108c390a88266882e849721aa10d5886a9035683738215084ad151f06c6095d092e4637212b40a461196171f08be09710476105d04cd09c7092e46b701b0c8d3422f8251c184031c41005125c846a4235a1178117c4626092884954200a11a908d6842c020e882e832f0cfe8457046b86b7a45e42e54190916dc2e3e0c70904924c104d9139d04da177d092e447b812cc0a1c84d009f505720af91076062710a58497243810d5a0d7e024a212d4096805c94547a1c350d601baa0dd28d5e1adf04b4151f04b50b9305cc456f217c02b8c24b90d5086ac435481ab40d7a07090361812552458172a08f412ba09dc84f042f4060a8229846b824aa43d8854431b90d8286c2435481aac1b9c0709037282a3d0b9286540a5d092e435421ab10d5206ad035a81b0c08d684550947092e463721ab122aa86ad02e081b0c0e4210a848c384a38200221bc918c140472f4413c8cac47e420441bc10de486f3435481ab41abc070e071f81c2c0e3c4876183c174a0cc206a3237b078845ff810050b9884c604c701e2109cc85ac06cfa1b450da486a90356835781c7e070b085421c78915c172d0bd826ba0cba86604331a19780cc20664069b81a8c0d3011bd21cb05cb4334a47a90cbc0c0e221105cc46afa48a90d6005fd05fb01c405df432fc341c10d0204445202b4418a0287419750cbc199a0954128e232a17260d5086ac48aaa1aa40d5a0e37039084654854427fc0a021e5a094685c1230f05a20fdb05cc42d6017290b92919545fb017f45df410010b9684d208380174922fe1022092c86954697219780cc2066c033892028547a37390dd286a906af046341ade11ae0938911a023f04908280077d82f0017b42e94172d0bf205f80ba5045a09390496434aa34b90d30865e0330819900cd8067103318127122341116023f048e8334a19ad0cbc06640350834f88e6410050b9884c604c704e3845b846188a10cdf832122ef90e4286ad1c3f05c4171f0c6e435421ab10d5206ad039181c848ae436f823908c5e0a210b6f02e28162c2cec46f430e41ab4390c16b80b581dd61aec0dbe02440a1f8497231b90946896e02e18233d0c8485b808b306364657106c84e721aa46cfc457832142adc08fc056c48880490825c811f809648676467721978197e066c065f04458248413604f7416b08d241574204418504f7c128d117c11aa20448ade435686f282e1117e86e721ba50dd486a906af01ac00d820d6f0386901883090f4e82e086428637218d50c6886490328864284a7849c824aa43d881141005125c86a80360820b908a4128e0b74190a0cc21a32092c8977025d049c828b109f835ea1aa46df413284dfc2dbc251c43a030e4273d22160bfe177d0d5e0e1905b921fd0401471fa1c850d5206ad035a81ab008d68454105d0400442781098802c1729210a190a0bf82efa0b9285c20947092e4637214a40a5404a3432121b110d601c8a0d5238fe084c10220c9c190a22b218da0cbc06a121130400483c8408835586b1835421ab10d5206ad038481c84828c3ffc1cec85880e8705840607015b521ce18721a1e8cbf0d1706364308841ad210e18e20cbc34de22341246080290a8435681ab0105c84540235a1ad51ade86a906af038fc0e18429a0d5820ba0cbc19b209468a8f485686c1835686ac83090efe83090f5e82588a778204211f024e4172d0c0218da0810847e0239849c831c2199035241158251c100108e6040842a9010a02b5c20d888bc125912ec04b9093905820adb04004219821b8204410010862043508110cde433106898271a27b909d413a20b9889cf42f884e3834a85d282e92197834ac12f00870058508c3065e0d050c6e430b10838304864e86b7a43191abc05b8038605ca82160494835681b0c251c1ab46bf410ac235431b90d8286c4435481ac01b9c0709039102a3d0b9485c942dc10ae82b621a750cc21a220ba48c0e0c391030094707d644570f368497231b90d8606e8038581c84215084a342e4a25bc0b860a8f4326864283d0a22b87ebc41b86d7424b92174046b435aa35bd0d520d5e036081c30855416d83b0c24b918dc86b546b7a1aa41abc06c1071f81c300946864242e185c98200a10a8845c1ab46b7414b0321410050b98854b02a681f590b7205ca48440af6832a064283548dce8356870b82e186428251a25b82e4c1c2c0e4210020b9505cc470f81c74177c863345ef86358200a1731098c072e03a801e140f1c0ede428101108204484e3435686d18200212590810849c4427012e8230c21d810fc20ba153e15d60c2218e220dc37be1a5c86610d470e3f435487098324060b83558dfe826605068200a1c25208686a9021e01100836c190c3214172d0c6c860120d105cc42f282f3c31ac14b425c41001086440da09a226fa171e86ab0e1506a8105d0caf0c7105cb431b2180482d4172d0c6c865d43302198d0cbc06610332034dc0d4606980308818e120920c1f0ba5049647ff81f3024e424b912fc04c10947097702270462880105c983130bbe82e6217f817ee2efa092c8636449b063886578181830e41251092a84850477882e82e621c250e1686a9035681aa00e1c0d7e036882ef9092a8bf7081589ce821b0408820021578165c84230ad906b5435486c182e9210210d3086640cc7040142e6213700be2082e441f09cf86070574825505ca82fe09ce83908400880dc10050d580d7e04172121024a435b80d86070b0235a11a9125c85c942e5225b80958128e0d521aa2147e051314ef092e46cfa1b490d520d5e0360835fc09468482092904fc09e704a3422e882e863721968196e190a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 14098 18193 == pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 14098 18193 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 2 (by decide))), (sz.lift (by decide) (m.bitC 61 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 39 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124)) (b22 : f 22 = false) (b32 : f 32 = true) (b39 : f 39 = true) (b42 : f 42 = false) (b45 : f 45 = false) (b55 : f 55 = true) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b124 : f 124 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [44, 65, 79, 84, 90, 111, 113, 145, 169, 180, 193, 206, 249] := by
    by_contra hno
    have : (pos 22 ||| neg 32 ||| neg 39 ||| pos 42 ||| pos 45 ||| neg 55 ||| neg 56 ||| neg 72 ||| neg 84 ||| pos 90 ||| neg 96 ||| pos 103 ||| neg 124).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 84/2=42 by decide, show 84%2=0 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 111/2=55 by decide, show 111%2=1 by decide] at ek; simp [b55] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, true, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b55 : CertH5.Sinz.extAssign p w 55 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (55 : Nat) = CertH5.slot 54 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (54, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 54 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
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
  have b124 : CertH5.Sinz.extAssign p w 124 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (124 : Nat) = CertH5.slot 59 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b22 b32 b39 b42 b45 b55 b56 b72 b84 b90 b96 b103 b124
