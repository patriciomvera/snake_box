import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235)))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9866109059)))) (.fork (.fork (leaf 10939850883) (leaf 13087334531)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 13087563907)))))) (.fork (.fork (.fork (.fork (leaf 955748349207967563039883952259) (leaf 81922811273347)) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 90719709601923)))) (.fork (.fork (leaf 117273036364967636236304517) (leaf 1105927)) (.fork (leaf 21441080778755) (.fork (leaf 12645390409731) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 1122313))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 40134926082057) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 84122371432583) (leaf 92918464454791)) (.fork (leaf 92919001325703) (.fork (leaf 84122371432581) (leaf 92918464454789))))) (.fork (.fork (.fork (leaf 92919001325701) (leaf 92919001391241)) (.fork (leaf 118482109704489460334379140) (.fork (leaf 118482109776547054372307076) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 118482109776551452888604806) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))))) (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 42334217805837)) (.fork (leaf 80999653353768227677749252) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 81605370651179753903570950) (leaf 81605370723245044590043146)) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687))))) (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719893927177397289094))) (.fork (leaf 97316511015049) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 116008879808643) (.fork (leaf 1220629) (leaf 29139004497941))))) (.fork (.fork (.fork (leaf 46731190542357) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840614172431630340) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317)))))) (.fork (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 117108525670533) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199)))) (.fork (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 100615582834823) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13745439023113) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 119307280507029) (leaf 119307280507017)) (.fork (leaf 119309428007063) (.fork (leaf 101715094446217) (leaf 119307280490633))))) (.fork (.fork (.fork (leaf 119309428007061) (leaf 119309428007049)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)) (.fork (leaf 26) (.fork (leaf 1946378251) (leaf 3959660571)))))) (.fork (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595979)) (.fork (leaf 3959676955) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))) (.fork (leaf 1286173) (.fork (leaf 15944730714125) (leaf 51129237069845))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85837127663781805736230924) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (leaf 18144022454295)) (.fork (leaf 17044242358287) (.fork (leaf 34636696870935) (leaf 52228882915343))))) (.fork (.fork (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (leaf 35736342749209)) (.fork (leaf 35736342732825) (.fork (leaf 106113677910161) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893777) (leaf 123708011454621)) (.fork (leaf 106113677861009) (.fork (leaf 123708011454617) (leaf 123708011454609)))) (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))))) (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 55528894308389) (leaf 55528894341157))) (.fork (leaf 88255274378863047984037892) (.fork (leaf 88255274414891845003001860) (leaf 88255274414894044026257412))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99517413531813) (leaf 95119098552453)) (.fork (leaf 125905692598437) (.fork (leaf 99517145063557) (leaf 125906229469349)))) (.fork (.fork (leaf 125905424130181) (leaf 125906229436549)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))))) (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895)))) (.fork (.fork (leaf 56627600613383) (leaf 30239724199943)) (.fork (leaf 88859811120682653817520134) (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)))))) (.fork (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127550160255335989672951942) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (.fork (leaf 26940786663461) (leaf 22542605918217))))) (.fork (.fork (.fork (leaf 89464347826477860678582308) (leaf 89464347826474012186542088)) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 92919941079177)))) (.fork (.fork (leaf 128104447402149) (.fork (leaf 128104447402121) (leaf 128152926073696271925018760))) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261)))) (.fork (.fork (leaf 24741897609229) (leaf 59926403964965)) (.fork (leaf 33538124849165) (.fork (leaf 59927477723173) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421184014633310388236)) (.fork (leaf 90673421238059478307651596) (.fork (leaf 90673421238057828838834188) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 130304812884133) (leaf 129361999467265690067828876)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220)))))) (.fork (.fork (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 91277957943849737030778894) (leaf 96218744414351)) (.fork (leaf 131403384971407) (.fork (leaf 105015105872015) (leaf 131403384938639))))) (.fork (.fork (.fork (leaf 131404458745999) (leaf 129968307114532419996565670)) (.fork (leaf 1450033) (.fork (leaf 35737416622125) (leaf 35737416622121)))) (.fork (.fork (leaf 35737416605737) (.fork (leaf 106114751783057) (leaf 132504104607919))) (.fork (leaf 106114751766673) (.fork (leaf 132504104607917) (leaf 106114751733905))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132504104607913) (leaf 132504104607889)) (.fork (leaf 92487031319405306755432466) (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)))) (.fork (.fork (leaf 131177380490088539141456018) (leaf 1482805)) (.fork (leaf 64324987297813) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380))))) (.fork (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 99517816152213) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452)) (.fork (leaf 1499191) (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841255) (leaf 105015642841239)))) (.fork (.fork (leaf 135802505322675) (leaf 100617327796375)) (.fork (leaf 105015642742935) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))) (.fork (.fork (leaf 106115288719529) (leaf 106115288719513)) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629)))) (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))) (.fork (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 134804600693310393056346270)) (.fork (leaf 4362592317) (.fork (leaf 4362592289) (leaf 8657575999))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362477601) (leaf 8657575985)))) (.fork (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (leaf 12953460897)) (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491)))) (.fork (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539))) (.fork (leaf 124808731320451) (.fork (leaf 46734412161093) (leaf 55530505183301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 97926681115941660810297348) (leaf 136617030286625992909299906)) (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030250594996665729156) (leaf 1630279)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 98531217785703672605851654) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137220976660575446774595718) (leaf 137221566992414602499211398)) (.fork (leaf 57729259986953) (.fork (leaf 44535120437257) (leaf 99135754527527676485877828)))) (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)))))) (.fork (.fork (.fork (.fork (leaf 1679437) (leaf 59928820162629)) (.fork (leaf 44535388872717) (.fork (leaf 51132727140365) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 131406606491791))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 1712209)) (.fork (leaf 101553901350691461298454544) (.fork (leaf 132506252353743) (leaf 123709085573265)))) (.fork (.fork (leaf 132505178595473) (.fork (leaf 132506252353681) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 64327672045651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 51132995624981) (leaf 64327135158341)) (.fork (leaf 64327135158293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510599237829) (leaf 134705007239381))))) (.fork (.fork (.fork (leaf 121510599237781) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896928613806145684) (leaf 141453323896930263274913940)) (.fork (leaf 65426781003847) (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)))))) (.fork (.fork (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 1777753)))) (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))))) (.fork (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 136904298930389)))) (.fork (.fork (leaf 123709622493337) (.fork (leaf 136904298930329) (leaf 142662397308512430458568904))) (.fork (leaf 142662397276985583665217688) (.fork (leaf 1794139) (leaf 67626206978075))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072694811)) (.fork (leaf 67626072629275) (.fork (leaf 138003542139035) (leaf 138003676356763)))) (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218653) (.fork (leaf 139103053717661) (leaf 143871470702081848601379020)))) (.fork (.fork (leaf 143871470688569400049107100) (leaf 1826911)) (.fork (leaf 69825364418591) (.fork (leaf 105785658228184424664121374) (leaf 140202833862863)))))) (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 7718346851) (.fork (leaf 6778806339) (leaf 7181492323)))) (.fork (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035))) (.fork (leaf 7181459523) (.fork (leaf 7718330435) (leaf 7718330403))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 16309330147) (leaf 15369789635)))) (.fork (.fork (leaf 15369789603) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 15504007331) (leaf 16309379299))))) (.fork (.fork (.fork (leaf 15772442819) (leaf 15772442787)) (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 15235309731)))) (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 59930430972003) (.fork (leaf 64328477483107) (leaf 57731139264581)))))) (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (leaf 130307766132963)) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65427989127267))) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (leaf 128108608643271)) (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500755017) (leaf 66527500754985)) (.fork (leaf 57731273269289) (.fork (leaf 66527500738633) (leaf 66527500738601)))))) (.fork (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 136905372803303) (.fork (leaf 132506789404841) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388457) (leaf 136905372803241)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 139104396091621) (leaf 132507057823917))) (.fork (leaf 139104396091565) (.fork (leaf 148707174039094307952623788) (leaf 1957999))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))) (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 149311710744885116767158446) (.fork (leaf 132507192107241) (leaf 149916247450678124873580720))))) (.fork (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491)))) (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))))) (.fork (.fork (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300533))))) (.fork (.fork (.fork (leaf 64328208916533) (leaf 112434676543674628493180980)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076))) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095)))) (.fork (.fork (leaf 66528440148023) (leaf 69826975031351)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729562424653919393988822))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 113643749955258445950943288) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554777) (.fork (leaf 136905775456473) (leaf 136905775325369)))))) (.fork (.fork (.fork (.fork (leaf 136904835801273) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615723))))) (.fork (.fork (.fork (leaf 8389615707) (leaf 8389615675)) (.fork (leaf 8523833451) (.fork (leaf 8523833403) (leaf 8255332459)))) (.fork (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 8255266907))) (.fork (leaf 8255266875) (.fork (leaf 8255135803) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980598971) (leaf 17114816699)))) (.fork (.fork (leaf 16846315739) (leaf 16846315707)) (.fork (leaf 16846250203) (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938))))) (.fork (.fork (.fork (leaf 2072701) (leaf 68727732084845)) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))))) (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 70927023825015)) (.fork (leaf 70927023825007) (.fork (leaf 69827243728991) (leaf 69827243728959)))) (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001)))) (.fork (.fork (leaf 141304358772929) (.fork (leaf 141304224686273) (leaf 141304224555201))) (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251)))) (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4210951) (leaf 4276487))))) (.fork (.fork (.fork (leaf 4227337) (leaf 4227341)) (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111)))) (.fork (.fork (leaf 4227349) (leaf 4243733)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121)))))) (.fork (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741))))) (.fork (.fork (.fork (leaf 4210975) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4358437) (leaf 4210983)))) (.fork (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210987) (leaf 4292907)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))) (.fork (.fork (leaf 4260143) (leaf 4210995)) (.fork (leaf 4276531) (.fork (leaf 4227381) (leaf 4243765))))) (.fork (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4292929) (leaf 4227397)))) (.fork (.fork (leaf 4243781) (leaf 4211015)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))))) (.fork (.fork (.fork (.fork (leaf 4309321) (leaf 4342089)) (.fork (leaf 4211019) (.fork (leaf 4292939) (leaf 4309323)))) (.fork (.fork (leaf 4227405) (leaf 4243789)) (.fork (leaf 4227409) (.fork (leaf 4292945) (leaf 4211027))))) (.fork (.fork (.fork (leaf 4276563) (leaf 4325715)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))) (.fork (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292959) (leaf 4211043)) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (leaf 4358499) (leaf 4227429)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4211055))))) (.fork (.fork (.fork (leaf 4227445) (leaf 4243829)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523)))))) (.fork (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))))) (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4424073)))) (.fork (.fork (leaf 4456841) (.fork (leaf 4473225) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4538767) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (leaf 4522395)) (.fork (leaf 4538779) (.fork (leaf 4424093) (leaf 4440477)))))) (.fork (.fork (.fork (.fork (leaf 4489629) (leaf 4522397)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4407719)))) (.fork (.fork (leaf 4456871) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4440491)) (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109)))) (.fork (.fork (leaf 4440493) (.fork (leaf 4506029) (leaf 4407727))) (.fork (leaf 4407731) (.fork (leaf 4522419) (leaf 4424117)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4489663) (leaf 4555199))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4424153) (leaf 4456921)) (.fork (leaf 4473305) (.fork (leaf 4424157) (leaf 4440541)))) (.fork (.fork (leaf 4407775) (.fork (leaf 4456927) (leaf 4538847))) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4506083) (leaf 4555235)) (.fork (leaf 4440549) (.fork (leaf 4407783) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4456937) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4555247) (.fork (leaf 4424177) (leaf 4456945)))))) (.fork (.fork (.fork (.fork (leaf 4489713) (leaf 4506097)) (.fork (leaf 4555249) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))) (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 9663807499) (.fork (leaf 9664815120) (leaf 1204235)))) (.fork (.fork (leaf 10200743947) (leaf 10201686040)) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723))))) (.fork (.fork (.fork (leaf 1335435) (leaf 11274616843)) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11677319179)))) (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1532043)))))) (.fork (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13825064971) (leaf 13825564750)) (.fork (leaf 14227767307) (.fork (leaf 1794059) (leaf 15033171979))))) (.fork (.fork (.fork (leaf 15033524320) (leaf 876555)) (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259)))) (.fork (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 9663832080) (leaf 9866182672)) (.fork (leaf 83572547584016) (.fork (leaf 9663963152) (leaf 10939924496)))) (.fork (.fork (leaf 92368640737296) (leaf 94567664025616)) (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856)))) (.fork (.fork (leaf 113259361976336) (leaf 116557896908816)) (.fork (leaf 9664421904) (.fork (leaf 14698020880) (leaf 123154966773776)))))) (.fork (.fork (.fork (.fork (leaf 9664552976) (leaf 15771762704)) (.fork (leaf 131951059927056) (.fork (leaf 9664618512) (leaf 16308633616)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11274616851)) (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (leaf 13422362643)) (.fork (leaf 13422977096) (.fork (leaf 13825064979) (leaf 13825630286))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))))) (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 16107044883) (.fork (leaf 16107331696) (leaf 942099)))) (.fork (.fork (leaf 1990675) (leaf 1204339)) (.fork (leaf 1990803) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 11274616867) (leaf 11275624488))))) (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539)))) (.fork (.fork (leaf 12214255651) (leaf 12215148598)) (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355)))))) (.fork (.fork (.fork (.fork (leaf 1532067) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 13825064995) (leaf 13825761358)) (.fork (leaf 14227767331) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 16107044899) (.fork (leaf 16107462768) (leaf 942115))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 94569274638376) (leaf 95668786282536)))) (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056))))) (.fork (.fork (.fork (leaf 13087604776) (leaf 109962437656616)) (.fork (leaf 113260972589096) (.fork (leaf 116559507521576) (leaf 11275034664)))) (.fork (.fork (leaf 14698217512) (leaf 123156577386536)) (.fork (leaf 11275165736) (.fork (leaf 15771959336) (leaf 131952670539816)))))) (.fork (.fork (.fork (.fork (leaf 11275231272) (leaf 16308830248)) (.fork (leaf 11543207980) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (leaf 113261241024556)) (.fork (leaf 11543470124) (.fork (leaf 123156845821996) (leaf 11543601196))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 11677425710) (leaf 13087653934)))) (.fork (.fork (leaf 109962840309806) (.fork (leaf 113261375242286) (leaf 11677687854))) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 131953073193006))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11677884462) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436)))) (.fork (.fork (leaf 13087703092) (leaf 109963242962996)) (.fork (leaf 113261777895476) (.fork (leaf 12080341044) (leaf 14698315828))))) (.fork (.fork (.fork (leaf 123157382692916) (leaf 12080472116)) (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846)))) (.fork (.fork (leaf 131953610063926) (leaf 12214755382)) (.fork (leaf 16308944950) (.fork (leaf 548923) (leaf 1597499))))) (.fork (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019)))) (.fork (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156))) (.fork (leaf 1794107) (.fork (leaf 1531995) (leaf 15033172027)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (leaf 16107659376)) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))) (.fork (.fork (.fork (leaf 1990843) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (leaf 14228676692)) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531)))))) (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (leaf 16107044931)) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723))))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 13422518344)))) (.fork (.fork (leaf 14698479688) (.fork (leaf 123158724870216) (leaf 13422649416))) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309092424) (leaf 116562057658446)) (.fork (leaf 13825171534) (.fork (leaf 14698528846) (leaf 123159127523406)))) (.fork (.fork (leaf 13825302606) (leaf 15772270670)) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582))))) (.fork (.fork (.fork (leaf 14227824724) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 131955623329876) (leaf 14228021332)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 15033172059) (leaf 15034179680))) (.fork (leaf 876635) (.fork (leaf 1925211) (leaf 1794155)))))) (.fork (.fork (.fork (.fork (leaf 1925339) (leaf 16107044955)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256))))) (.fork (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16107069552) (leaf 16309420144))) (.fork (leaf 113) (.fork (leaf 97) (leaf 17))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x7fe07ff92c2909b40535029b0487d95f28ae7259101c801c8c0728039501cb80e600732473301c08137c072565868e5783ff12c2909b40535029b0487d5ebecaf945739265409bc0ffa038e01d480efc07c403ea81fc40ff4079847df214080ba2277e9559498a64c801ff81ffc0fff258188e9472fd2c04475122be1ffc4afe64ca9de283ff03ff81fde84b6090fc9e383ff03ff81ffe4af107f7a397d5ebe1de293154993251292b3c95c84ae045331262993204ac243ff126541dfc07c5958b07fe07ff81f59932a395a1ffe4ad30390039181c8e0728039481ca80e5c0e5e039801cc40e052abe0ffc499503e283fda565c1ff81ffe0ffb64ca8e6783ff12b09932a0ffb077f01f5a55252b0d0a6d278e95612a920ffc0fff0390039181c8e0728039481ca81cac072e072f01cc00e620732473381c080c7c4aaf453349e387ff9288495561cb65d79270a47504965490fa14081ffe0e5742bcc8c183ff126541ff4071c03a901df80f8807d503f881fc80ff44a2107eb328ad93c68a5f090fa13781374050203cc23cfd47504a85441f83ef90af20a7e02e88e49078c8153a94984a53422a129e50d248695469301a581a9c06de03560f5002cac100594ca08fb46ab234981a9c046d444706b990ffc045007ab22fb869588ccf4320815d41f7c8cde02e8ca2e8200a1ff8117408bb0245010410f68859542ba828e80c080dbf5a45a1a5817dc06a807ab21140236c11b11a9c86a8469301a581aac0dbf3231061543ff023bc945a8d260349034ec0d844a34023621aa17e44069606df816590b2a90a0431a815d4417e09f603da23ef90ba3100a0802ca305f91020e843dc1005799a11b6753d270a1a9c06de278d07fe03b2301f9140c057a04dfc29683ff03ffc1d4cc9950e4307fe24fc326541ff4071c03a901df80f8807d503f89283c0ec8c07e4503026fc853ac98a457b20b3a504235390d508d26034b036fc4750d1760802ca020851811b508d8845135cd0692434aa34980d2c06de0356037e8475007fe1b1e07e683ff03ffc0e400e46039401ca80e5c07300399239980e0449e607ff81c89843c8a0602700de7614ec22fc93c484e011d4498a830aa3ffc0e48850211d4125959370853104dd826f80c4049a8439321c950b1249bd24e4a1a490d2a8d26034b01b780d58059542c888fb87ff8395d5cd0392424e0220fc46300aee1e32270287ff926457e521cb21a9c86a8469301a5820ec843e0c2a8fff24b2a14c49350858902c40313d1bee86fe469301a640dbc06ae02caa624c47dc3ffc0b2c86de46df236fd1a4c0694034b01a481aac0d5f035412645107e0e5757340667c11f68aee4aab04e1055d498a97ad0aafa4c5480e4200c1ff81ffc0fff07fb23fb915741cc6165e861543ff03ff81ffe496545a7816a00b520bae0313031380e340e37074f81d440ef807c207d383f781fec8fee4398a18f8124e10b046ef234980d244968078f2f0ec1d8e90a3212f2be80763b0de43ef43ff81ffe494445370f01c92a607f903a703bd80f8007d207ed8397d915eb58d504ea2478092108e20ffc0fff04938f5190e400e46039401ca80e5c0732473301c081cae8af60503422aa29d92140915ec853244ab22800c7c492d249c21dc00f7240e01e1d0fff2499924c10e88492a1cad0fff039c124a8723d03808174873a9255077903e8103803c6410059160c926440fc8568200a2cbd0c2ac856429c014f014f40a7b029f01c441d0c077107b783e7c0fa807d8020682d1c0b4c078843e532301107e48c524631232115f4057c046781f350a0405d11ed7829f85d7827024b0383e5d78c816890793a1e91145c48d56476234981aac06b80369037dc7bb00558482aa2f1c1b7c8c4f434a01628a79435781afe06c806e7837781bcc043a0483a29bd0bac0f374433016280a3805e944db82fe8177e04ed449b025d919748c7f5d2508fb46ab21ab91a4c069906db01b781b9e0dde037f017587d0685de0bd5406c08d2407a8234c4cc84779132d0af83f580f9b05d14d7d48b72457303910af807cd42810174423e40a7e7bb509f7028283d7d0ba24402079ba10e87cbd228a454d083243f43ff8913e48a22454908303b15214c912ac8a02041a18f87876078890ad0ecf5e1d8eafa44c04018200a22fc90fcc853244aa18f89128840e040f1038038541ffa43cd21fd0a700711074301dc41ede0f9f03ea01e210f94c87c03d2227f821eac06842be01f3514fc05d108f90581cb44d215a08a43ff81ded13ce0ffc4853243c03bfa272c1005165ec856429c029e814f60711074301dc41ede07d403ec01e210f94c8594517043d580d0889e043f247511a7e86a24593034981a5e0d560369037dc0dc010551f2f0f27426e01409afe512bc1dce40e00f130b2f42d502d5a070c1005165e87fe07ff03ffc096c46e0429c029e814f60b570388838981d0c074403b883dbc0f720f9f03e801f490fa807d643ec01f64102c040d05a3816981cac863e237191b91085207ca639b22e5c0baa47d763ff901b4902a84a005171206011f68d5646aba34980d2806b5036401ad012f68a6f44d704b5a034222780af91fae21ea8a2f044f03e5d9000480a0537a10e80a4ac804484bbe7b836421b291a4c0696035281aa1042c18550c400b1f13790594883386c5a3f1223bc145e089e043f234fd0d4086a14351234980d2806960697837dc0d8006a806cb011a914debcca23a904a0043f247510d40858a034a01b001bce0bfa09db087e469fa1a810d448d26034a034bc1aac0db706cb01b81fd741e910a00473f23e92425e3c943d7d8f70c06842be01f3517dc179743020305d116c0a3b0345231fc0cd204f244a791ee410fc86a04350a1a500d2c0d6606b7025384bdd1eb443f423ed1aac8d57469301a501a8e0d4e0353022f8278493fa08d50615469fa1a810d4286a2469301a500d2c0d2f0352835581bee0de706ff81aa00dc008fb6034214640af805fe045f011a909040f9742ca22c7ca15c18558efa887e469fa1a810d448d26034a034bc1aac06b806fb81af01b2c08fb428c829bd148c05210627a261a20ac3c9d144c087e469fa1a810d4286a2469301a500d2c0d2f06ab01b481bee0d6606eb0379c1bfe06a806b7036580dc008fb44a7025ed12be476144db0f37830ab01a10af807cd42ff029f817dc17974b76108fc43540f975f3d841558908058d0627a18a0146c43fc0537a317d09ec0bb60235222380accc74004cba8285154c0c0602a21213a39d84008242101f12f2e057c0f9b093b02042d2340a8a045a246144bc42be02be80f9a8a7e238981e910a000bee084b818550bd485e948bc02ed8177e097e44bfa253c126c103c4693037dc8e2e0f2742660177810fc8c4f4351231bd06d428985aa6158d211fa0a1a3858425c0bd2917804bf2419c1ace09af096b109702f5217a522f0097e44bfa257c094034b5237a843d5207888bb029103498087206c2037608390122e04f94a3320868517822788dd20a6f4364a1b290d280696036001aa013ae84f508d504f604f3011a913aeaa301a9f453c0ebd09f7028490a743af4baa40ffc0fff02a81156c8ad8c5f6039001c841c8c0e47039401ca40e54072e072f01cc00e648e66073381c081caec5fa22fe318704a1646a145cb82e982344a6670371237191b8ec0ce069301a500d2c0d3f06a7035781bbc06a606cf036980d5806d01bd7223ed153e15ff423201cb18d44845e02a491a95178e0b1f0ab122024850028d8483c4468200c1005165e8fff2329919f91bbc86f0469301a580d4a06e20354035b80b5892f204bf225fd12ce0e4f503322518104e04a10727211b508d48725427e028980af8072d445f2121011de2d53467505ea42f4b197d1a4c0d3f035a81b200dbc06ea04bf2d1ad1b8c8dc7434a01a580d8c06ac06fd0ebd5824eae662242017944192447c0537a1651091808fb4292a13d8affc1b700dc42e7d1a878d1ad0d6c8d6e434a01a58819c0dd60365349f8597a16888c428d26037101bb01bee464a206746368200a377d0de086f2434a01a580d3206a40354035b81a8c097e44bfa1290128e0410441f011b108d4965d27f5061542a8017a90bd2ae7d1d7aad1ad17741d3e02f3215f00d6c8d6e4637031bc0d28069602ca236dc0d9440fe0b190b2f435a8377812fe85ba0bd50b2f430aa1a491a4e8695434c234980d280696034c81b200dbc06ea06ef036e80dda0dfa03728468867de369f02f5217a53a7c349f42d10179918dc0c6f02ca229bd120c5a5e1ffe43790e450fff04fb81424838a1c8a165e861543ff115ed16ac0bd605ef02f7c0be20624031281c780ea8075603c003e381f5e0fe707fb82d180b4a062107fdb15f90fc0c37903b3214240852057c03f6229f88b1e8b970833815400d2406a506ab01b080d9c0d9f036901b88153e45bf427f014000f6c87ac62c121140128c04ec532606c08200a15407b5e2ebc07e7a425c558e9104035021a850d280696069b0357c0d9a0db706eb01aa01adc054109332100108028b2e4204815240810843902a2823ed2740854c422701634082c041442ac224d8410804a105df81eb10f348bee211f856340b428bb74143103c469301a4810fc86a04350a35190d280696034c837581adc06f226810401434901b0826ac10428a14076661bc87e0a08a312bc1f6e0e27077301ee80e8a0fbf03e481d180fb80f7607738afa08a783afa1ffc0fff03fc01fe41c5e074d03a701de81dec0f7f03e001f441fb40fdb072faafa08a781d8a1ffc0fff0809b07941bee8dfa469301a581a7e069522a681d381dec2ac71cbf07fe07ff818f81ff4071c03a903a980efc0efe03e201f140faa07f103f901cc957d00764450342968200a1ff81ffe0ae7227bb14118a5c881f038403bf90f040e47431f450583ff03ffc8a440ffb071d03a980f8a07d603f901cc957d005780ec90fff031f114511c4c074403dc81f400fb20e5643e53145815de1d7a0a12042989792ea907ff8de790c2ac5054312018940eac450a02bc07668284810a480f81967083dbd35a257c4b587ff03ffc0ff2071803a703bd80f8007d207ed8397d57d007624577a0b187ff1132089e4420c1e75878d87ff913950c7c44e9471301d100f7207d022710e5687ff903800e48870a899507fe07fd81f5a04141005165ec4ca429c014f014f40a7b029f01c441d0c077107b783e7c0fa807d803ec81034168e05a603c42f0ec0ebcc06c2038c07aa07001e4625d410050ffc0ffe07ff8207c0e100ef6477f21e081c8e863e22578ee7a072101a087ad12a481c0073a21e7815e03ac43dd80fb8074607738afa00af03afa894e8a1703a003b7c0f7c44a820700786a08b8f77a24fa3a1c0ee407b807cf11281822e3e5a81c03c3e892e887f0737039fc1d2c4498608b8e8ea07007398200a2cbd87f284940497812600932049a070701ce00ee0077803bc83be80f02040c02d202d3815dd12060c2a862005e3a631a1ff83b3d78760eaf623cc414830aa15400c5a2efa0c12050202e881dd50c2ac42c2231a1b791b7e8d26034b037dc0dd205d602f5217a5178e05e50627a3b590bbc09b788150615575e047c84e04bc6403b4b11491aac86ae469301a641b9e06fe02eb017a90bd285de478d061542a8110f90bac8dcf4374234980d2806ce06cf81b481bee06bc02a482a7c20aa8439058f823ed882a313e0c2a85ea42f4a1778178e05e50627a3b590df8c402034a01db51b0c06f602828303c09f484658253061546ef2377d0de28d26034a034bc1aac06ce06fb81af00dc00549175e047c808722e8f5381223ed163e3c640627a1da50bbce30e212e0609028101744880005d602f5217a50eea8bc7881328020ed30615575e047c84e04bc6403b4a177883f5061c408a943222321ba687f485090214919d83312582c66350de4757d0f6d1c0e0e1e071710f7187ba8a0e028210f7d47781d10611981a490d2a8698469301a580d320dde06fd01b940bd485e945db02efc3a7cd1ee416034a10e292f0b0e2940e00e134378207001e381d9c0f1703c603c380e7443cc457390f3c15df020e36b41c2842800784a1bd222fc86fa43ba44fb814c049b49c28447787af808d204660b2ea1e2967bc90971f3a0f9edf3e50e816d70c3a74851a10900d248d27434aa34980d28069606af01b781bbc0d9e06d301ab00da00dfa20bb148821c9241a00af8106706ab0f3dcd7950e442910109721c9215f03d7c43930906817a521ea903c4693037dc8ca4fae5f83501a0d954428d0d248d27434aa34980d280696036401b780dd40dde06dd01ab021e6bd074477818552ca28592428c909491bd88edc2146f97e81068a06838b04004597212d886388495024b024b81cde0ede07779045c55e20b2f430ab08cc0ed0c33321a28ab185d3c2ace42f4a21f9176c0bbf215b074410d248d27434aa1a611a4c0694034b01a640d9006ea0376837e80dca349f4e9f016880ed485e644db031bc14de85120433082e4264428380a080ed743b62289810fc9d10434921a550d308d26034b01a641bbc0dfa0372817a9864817a61a7e8d4660fb234980d320a0e028201b881bee06f2076ba1db10bd485e9451302ed8177e1d3e03b5226d8147404c8489184d1857710c548618874107bf06ac485f03aea15fc074c07ef882dd5d3c89f7028481410833a1d8686128e97208b87e2a1578afa055e242332180a27dc841641161d7f2ac6174f107d85dc02ace42f4a2ed8177e42f74503420983b283b180eb2c2b6043f211b9165e8614430aa20fc3a20842503492349d0d2a8698469301a500d2c0699035a81b200dd4069e035a01bb41bf406e51a4fa74f80b4405ad02dd01d690bcc84be44db021ed0c600c6f04a7812d5090808ef0537b09a50a2404e50433083444aacaafb4340a341918fe0c860326032b80cb206620348019501a3c08ee502b0c3f836e236e91a4c069403641049d1a4e744208028887022201d40853c07354284810a4212e046a46a721aa51a4c0d2f0371035bc2344d25e140d07ce8536c2120fbd0ffe175490a590e9cc22f0e8d07fe07ff03ffc850ac22f03fb03fbd1dec07c003e903f6c1cbec2860ef1107cd14dcd636172f04ae416287fe07ff909e114dc1013431f037dd0ff407324693103dc416640f20ffc0fff213a01f5a11b43ffc0f940f7603ee109b94166395e1ffe0ee7072ba249c822e1f6a165e86155567217a58462424c4e88210940d248d27434c234980d28069906c381b200dd4069e06dd01bb40dca349f4e9f016880bcc887b4637823bc290c29be2db24127567e834981a7606be036101bb0138e20e41d58212240a4413e60d028d06463f832180d140d1e0ff01173847da80106e3c1cc9124e20b382292d3d5b4f9d1086fd2aab10acc1ff81ffe422a03992249e109c3ffc84160721072381ca41cac0e5e03980399c843cc21c4533c21387ff8f0ec392413808426b7d75778a3ffc107e1d3f4b5b1061c727c8ea2104c1ff81ffc0fff07fb23fb984161cc61ffd0762124e0aba03ff03ff81ffe41f345d7038d80ea00efa07c301f501fbe07fa47fb81fd90e6084e1031f107d1822e1f921a7eaf5628333c3b0f1d07fe07ff107410a6c101346fba37e91a4c0696069f81a5483c287d2431f07d683ff03ff81ff6863e0ff30ffe07ff9075d0c7c071803a703bd81cbeaac71e1d878d83ff03ffc1c740ea6077f01cc9558f01fa0ffc0ffe07ff907141ff607d607fb03fbd0e64c07e44dfc11487ff106907876078c078701ce81e3c0788090f81e350f220ecf03c802bbc836a412c5e352ef14e9fa31f90c84864560c3831fc190c064617a8a1a281a3c068416a20abec0c18baac0c1b04e0057b106010a08419d43ec106247afc2cb90c288ffe2096a2f5817ae05ec02f701d540f0207f403fe01fe10f6aab8f20c52108455a48b975a872be0611341870e9faef1863f2191518fe0646034501a1055f683d60c2a8ffe07ff905bd11f40a1f02880387c0e82077003dc81f011f0e07c80394abd51107e5b6a1ffc0fff20b181c841c8e0e56072f0397d0e620e660733904b179c505850fb104b682a68b9720aa105710f0304ae82b487558257415845eb412b9578a42c156e8af561bbd0e3e82572ea907ff105290e98077907eda1fc00fea2e9e416f412e20a3a1d56096c1005165e8ffe209a23bd91df6040c05a70aae90d6a8d6e469301a580d9c0dbf0378017a50a9241280eeb0b2f430aad635559c85d915dc2f3885eb0bbc55a7e2ef1575e1d3f855785958557ae8f8597a18550d6a06ea04bfad1ad0b740dc646e3a1a500d2c0dba06fd0d27d0bbc04cc23172af119ef0cfbd563c1ff81ffe0ffa038e038e80ea40ea603bf03bf80f8807c503ea81fc40fe407fa039930209096c2be803b2303d915cf03f6120c29be140c3a4d5778a74fd0c8aad41753d07fe810b07fe07df2281815ec40ea02caa1b790dc08d26069781a480d44ab1e0b1a2ef1441f874fd266c854a753d0fff206f2609c733c1e4578763fd87b9b07fe07ff902dc0e400e46072381ca00e540e56039801cc91ccc0702205d30338312616561ffe06de46dfa1b811a4c0696069781a480dc40d6e0378846880bd4b46b441f8942c0e448e57450302bd978d43ffc0e48bc3b80ff091702caa1b791b7e86e0469301a581a5e069206b701a888148406d2053af0ec08721e2a814a84390eeb19678107407c204b214e00e220e8603b883dbc1f3e07d403ec01d79140c087e441fbb268200a2cbd558e84940497812601c1c0e6e076f81dc80ef00efa03c083abd12f68a06041fbaf1841f8bbc47df4f7343ac41ff81e3ec07e1fbcbdcd83ff0f0ec78fc10a409124f0a0b2a8f9742c8023ed1aacbf2906930d79c1bbc6efa0dbc8d2606ab023ed08723e5e11de405f2034214148e54444d80c086a85f9101a580d940dbf1bd28596888213c6841f81f290a04403942828283c142c0f5f43d2217441f2ec05002cb2162432c21f360c2a86de46df236fd0dc08d26034a01a581a5e0df706d701ba40de205d602f4a17a90bca0bc7079ba313d4a18bb1702bc87cd9ffe21b791b7c8dbf437021b851a4c0694034b034bc0d320d3b035c01b140da40df706af835980d7806a803788365c0ba20aee030ab000d802a8b1f0627a10e8155e0f3742f4226dc0bbc28021e4f061542ac210e8178e09860627a1628146c09074537a2238113c05254ff601e9109dc04cd1b8d0f27830aa9b690a32087b4537a14904c48313e0b2c859542c4824180b1407cd453f0ffc11a4c0d5606fb8d8f07cbc18550d900dde0537a18e0189e86fc434a036e80dda3fda02f4aec25172e0592421d03cdd5bc2857404db824d82cd225da155e04d80bcd0b2f430aa1ff81ffe3f7945eb02f7817be05f10312018940e3c0e3f03aa01d580f000f8e07d783f9c1fee0b4602d2818841ff68e675ea1a18f87f283fad5fdca659c852c68180b2a85021a648fec121468695434b01ab0836c41ec302e4f0a2d5c23ee0fd8bfa80d030ebe520de165632ce0595487e014087f321b304851a1a491a4c0dcf06f7818480bac05e945578fcf82828283c0f6c87ac42e899618573815f00fd88a7e0281017447b5e1607175e09c091f9e96891e3201eb10f348a0f05170fde9113c09d746bfa1b011a4c0694034901a8087b4f23cb41cbaa40ffc0fff1fb72404d0c7c0df7475301cc91a4c24fe207907fe07ff8fd547ea28a17070f039fc0e820ede03dc03df81f0c07c54394afd7036b41c2844ff0f468573815f01eec8f7b453f014080ba25a9e1ffe074c072f2659d05bc1ff81ffe3f17039001c841c8c0728039501cb80e600732473301c087a86b84b45cb8fc9d0af814a45f9422bb80a042ebc10228fca47e6a08fb5f952667844f816240b2c86de46df234980d280da706af815785d3668666992debe7170185615dcfc6e1ffe072d453f015d00a045a9e1a9c86a8469301a581aac0df706dfb63c87ff81c9509b8050250053df11ea1af93c7cbe3e675c25a2e5c7d143ebc1ee7a2b9c0af83f01450785220212e1ebe1e7b845ad35e48d565f600d579f78814086c1a34c90f6ea23ed212e0d2606aba1ab10dd40694034b036e81b8e165122d708ef0f5f0f3dd13ee053002828119808d03e7d0b2ea1a810d448d46434a034bc0d320dd606cb01bc823a8858402c5041fd67f2263045e70179010cc3ec55f658fb402c3407747d8d04004597214e40f988bee2d01046e430a21434143c10ce1ef53bc86c2107a9076b81e881e8e070c6c210d26034a01ba81b7459467d2a3eb942be3dce8597a18557d2c88ef028c821f91a7e86a04351235191a4c0694069781a640dc40df703800357c0d780d96037907e180bd085b502ef016b1189e85c41f4d846e08b4c27dc14bc20094892849dc31ccd32cd954283c36b48a2e0a440425c0af83d03444f07af823a88b2622d710970834014086c1a200942be0fa0087ac18550aa0058c7a013e741f3d8f9f1e7bc5f3c7abc14c08ebc162810fc907f435022f1c0d280dd64c6104014597a185510fc8519069fa34980d9c2fdd431002c7c68cc85c560b907fe038e01d480efc07c403ea81fc40ff4f97615f40a167a7707fe02810174415dc07e64882021f91a7e8d2606ab037dc6c78857c135f0fd6830aa1ff80aa0083f042701090214686924693a1a551a5c8698469301a500d2c0d2f034c835780d9006de0375037781b3c0da606dd01ab00da00dfa036a81b94153e055e1f0683fe80e38075203bf01f100faa07f103fd014080ba20aee1d4f047c84e0487e65e320d8f10f30857c0467811a41facb7af453f023bc0a32054c4537a241d150e0b260850231bc2ac4e12d20ba117405cb843cd0a043e0444778d325e83c185511f6965142c9214640c4006380537a1414141e046904670db7838509a2403b703de915dc0a7e2e75040143ff021fc110e04450703839bc0e800e87074b81d401d4c87551b892dbc5172e0ae702be01d190e928a7e02810f6bc5d78160741010615458f8313d0bbc043a0557826180bd0add4133d1b5a02811b9183ff03ffc1d5c076443b083ae80ebc0766075d81d940eb80734076301d800e0a0735039121c100c7c3d43455d0e12d172e3d56441f8f59c15dc3d7f02810f6b5ea742cb978c618520aa00ebf421c823ed600a3b6b1db9835591aae86ac4356a34980d2806960697834dc1aee06d6036c037781b3c0da6038081b501b8e0d76036881578153e3d8c1dda0c0300afcebe608028b2f430aa14c00a5c051a12fd0313d178e063942ac220dc0b8815260aa0117443712371d1a4c06960364036d80dbc06ac047daf5a513ee09fe04fd03ad91d6e85220537a1460122e218428033d4e58568ebf823f0140815dc040042372baf01d7e8866021d01d694b1604084477212a40a8a1ebf422d18708834045d00a043d50447782bb9ea6c2bb84cce43d66c1c1d665d7811f213812f1901d7e8759428cafea87ff82498124e1c8a1d7c8fff1e9f0e5789e30605c23641ff841663d381f7d1967083d86cc0d79418f81dcc3d327a691b3011f707ba03f036e48b2982be81c4e07ba07dd83efc0f9207e002810daf9172e3d054851a109008d208cf03492349d0d2a8d26034a01a581abc06c806db01b780dd40dde034f036781b4c0dba037681ab00da00dfa082e84399164c3d074477859450a32241e11f6848c49bd360d1e7f023ed1aac9fd60d590c4f458f8594823f07af879ee8505050781ec133281e96165e8615484b840f11a4c06dc13c9845ad0b248c6e02f4216d48dcc1ff81ffc0fff03fb03fbd0ff007f9071781c600e9a074e03bd03dfc0f8007d103e903f681fb60e5f43b1212487998901346fba37e91a4c0696069f81a542146832a089c6b9a1ffc1de2798d061545230279c35f2313e6b1a8b9702810f2dd107e360d1e5d211f87978353a78af0ffe0573bcb99a649b2a87dd2baf1022c3ff81f748ffe1e45a2b9c409084e505078f24111de089e05178baf023e427025e32069381e5c8a6f5e2b2f27521469ffd43180291840503d9a10fc91d4469fa1a81159e0d26034a035580d7c0df70360037fc769a82661ffcf22221468695434b01ab0bc3c3ff8790e34c90fb41b2a830aa3ff811de047e1e2ba283c113c0a2f0ffa02bb85d7811f20d27029bd4e04bc6407972804d0d248695434c234980d2c0699069f835381bbc0dfa0372821f911ae9f8604270448959f417a209b89d220cdc8670463f819100d02068d068b8b5105000860d4b45817d507843ff9a9dc18550aa0089e0f5f0f12410fc90a34349234981abc0d7706db03779e1fc18550aa006a046a321a500d320d5f035e036dc0de409074fc302c5d0c5a17a20ffc0ffe07ff822fc0a023c034537014d4783e07f607f7a1fe00ff20e2f03a681de81dec0f7f03e001f440fa40fda07ed8397d3bc6358d45cb8f0207dd41ff81ffe09270390039181c8e0728039481ca81cac072e072f01cc00e62073247330399c0e0423a807ff8e12d172e0e57442338c087ff03ffc1c0c89270e312ea90200211b90ffc0ffe07ff8ed59080804050203011d008ea07024703838381c3c07110717038bd0e32071a038e238ec0e3c04e1031f02ae870488b971df222118713cef2d0a5c0e27457b0ef210a32051a038a22cbd0c2a8550021c823ed1aae86ad435721a501a5e069906cf036980e0206d1037f02a7d809cee4515ce3bc71c028e279de2ac2b438a447c81c4e87145dd4a10e45fd4b0051dda234980d240d56035c023ed6776bbaa46bd234bc358c35781aee043a1dd5023ed0d5a8d2f06bb026187618e3065d36e3060aa0071642bf229f80db086d9436d215311a4c0694034b02a1c0d240d56035c0367c0da40df7035e01a841b7e0a9f19dda164082aced7c1c4e8af61c02a18550e28843917f52c01476d63b7302caad8f1163e0d56435621ab5189e8d26034b034bc1a6e0d77036b01b601bbc06d406e3835d80abcc0320dbc8dbe469301a500d240d56035c01af19ddc37dd1bf48dfb437f234980d2c0d2f034c835dc0d2a0d76035733bb88ba21b891b8e8d26034b01b780d580dfa1b1e071487ff0ed140fec07f803a681de81efe07d107ed3b46830aa29180a440c4f447da1778162c317e6b34d47676748afe074b03bbc0f7c0f9e07ef81fd0767688460fb9351c0fb9040143ff03ffc76288538074301d100ee20f6f03dc83e7c0fa807d643ec02058081a0e56455d013846b34ec966a381f2a0f94846e45778eb301f2ebaf346930355808740439079ba23ed4b0c258b5be7061542c4031582b4cec21142e0e7f076f01ee01efc0f8607c7bb0b900404019acd0d4707bb41ba9d7fcebb909280e6e076f81dc80ef00efa03c08d669d78c18550dbc0dde02cb217a10c5a98c20aa00db6036f016302cb417a96de017a61a6e08572079057819d88cf64773c1ff81ffe3ad7443f839bc0e800e87074b81d400ea20ea643aa81d580e42863e055d0138470968b9702bc0baf06ac62ef00e8d0fff1d6481c801c8c0728039501cb80e600e661acd0ddcdd65c2bbda8d43ffc7180395e475007fe1d5da18f81ff4075203bf01f100faa07f103fd01ff81f7c884671853a4c0773015e07534baa945eb01d501f1c0faf07f383fddbd541005417e087b441d04fa8597218513fc0dc720e8a0fb703e48d58d0f7407fe07df23eec1f7e3a9b45cbaebc83ff03fe80ff4baf209c2ea1a0ffc3a8145cb8ea4d09c20ffa03a93a8f83ff0ea145a863a8b03e201f540fe207fa6bd13a8647c703ebc1fce0ff76bd107de709707fe074f81d490ea8e12e0e8a07c907df8e9e80f740fb707ddaebe87db81ee81f7604005d33a12b00830373d0463232790ca48c7f032301a340d182d441400218350c02d25a74c8373d1d31ba62826e358e9b9492d299d8811606ba888c6452b83279193e86514329231fc0c820644032301a340cb40cbe0346045cd0972860d45f3093f83ff0fbe83ff02118747084de04dd013841ff4075203bf01f100faa07f103fd01e611e7e8aef1a8d09618463025896d810400459721ff873ec8495024b024b80e6c076e077703bdc0ef8077e477f81e00100c0b3b1c25a2e5c09728cba465f231fc0c880c9606530331c1a1e068d03288345c57920aef0237218550ffc0fff0463a23193c1c045903ba223b90868076c423f0223c1daea80059fe245cd22da0a2e050382ffc0c5005e01cfc829bd0d908d2606fb81c01177c14700a4204d40ed5040045972e2fd738a8539029d01d081edc07ce07d303e9c1f5c0faf040382cd81674383845cb82bbc0a98866e466f219c10ce28c7f0320819100c8c0ca6065b81a340cb40651068b832fc579208c744632cfdd130e2d44140021835738c04b944bb22778136e257a09cc24fe165c86145cdba2f5817ae05ec061b8187018740ea703fe0e12d172e0aef61130b2e430a2e561175c0c3b030f03a781fee0599059b830bc0c34384b45cb8100115de36c703f22c2c5130e399042a28b4f008009e0e0204211b918fc86425aef831fc190c068803450195071f6abc90477280ec2fcc11b91ffc054c453f0e5883c1c396d1040231f90c8086424643a31fc0c820c860322019641974065c067d033fc0ca80679058f0af2411dc8abb056fa231d111e0604179fa24fc12bc89b712ed04580969ae39d08c48a5602470d1c118fe064c065d0e3a0226c1001193c8651463f8191018fc0cbe020427afc08743cfa0800846e5ca021100088208e6047383a7c0ea8384b45cb82bbc08c48c9e4329231fc0c8c068d0346045b45ea0ad4402a20d258306ce4b9172e2ea14340a34190d088c7f064301918193c0654032282bbc3c1c3930424723b3885984115bc1411b90c28b8d1423b0237c08e40619061b02bbc71f0e48e09b89dfa08008ffe0204231f90c8086424322a31fc0c820c86032301924193c066e033a033ec0d140cff032a033980d080a9e058f0e41d14fc0a7f09832151083042cb91ffc0fff02a629e100a88043208332e3ed0b6005f505878556860ba183515bcba7208b005451c70a29f871ce8c7f0326032781974068a0969a11890a580a560226a183509cc25da1ffc0cef033e033f815760b1e0ae10b2e4b03a59c02cd2066e4338231fc0c8806510969a14b014ac060d425d225d916ccdcb608dc86145c6022bfc0b00058102c103f9c08e00aef172e2261c0fc4af015e0b0519133d0af65e39086f6a1b0aef5de107fe07fd01d480f8807d503f881fe9c58435590d5c8d26034c81b780dfc0596598e85959c3fa2bbc6a3404005c46a25b870c08c7f064f019640cdc0674137f2e28108342f3a25a70400423722cb9081086424322a32180c8c0654067301a1057920a9e04632231d115c349013b88e194810c1001710e8418020d0b3c059f0bb7e080087fe0204231f918fe0cba04bb226ddc2c4e15915de3860463f832780cb20cba033a0d4680800846e4597212e909b80a560463a4b4c0810864246430195019cc1e0e04772d240153c08ff047f024fd14fe05b10aad0c7e065301a0457922ea103ff08ecd4b0c07e6421d0f3f85778cec45d4204b9465d232f918fe0644063f032980ca2b71e1ffe38381c1221c181c1e0e6f07232249c1dcc85021c1f22b9c15dee0ee7078383a1d5d36b80ee936e11d5d08461af5877487ff81c400e240e8707b701ca9124e07c942810e0b0704a8af670510ae71c1403aed6d703e5a117e08461af58f968e140ebb8200211b91ffe38044202010b408e80702470381c641c7609270713ae0480a0438134577b8108e1407048573814080ba238055a770da7c5a7a87145733237791bbe8d26034a309997b00e168597218511ffe37e645eb817b0186e061c061d038f81d4e075507332249c1f7eb7ed45738b50c0a0437ee03b2adae07e742119844cdf9d117e0501042302bbc6bd63f3a6dc21d961ffe3782039001c840e50072e0398038180a040fff1bd601c9569dc36a81beaa247c092223ee6f948ae707ff8395d6f9a8fff02be0df2c39143ffc6f621cb6108cbc721ffe1be502cb216556f80072242bc03ffc1cae8846689f0fff045f8de7c6f688589072ba23ed6992048a02362b9a0107edebe1ffe072d472ba29f85cd05a9e4a5e23ee4cce13c611f70987026e37a09ab1a19155d788646034233b4830aa23bc0b140906084a25fe9bce23ffc15dc395e15ec395e1ffe379957340e579bc483ffc1caea89b536c2247c092208fb46ab21ab10d5c8d26034b01a641bbc0dc769950fff1bc30a26c72bc3ffc124c072244230e578200a249c5d5236ed443f8221c088a0740074b81d406e2485011b8a8d6686ee2b3b442bc33b18597215e06e7a375a5ba18dd75193c8c9f4329231fc0c820646034081a340cb4068c16a20a0010c1a8b665ddf08c642002baf10874d9a80800b74304bb212e509b80e775b54016550b1a374b463f83278118c84185d7b0400463f033bc0cf80408455d81060083415c219748cbe463f8191018fc06516b650b2e4296029585792b47046532195118fe0c86065d01a281a0c0976425d2183116cc9a5208008b2e463f01a0534042cb90c288c9e4329231fc0c8c0681034681a305a881fe0140021835187e860023971e91449b8289819749e0c19770ae719e2221183a341cd56de28ae7057d015f00e9287464747a14080ba20a7e08f90581c2d120e7b45078dc006c1c39de165eae664517037791bbe8d26034a01ae00d7806c006f38275d13ac8b7719910bfa9b6d9b1a830aa1659213416566db48ae71b742140415dedafa08dcb6e3447301cd10a0470a26dc205026da736b8028103ddce14418510c3c07a944ff1c289b670db400a0436d35b5c01f906d74dada0eb80ec603b03699839a2dae0747422fc0a0236be44230d7ac1d1c07e46d7f066e4338231fc0c880c7e0653019445792d6ca1eeedada0f74074507db83eedb4cc1d711eeeb3ef0851b4a19b4cadaac0ec09c28457383edd0ba236ac569eada7c851cd8383cb422fc6d468aef1f6f06de4370234981a5e06f16a1f369d569ea20fc6bd61f8a0d24af676c170796426e03edd0ba2a5066c4e8dde46efa1bc10de286f2469301a500d2c0d2f034c81a481a760d56035c01b380db806e206e7037dc0e000d5f035e036dc0db40d960370035186c8e88bf1b3b2425d6c78883f0573b5eb9b2a016590b2a9097441f8d9a4122e08fb42c48d9a06a360fb659d8b655848bb6668577815d87db41005165e8615447da14640b248c6e031a820dc08208548043da10486c9284cd45dd81355002cced1a2f42b9c10fc883f1ac9ad8dd6bd233b119da0d751136e04380f3904014209099f884ba428c1d7c8ebf5b1e22b9c6c7e88ef67d133bb03aca1371afe418550b2c859542c802c7c828410050c2a88fb428c89809106e058a05930162410f68c4f42f20149021ac8639460f857e82f5217a56c189c284573815f06c2690a343492349d67de360b069301a501b6c06de0375036e86bf2165121e72d3d1a5081f690ba20795426e28028477b4e39afdb605834aa1a610d2c069906fd01b95a72c3afd0bca2e661afaa1d690eb28ae7075f226dc0ba2a00a6b3a883f6bed061542a8023bda5bc15e1af74185567ca0bc702cb216550c5a0590694f35d35af48d7a9675ed75e6bb0d46e6a34bd8a6762ced20c2a855002cb216550c5a058c483b234986db411b918fc8642463f83218193c0654424b34ee6b4733de19f28cfbda264baf1ae2c2cbd0c2ab59103ca21778177633b119da0baf06b8a89b703ce21790178cb97a165cb5b115e48d6c9193c86514329231fc0c8806460346832f80d182d44025d2a00122da060d42e0b4969a2b04008597232990cac8c7f0323032e80d140d1f025d2a00122e6ad4402e08465c306c100511f68519041b8d4650824d4365a7a34a11aca2d58d0c8a86460342015e06768baf20af0351b03ca21370676233b414ebaa5683ff03ff81ffe07f607f703fbd0ff00e2f038c01d340e9c077a07bf81f441fb40e5f5aafa299c0924091e024801d8911f68d56435621ab969dc0d26034b01a641e5c86b506ef01a541b8e06fe0503017a92c40356003c6ad5887dd4afb42004174415ecd3323a20d1ae1ffc35054477811f86aaab5580503076287ff0afa00a041e361ffc351e03b12afa00f1ab52c169e83cb91f748ffe1a508d4e1408a8c7e43212191518fe0c86032301a140d140d1e03420ba846a72353a0e8687a8850794978573a7a69a99228bc141e1497457381745344c3ff80f50b52d457381744e86c174501a4109021469ebe03492349d0d2ab3ef069301a500d2c0dde034f037e8697017a66a1820b14577aef1936d2cec5750c17a56a1e8d2606bb8133509ac087b44c321a790d281ae60dc40df769cb2dc6080320b14e9fa19150c8c0684057b0abed75e43ff869e2078d55f401d89140c20b1457b0bbc5107e1d3f463f2191518fe0646034501a1055f620f516808f668200ad389106ed2b61aac86ac4357234980d2c069906ef0371c0dfc05ea5a3685e99a649488828103ff869b207625a648d3692146b3ef1f8f148869ad0ffe1a6805df4695488fb46ab234981bbc34a169850ffe041f83f1d67d0d322108ca29613eed3260dfc58820a60936a1ffc2e6607dd210e411f68af65be508fb46aba1ab10d5c8694034b01a640d3c0dc7037f074f843dc245c69401652165e86155299231580b700dd745fd21a5837a410d887ac24dc144c13a60bd28dde46931f18830aa97f9189eb3e046fbabd9d7334cf7843f418b42c6418550aa00bbe5064818b414de8594424616519a3585ea8597218510d02068d02d0a2f9861fc100108dc888f20370b2e4959061482002d1fd18fe068a060b2b5110d1c8d1e4320832180cd4064268f90400463f019a42dae10220800846e42170217810be0e16438621c351c2e8a26051d2d0082960af2546ce1836165e97820c2b0b2f44bf225fd54b205ba0b59061542a80367c0da40df7054f8313d178e15625d78d16a0b2c859542c4973c820025a9457923455108708c6864f2194918fe0646034681a30b4fc3ffc1caeae685de133d80200acf2c67e084091a04817a5177e05e515638cfdc0800846e43ff03ff81ffe340c19fe0d0700f28878943a283efc1f6e0fbb026e0c2ed173e33b44340a34190d08acf0463f832180c8c0c9e066b819d00cec06540673019140ab40a9e02042a77808aa23ba6832873955b60e769a0a217445a86078e078bae7b9a092b97078bc2cb90c28b0b145eb817b0186ec2260f2487ba55b6078686ef2377d212e8d26034a035581bee0d5f021c823ed67e8890617e92f9c877323b3956d81da20e8a97de1cf50f0f43e4aadb07934185560288594451b2feb89330401834921a550d308d26034b01a641bbcaf861bbc8d2606ab1787836f21b811a4c0d2f0378ae7d830aa2c7d93b434fd1a8c8d26034c81bc973ecabed7784b4dc5ccc8dde46efa34980d28069206ab01ae00d782ea919e1aab1d1cde0740043f83a1c1d2e075003aa8bbc43a3410e46776887f073781d001d0e0e9703aab3b9847dac25843f41d400e74874656e80c43577842cb90b9a0b9f0b432cf0422c1e078200a9f4c617404300200a3ffc64c6887f044381110088a0e6f03a003a1c1d2e075003aa81028102e0478023d01c856638b37d45cb8175422e885d203a321ce90dc48dc646e3a34980d28069606ef01a780d680d8606fd010e80e7884b410b481cf90a0c04fa44f7a30796e1c18555ccc8dde46efa1bc10de28d26034a01a581a5e06b8036101b140dc40df706b301af00d800db706ff81be41b2c332f039d2cd680b288b1f0627a14680bbc043a062fa261817ec05fa3ffd061542a80ccf50a100506073da1cf908b2333f19a60313d0b188b1f057b8595830a218a00b100749422481189193c8c7f033481a34187e8605028f04f28254010e839e41540663e074942c626be41cf6844903a3210e85ba0310d039e2961849a0963e0a143326030aa16590b288b1f0627a14680874cace0aa0331f1911816310bbc043a04c3099e830aa86110b10bfae0c2a8e7759338c9e50a142102134301d195ba0330e457b886110b2c8b1f64ef0b2e430aa15400e928a7e196f2c9c1644632a706ef2377d0de08a6f469301a500d2c06c50371035980d8006cd06db81b981adc06f902a1016310c40062d062b86be408740611473da1495656e84490513013b80b5a05bc568c827180b42893602a20273941ca15320b2c8594458f85a05165e861542a8037791bbe86f0469301a500d2c06c2036281b880dea0df706b301b340dcc0dff06b701be4189e8542043f210e86566852e0317018b00a300611595ba16880b78860844bb89ef8597a25380b5885c9097d0b2f4537a14956558860e02fd048c427d42cbd18be861145dd018182d642cb9165e861542a80c9c164460dde46efa1bc114de8d26034a01a580a3806c503670367c0da406e20360036dc0df20a9f02c62188018ae1af90433010e8184e8611473da1cf10a4a8b260224826d80c0c2d0802d6215240b5a055842d0a2efc16fc269e0e74b2690e8d05880627a37dd1a4c06ea06ef02abd318c18550aa02e7d42f5234980c5a0db60b192dd01886aa5e85cb817540e8caa5e0e750fff18d881c801c8c0728039501cb80e600e6618f201c9564980724426e0c949172e294361770fff072bab7401ffe0e575886a80287ff814280baa23b713430a2100e5ab22f18618c8ed647c88ef02c80c88c2ca43ffc1caeb2195de10a6f428e0c8dc60b623ee1ffe048405238148820d887264727a11659174145569d41001194c8654463f83218193c06420231211245bb684ad0811061542a8014b818bc23c442c6234981b6eae7d434a0ddf820022cb90c2a8fff047dac16d08fc09060517828d80b288e4e42c682c7c08920c4f5684037dd1a4c06ea06ef037bc4c6285ea45df817944192a5320393216b40c2289b602d0a2ffc0b7c0b7e18f48269d63d88c9e463f831f80cf80408422c0ae68f070118908b08696149c0a3e0463a41b12c96327a08028b2f430aa3ffc0aa00e57577822e5c5ccc8dde46efa1bc10de28d26034a01a581a5e0692069d81ae01b3e06d20371037381bee0d5f035e036dc1bfe0d6e06cb02a7c5ba0310d039221428510831bb047da146460e029be0c2a85500477816400878059444c3016310a34062d133d2bc818568100108dc8b2f421c823ed08fc2fa402ca21610120c058a02c48120861d8315408ba0c40060f210a0573ea17a90bd28696069302efc0bca05e2036081ba80b58a53202dd021986190317118c02110008820442039ca39d91cf48462449b82898193e9d11139d040045972c5c9092c092e077701dd91d9c876a476ba1da109b80449168404d298b0314e8237218510a18050d0287028781ef4878643c921e891e6c90b9449b81124198e89ce463f8cce8237218510b00058107dba3d390fd0a7ca453f0112418fe067a158f06e24885a3498178e06ea06ef2631859722cbd6200110b183c842815cfa85ea42f4a1a581a4c0bbf02f2817880d8206c80375016b14a6405ad02dd0219861903122078323c1d0f20078e078b21e250f08b0c304db0bbc108920a2602d0ab42016fc09a7428e0293814742d3114df0b2e58618c4401f7e0fbb03ca21e711f6c87a552c7a168509b80449185f02df85a100a6f428e09a798860c4346192bbc25a86ba86165c861442ec03cbd0fd48f3e43d4a1370089230c75684012a426941005165e8bc702f4a37790de09097469301a580d9c07001747a34e808380549442ba172008240639452f2fba820022cb90c2a8539053b81d081edc07ce0787a1f251e4c87cc426e0a6c9172e30ce0563a2b19089205f207a3a14204d0c0a6f5746a1bc160f28696031b01be4308c19e959ec8c7f04570329881fca9783ccc1420276c1001144c2d2817b5840882372341959e08c860457165482830b3a508b21ec253aea8661aac86ac4357234980d2c069906ef0371c0dfc9dfe5de08f2f43c7213714d94c2406140917443712371d0dca9068469301a580d320d77035d01a6184bcb9991bbc8ddf484ba34980d280692035c01af02f0e8401428c821bc0874041044c3200786ab21ab11a4c069606ef0371c22e8b99a5e70ab92060ba1a290d188c7f0323031f8194c065215cb03d5d141c0a0703c8281103dac18551bbc86f14693034bc1bee06e00627a16282ca4c180189e858a02ef0165918be860e02fd016b10bc4306202082c050094225fe12ce0a8f172d040145e382c7c0a48c136083c1526080285500537ac12d178e0b1f0292017a51bbc8d26069d8367c0da40a9f02ac2107843d4100108028b2f58158b9f50bd285ea4693017940bc406b2035a835fc0dd40def1299018455ede84f404f7025f9097c841202dd01041129c841504eba223808108c7e568b86428200a2cbd0c2a8dde46efa1bc11a4c0694034b01b140dc40df706af835b8189e858a13010529c12fc897f49790104141b814964bfe1006189e8bc7058f818e50ab085c8043785498597a17784b62aa5a02f2816b1130c61d20c2a8d3f435021a850d448d46469301a500d2c0d2f034c835581b4e06e206fb81af01b5c0d3a036d01b800de408fb42af07e185fa6a5b1058f8c4f8882041a0212e087e469fa1a851a4c069606ab0bf750db408fb458fafd3830aa35581bee087e447da313d0d40858a0c78a1a506ffcbef02ca42f1c163e05e946ef2377d0de086f14379234980d280696069781a640d240d5606af81b680dc00d46047da21f94c04859542c4857e8597a18551bbc8ddf4378234980d280696035f01b385f38ae8f43600379c0df20a46031b0152509c8061142d1027585ff42c7c10de2f8a42980bd985f388d2606ef16818200a18550d240d5606fb8b9f5082088fb4627a377d0de4858a034a01a641abe0d460483a104443f410050c2aa3b7108109af00820887e447da1044155e2f7608ba017a51bbc8ddf469301a501bee0d5f13030c4f83712371d1a4c069606af095712140825a0a4a860846c721a586f7431f9470a8c7f064f1e0e86930dde88ba218401b8e99ea0b2d04840477a780826e289b83ff03ff81ffe0fef42708e5f83ff03ffc1c0c84e11c750d2603491d1083ff01d045e701f164764bcf2193c86514329231fc0c880646034081a340ce0068c16a2015310c1a860c453f832d8197ebbbe19742358426e04ba83c2a281c3c24af253066bb22165c86145793a2f5c0bd8061c15c90bcbd172eb03e08008c17434521a3118fe0646063f0194896a43ffc5e348e1f07bf01ca535ea86c8469301a485e360f0e42e8aef08e8816d98237218511ffe2ea91778a2bfc0b00058102c1011c00e5c87e25785217441e2eaac65dc12f01175c83c5d5cb889870f03882305cb6043a1e770b2e53e1a15144f948cfa463f81904193c066e034501a0825a6854c4296029fc409618325d702eec5d7d0b2e430a2ba602d0c2cb90a8a045809662b3c059f00a7f053f0168515760c06091305729578aeac823722cb91ffe2ec80969a32790ca2a586063f81910191c0c96033e019c00a988a7f053f01685157604ac13e1a20d9121e10d6165c8a5615e4a329918fe0cba0337012e90a9884ac31b504004204231f947e6a3a02c0b2af15d6d04005755ab058597a1855558c2ace42f4abab0563c8bbb02ef0baa09e74af996abcabed08b0b3c2086010063a208695434c21a580d320dfa037297808597217380ba016860dbcaac41b7f052c118d0589028c82298483c18000b820c3f425d212e50be883da0cc00cc7026009a682a80355944442cbd0c2a855002f52b9985cfa862d0693035fc1b6c06ea02c622ef9120c048202dd04ed8371037dcb10410011e0c8f0744db0abed0d0486845678219040c8c06640322810210800ae50020c020b85c928526134f0fff02e887248597a18550bd485e942ef02eec178e05e20627a87fc2d64a9783cb4192419740674059723ffc3bd409b702d0a25d916ce05b1400d06814683231fc190c0c9e032a0af255bc410011ffc2d9a16d5220fc5b822df7421287441559caac603492349d0d2a869842f4a34980d280696034c82efc0d9006de034f037e80dca16200e9f0b8540fec0e2f03a683f680f50879e557da2818173c0af615de01a0956d6acf047972190408aa04180417026d840ea8664051f89a78597a185510f684840a1a016550b288ae703168313d0bc205ac45dd83a380e282df84503011600fc82df94237218510b000581023809f0d19f4864154bb2cf055f70a0656dd073903c703c5c0e12b74e08fc9dce1aac8d57435621ab91a4c0694034b01a641bbc069e06e381bf80bd296200e9f0ac79082a21ee1bee8dfb4693034bc1aee0d7623750ca7432a21904190c066a0333013884efc98546efc281815ec2afb4340a34190d088c7f064301918193c065403228af251d9c104110aea4c40d2505964de2059584fb8b6f81e2eb67e08dc8a0e11d921ea41e9c0e7a038602bd855f6acf04340a34190d088456063f832180c8c0c9e032a019151c3411b95aac2d961694a27dc5b3e8a0e11d921ea41cf4070c5aff046e439c81e380e122d810f090b2f430aa1764559c3c7a0800846e56c3a10b810be0709438c8ab39176c0b9e02e60abed418806814886899696c18b5c10e72acfb1cf5078e567d87a9850381e1555f68af60340a34190d088c7f064301918193c065403228af243a7e08c650892bca8200211b95a7e0a0605cf0abed15ec0681468321a1118fe0c860323032780cb20662032a019840c8a2d3b049f08139086208ee4e8a040888342b8387ef03c5d59f63d3a0c28aafb45f701a051a0c8c7f064301a280d200d1e16a2030590c020c3f42c2ac7c8b730614859722cf9607c19180d08abee55f690fe3a7f2d3710fd1176193d0bb641b1043102470112168f42cbd0c2a8d3f46a3234980d32b42e0f0a8a0703c222fb808922d190463a271967e4b44c43f41160115c2d2315f8a11216904100108dc843120372bf1424701618118e8480464fa1904657c19950ccc8c7f0643032780ca8b40a165e8615469fa351928320d26034c83c190dc40df7037917848663a199118fe0641064f0329c5792231e0a084f3a136c10b9489184ca88341d3e8e8904e8850713ce852301778627c33bd59dc19e20cf48cf6463f81904194c0c9f59d506814683231fc190c0c9e032a0af2446342cb958d2acab42cc02d7c0b5c2cd70463211895792856006532195518fe0644033a019d819ceb2e608dc8c9e464fa194118fe06410643032980cb0066d0339019f00d1a067506770af2411dcacb416612b2e5587218520800861445732b2e50b0a0c3f429001221105e2a3a0ffc0ffe07ff81568153c2a9e0c2887fe07ff03ffc0b1c055a054f030fd0b0a2a9e08dc8b2e430a21ff81ffc0fff1644a2afc0ac40561023123279193e8650463f81904190c0ca60339019f00d02068d033a833b811dc85a145bd816f815cc858e02ad02a78187e8629154f0b2e563d823190a582bc946532195118fe0c860345034180b428b7b182d05dc0c550400423722cb9193c8c7f063f03238194c067c0340823b90b428b7b05bf016f815cc890f041b04088200211b9165c8614561ba2dec58948c9e464fa31fc0c820c7e0653019600cf806810346833d8579208ee42d0a2d7c16bc0ac642c281021187e8c67063301221105e15c2165c861444632af25194c8654432b231fc190c0646033d034181a3e05a145af82d78158c858503008c3f85972b094118c852c15e4a3299194e8654463f81904190c068a067d034180ae485be02d0a2d7860b411b9165c8614464f2327d18fe06410653019f00d02068d067b023b90ae4857142df016380b428c3f45af82d780b0a2b1a165c861443ff03ff81ffe0b3f05eb02f5c0bd805ed02f70187018740e3b071f01d540f020f8f03ec01fd00ff8059a07fd21fe11ccc863e04938138415742bec1f7f0400423721160115c406e0840102257ce076555f4017443c8410a4b30c28195e2c74410d2a8698434b01a641bf48f1657aa8654464301908080085d115c901e41118c8504101e07b582e881e410a080a0e03daa3d5d08dcabc90463a2319111e045611dd277208dd050a11db87441086c17440f20ab9215db83d5d141c2ac609e72ae88e884185540c085de06378c4f841f93ce95d48ae6d0a941d3f463f2190118fe064106670adf519f40a260274211802b94ae3c0f6a850415630ae883a2012f910fd0695434c21a580d320dfa0372858807e74100108dc88c7444784b4d45cc100118fc0ca615bc0408823721234091cae0208008c9e4329231fc0c8c0c7e033481a3008108c1644578293c278cab180bd28bc72abb052c047728d9d54841964199c068a024f0aba860b411b93a2808c7444788ee8597a18550b5005a902ec8834956743a380fc8adae0ba2a97a0800846e4597218510ffc0ffe07ff8ac7917ac061c061d038f80eaa078107c781f600fe807fc02cd01670185c0ffa43fc239990f32863e055d0138455a48b9702e881e2955f284310204231f90c8086424322a31fc0c820c860323032780cc4068a032a019840d082a9044772293c0a540a57029601210118c8454022b012180f6a85041574aab18176c05e945df882bc098207a042642257c178c0521049b012f92aa2a94e0ffc0ffe07ff8ac1d0ab2071507e783f1d1eee07e203caa1cb10fcc84e1031f0ac2056162b02152f078a820022a984f401022560a10020800ab044ef32afb8f0383ddd580c12d957d410010fc42a5f05972153954c6636a22722cba0f2a8b2e430a2aad9175e0bb602ee02edc1eeeabc2477882c2080084084322a19180d082ae92949052a139f0b2e5572816850b98ab520ffc0ffe071f01d540f0207d807fd21fe10c7c0b2e43ff0ab51172e05cc02d0a3fe91574ab3a55a407e241df0b2e430a22f5c0bd8a9920bd48dde4379234980d32069206a30744043f437790de08d26034b01a480dc40d6e0e88133983ff03ffc1c0c8aba1c7504014597a24bc093012fa551820ac020022cb90c28aaaa42ec082f0132c852809930696034a9d10820022cb908108c7e43212191518fe0c86032301930193c0662034281a280cc20d1e0342081390a5428a3453f0aa4054b805a142e601f893c5c2cb90c288bd702f60c168200211b9165caa6b446f811c0091c2a8342ccaa70820022cb954fe859a54e1040042372102118fc8642463f83218193c068a03480a9bd1a3c08c745cf023fd3ccc45d8193c06590463a223c49f43ddc0fc4040048bb0100108dc8c9e5173208d182f0b2e5040215350b805e4e22ec19ba09b8a73a194e410a173c05f50b692604165f0b2f42e302e3c2f4c11b9546c2a3f4ee70b2f430aa35580d700d7b035f01b080dc40df7047da130809b289ef42d621790138e8c4f4517817f01774974608008b2e46532195118fe0c86065d019081a0c9a0a08dc8431024702319118e88ff545f06940d8104005515012e90830269e081107fe07ff03ffc19748cbb432f231fc0c820c860339019b00cea0cee054f015680aaa8bb753bd0400423721ff81ffc0fff14fe232e91976865e463f81904190c0c7e0653019c8198c066c033a833b808108a9e02ad0745011dc8431028a8a779176e049c132f0400423722cb90974a04a14f701021095804180e8a01685118c8d0642471655823721ff81ffc0fff063f2190918fe0c86066b819d00cec0654067301568153c27734237210c4091c08c7447f811200a80155208008b2e464f2194518fe0644063f01a04197c9a0a0800846e45972a2a15364880e040781100088208e6047383a781d4e0462464f219450ca48c7f0322019180d020cbe033801a300974a04a02d0a17054304100108dc8b2e54aca14e40a740a7602d003db80f9c0fa607d70201c166c0b3a02a6219b919bc8cdf4338219c518fe06410643019100c8c0ca6065b8331c1a1e068d0663019d40d120cd603288345c197e04ba44bb27a44530484c40262815593c1c08ee4247289f823721ff852e8295f42188131811dc848d14b4823190bc00486022b024394b0411b90c2885dc04c7030fd52d208ee42470231d089005f9332b046e430a212340a4008c64296a1158090c063204d3095e8237213290a5205150463222b84774100108dc8b2e54608a50d092a092e03b703bb812ec8cba465da32f918fe0641032203298198c065113b9a10c40a2a263e51b8293e430a230f80fdca00a0800846e430a2a46d0a1807c1046f811c84efc26fe54928153114fe0a7e02a88154851caa883063f812e918fc0ca60340810210958419a524404ba502528d7865d232ed18fe0641116ea3318176e424e08008b2e430a2a009175e059906178a43151ae04ba465d231fc18fc0ca61459040882002a39518fe0c7e06530102151e48c9f4328a19490c8206440323033180d120cbe033801a303d22054d42a62154814fc04ca42fc814a8306c100108dc9d140477210c40a2a048e026522319198c84180320832ec25d41930193c06620337015350a988552053f0a28c265411b9165c8614450f017614014100108dc8b2e430a2170808341e0702042168520c00c7e432122ebc0bb00c7f0643032780cc406540f07023b908629d26165c861447ff82cfc17ae05ec073324d2945c4783880dc100118fc0408545487afc08741e820800846e420c8106809748cbe4322019443a28a29e23ac32fa1f9ca29611dc848e118d0e8e07cb28a08294828980a2aa1860ee8a27a11fe231e1eee07e403f126d88200211b90ffc0fff1401210b810be04750381238380e22071a038e2100811bc04711426a211850b6a1e61b3e06d206fb82a7c82ac2bdd3e6432ed197c8641032201934198c06510265214a4144ca186165c91f2142b816850a880c0602a62153514fc05511430234591a2e868c4320819100c8c064d0663032f80ca404ca4f48814a4089a231e5000860c4346a31d818fe9f06176e049c102525830264c1a051a0c8c7f0643019880d140d1e08b9a14580bb8132a0e089c2842be01c5914fc11f2038a2a0f8500c86814683231fc190c068a068f169f8597a2de80a880c0602a624898107e106802d62a07d0d148d16468ba31fc0c820644068703318197c2824025c2132509540bb6070ba179504ac2cbd12de0b8645df8425c9d143ff822da280043062305d0d1a868e468f2293c0a540bee063f81904190c06620327019a819fe066604c7a2c7809c4096f0573213c022e42cb90b428bb7024e20a193bf09ff93f2418512dcc18320800868146832781d18fe0c860211032e80cc406880345019843d22204a025d27afc083404c102a62153514fc055102a9013290a54051641af046e430a21ff81ffe2774457f816000b02077807cf81fc508e00618039729ed00ec088464f9306de4370234981a5e06e206fb81bc53bfc9b810b2086124f8c10020800a7c1463f831f80cf80408422c015142b842cb919740688034507a44409404ba42d0a17080b82054c460ba29f82fcc22fc3850857c03f4229f84f08a045463f231fc0c98067a056322b1d17dc225a47e69173453f82edc09380be60b690c7e4321231fc190c068a03480347847e6917345db8145817cc0c760c5504014349037dc10fc86a1434b01aa02770499a165c86144bc9a5a2c187e8631030026dc8597215312cd20544462124d7476111742c4104004597219b90ce28c7f0323031f80d020cbf1022a68293a4270d8f0708ee8246a7648200211b94ec68cba465f231fc0c880c7e06530194408109e0e0969a12384774100108dc8b2e5025012e90b4284ac02a2017043bd4040842a6231f90c848a7e02a88154818fe0c861091219880ca8066104570130411dc8515099504005398a1a051a0c8684463f832180c8c0cba033101a280cc20d1e0322845cd408a051602ee010212c0e9ebf02a90130426541001165ca72543452345d2ce08c7f0322029fc152c0c7e065f2681820022cb94e2a204502042581d14fe05a14256030180974860c465d231d818fe068d22e70b2e534f28fcd2c0a8a9602cc0127017cc824e165ca702463f28fcd2c0a8c7f02cc029fc09380be603452093820028114081085450a9b04004597221180a9c854d453f88b7518fe0cba025d217080834835a0c2a86de46df21b810dc28d26034a034bc0d320d5606fb837580de20d97047da313d4c628a2f2315211c135e016590b1223ee0b4285f50c1b269303caa1ff81ffc0fff026e01c541d1e077507cb83f3c1f8c07bc07e3a1f940e5887e64493813840c7c2689429809a404d7a0ebf4e14215f00fc28a7e2d4f26834d650d56435621ab91a4c0696034c837781bde0dc7037f149a830aa9a784d3e07a64517814604c948d564357234980d3206ea06ef01bf84c628c4f42f203ce94b0c9a464cf01852165c8c7e4322a5e4d18fe0646065d01a10409404ba42e085a187ff08ea07e3c9995346c121011de255643b511f20f0708b79436e8696080284300433267f836421b294232365a42ce80c6409404ba485c05a183caa99d90c28a62e53168281c0f4c9d27430b261483ba83e5c1ffe2653039621ff81ffc0e8f07e783f1d0fcc8f3a53168995c45bc3afe090808ef47610400453f0102128501ebf42a6232e9197c8546063f8191045ba8d17024e20918ddea15f00fc291f24a6714a44747810e04c9010240537a148531741a500d4021fa1f8c07bc11f7061543ff03ff81f9e0fc603de03f1d0fca07e653172148414de86c84364a36594c580d26034a034bc1bee0dd60378874f021600b2f42a8110383d8a9429018c1b210d928d26034a01a481aac0d5f130288fb8597a17780bd085ea45c38986810f685e6469f21a643774136009ac0a6f44cf21b250d281af2165c9e914e93a32e9197c9a0b431d031fc0c8805f603408345c0b4286000c190a3602c5260282f422e1c2f541005106e041042088907830aa1649189ea08a1b750615458f897204be00c4f46fba1bf91a4c069912ae13d192f3a37790de28d260697835581b2c08fb451b0a6f830aa2abc0bd085e94317029bd0d9086c943652365d1a4c0694034b01a641b4e06e206d7034e80db406e102af045d12d8c29bd0d9086c9469301a501aac0dff047da162862fc18550a5c25a6047da35590d5886ae469301a580d320d37036b01b600dbc0dde06f781b501b8e06fe02af0313d29340aaf0200a18550bd08c560316820dc0b2c885742bf21044104c15b208028b2f430aa96011a4c0d3706af035dc0dd40dde041b810e8155e085742f4217a5082205b50483a1628189ea5624a828dfb8237296183c1c08ee432a2800c194c8c7f065d2111864f2194518fe0644063f032f9088c10050c2a869206d381b881bee055e0627a16284a768401430aa1044104c090746afa1ac10d280696036c836f81bbe06f806d78165929340aaf02bf217a118ac15b208028550020901334155e0bbe0bd106c803750377814de85190557a27b926ba4f583ff03ffc4a5e84da090fa12d80a04043e0399226ec137c07264392a624c08028fff12860393d1176253a129ea34981a6e083710ad04014349020dc208410051ffe04110a14094390af8072d453f21878597a18550aa044de49fe2524448b83ffc09fc05020727a1c910a44250b4b7296978200a3ffc49ea8590048b05a5d1a4c0692021e01c994a16072444db85a790822142812860393d1176250e42be085a8396c1655261e235e4a147fa249c010060c288cba465f231fc0c88068103468345c405a0c3f43011789848b24de83ff03ffc2026863e06fd21cc90ec88696034a90a3830aa1ff80aa00ebf527121230294890a34349234981b6c06de06ef016550b28857c02c62188821e61f9a1ffe24de0e590426021404108851a1a491a4c09172d2f0505050781424cb043ffc117e24c31260227dc498c24cf0e59048e118f0438079d2932c47141e2a42d207b1450381e992f2e86ea0872237246ab0d261a6f07fe07ff818f91dc48ee9122e0fff124ca297c0a62121f4270826ec09c00501039621c9942d20e4f4200a18550aa008370244810b11a6e869c469d234980d2806960b4f285fd0d800db706df81044082404ed42caa165118ae0acf0b190fff048b08eb80802861547ff82198106e0489120fa10e408780726523a01c910858850110b4834dd0d388d3a4727a34980d28069606fb885fd1bac06ca06df81bc014de8594462f028b8189e8bc744f7233c02ca291bd1a4c0a0648a904014597a18550aa006ce06cf81b480dc40df70b4f22a7c234404120b1021bc10de286960697835b81b2c04be4537a3178189e8bc702ac217282a4c100108028b2f430aa15401a6e06b50364036d80dd40dde0215229bd08240c5e02c622af8485e85e205e38313d1bf4869606e3846880b5884be42d68253c47e6040842a281160439c883648b6a562064743ffc0bd2a27b48d1225e8145c0dc64372239390d280d2f11a6036181afc0e4f44e389ef820022cbd0c2a8fff02a801cb108700f3a51f5234980d6a0d870364036d80dbc0dde0537a165118bc058c455f0281823e423f24e8828ef00d2a869842f4a1a580d320dfa03728313d290c863002f0816b10b5a0947025f2253c439c040850a90b2e820021e29436e040850c9886a80f2a8a2e0f4d0401430aa1a481ace06c206fb81c003a20041043c5210440824050110b481ec542fea3ce0627a146014de86c946cba1a500d3206c00370813b518ae165208008615431008624096809f650c682ffd03fc2f1c627c1b94b10418550aa006c806db0377814de858c431705ea8e882409c8d141ff81ffe12600e6506924693037782160743225a810020a080a0e0f430fff11d6a8314398c8ce913ee0a66029a08e890ffc0fff11d181cc9156c1cb20ffc82f646f207e2473d0c7f05f320ce88f908e584730239942848ebf91af8758825b08d7c75fc3ffc0e58a38a03c52211846dc07b1450381e994354179710dc21bb8507014100f4ca34c0f63211211dd046e463f2190918fe0c86064f0195011dc848e044784618285028583ac43ffc0872072e11aaa12d846c2884607ff847c846cc0e4f51af0181008b208c64bc9814b0468481122b10329a1ffe0a070727286a82f2e87961ffe072245079bff8329281f90c8c063a030101a30306419641974093f09730fff039701c910a120a0e028201c891c9c8e4f4237286a80c0804590e9f88d00422408c64477214b0194c95880c190652503f219180d1845b60dbca24c0dc107fe07ff887680e5c07324396218f80b200ab61192a1408243e0724519585b5839143ffc13f609ff0727a39390a4489421ffe22d6426d0297c243e89bb04df01c990e4aa2ed4693037dc0e008c3e165c8c7e4322a31fc0c8c0cba0342077a84094168608008b2e47ff88bd445f807224a140861d14fe086610c68102118fc8645463f81918197406840ef505a188f903ffc09122187453f01cb50af883e2408a86154b02a5e4d0c500bff0627a2f1d06ac3ffc0dbc0595443308b8d108c20454391215f02d3a1cb61ffe22de0391215f045b01cb623e4864e08008b2e463f01a042f86102214fc1428430f0fff115101c892dac0724448b02cbd1ffe05500b4ba34981ace06c203670367c0da406e2037a837dc153e043c0393226dc45740558443b015250b8a5b02165e861542f102f1c0b588c4f43140219810ec0489025a08ab115f411744299040047ff8303c2c0a09f602042393d12ac08b7051d186e845f8245808028b2f430aa3ffc0aa02233512801c91108c2277469301a680d900db6036f01ba81bbc0a6f42caa16510a300a2e02c622b380ad0227b42f102f1c189e8dfa434b01a541b8e05ac443b01041094a1052165e85e942f4216d5064c10050c2a8fff02a801b381b3e06d20371037dc0e000a9f021e01c9942d00e4f4b4f2102444c8851844a906154537a1b291b2c8d97434b034bc0d3206da037c81bc40dc2149a02caa165142d60c4f45e3886240a921562448e0a6f4364236591a4c0d2f0371037dc0de25b220a300a2e111e234980dd40dde110122f1c0bd285e842ea20c98371037dc23441620437821a582d3c8d6e04a3097f830aa3ffc1c9ca1f603922885d1a4c06e206fb846882c408ddf437821bc50d280696069781b101adc0d960370025f912fe8a6f42ca23178146ea14e41e3061542a801a680d6a0d870364036d80dbc0dde0537a16550b288c5e02c6228dd159c0568021e08809178e087643fd06154627a55752f0a37ea0bd285e845d3017500998041404bda40b5070418551ffe0550025b0211843c68d260364036d80dbc0a6f42ca231780b188abe08f9086a84370043c0e4d040147ff810f00e4ca1680727a5a790812048942ff21600930a18f8157404e10a440245c08720ebf43f108718279c1e2a1ffc0545022c04c39106c8b1e4647a32183404211842ee8abe10df2291c0a440f3a50b407b190cf81e99437404381e7511f210d5082011ffc05450f5fa581d19748cbe453f831fc0c88130e467f0345c22da2c7a18fc9605463f831d80be85a6208008fff0204210d10c808641192f0866021c03ce9136e1428043f21a891a5e0d960537a28b80f2a840045972861d14fe218d10a9040882a287afd0952045830e10c0e02f0a0d5820022cb92cd2860a15ee211c0b2b16070ef50812888042cbd1ace06be03610271c13de84f942e484b4821c03ce942d007b14291021f90c2a86a24a2f234bc1b2c06e041b305880afd0a7e2d4d08460ff4232e9197c8c7f0322031f8194c06514089050205030487c24c28aba0a44010e475fc37dd1bf48d26034b01ad40d2a0dc725e506454bc9a1918180c50a6128c04a1146f0b2f430aa15400d2406e206fb884e4184e85fa05fb816e0189ea00246efa1bc50d280d2f06db81b8105f410050c2a8550037c21be51bec8694034b01a641b6e06ca06df81aa814de8b274236211b518bc08ba0ff3058c8477212380890231e0c808c8743208191019f40679407506de46dfa1b811a4c0696069781b881bee06f90378949a84fda03f820027afc204436fc2cac1160204441f420788d26037104ce51adc8d6f434b034bc0de006fa29350d3f4350a35191a4c0696034c81b881bee06f90379149a823624c3c2cac137049fc80b40c28864250449793825120668f5c05a1820022cb90c2884084f03882050c8485a1464301801043c744466f42cbd0c2a863405c705e68200a1041096aa0761a4f04a4025885ac8a398a6f89e38a6f884b85ea82fc860d8f0385a1830aa313d20ec18e6419a82c20c288a4f063b20a4863b169887ff03fb9157482ee418c3f1e0c2a855003170bbe82ae087e821c87e5859721685127c8681463f8659905a040182c60b27855ba09488bb0662831f0425c858419892108134a0c2a8b0605838594841d887b83ff02ae87df43ff87dd441a08d1419700cc804ae134f046e430a21430143c0e7e03c9226594118198a134e8c3f4cb40664859721685413085f53b1d07fe07ff03fb823443fbe09c8275e165ca0910b43052e120f10970bd10aba0fcd060d463b208f8b45817d40c2892ab332d068a463f831f904041a5037e41808190c0d1e187f04ea08d508be08d5040144a30227889ac5e4c081010022f2610220c288c9e4329231fc0c8c0681034681a3101941a5035a418510d028d06463f832180cb20662032a019841a3c093e080ba30fd086205dc409d04014597a1a480dc4041044b385ac85170128014de86c84365234980d2c069206b7074404bfc2c380862062a45f381130127c0480452b099784cba2659136c1306180c168609b8049c12ed0ffe03d4227f901a44414200411b9108c203f047721158e89c1001091c08c644578408844788c7855d85728236a11b1113e04510ff708fb87ff07f943d4480b461fc137012ec84ba424e17c28597231d80c18860d46039197859721ff81ffc051c029201e79136e04a8025d232e918fe06600663819940cd20d0f02600138809a284f045bf85e088518283c10fc9488083d81a8511f68696044f01aa0236c6d68dc8c21f9082413360864155a172c16b20d2c1ab2190c190a0c2a91740613218d05e7c1298267418550d248695469301a581abc0dfa0483a2c58627c35dd0d788d26034a01a481a9e7fb611741042214611b6080284a642090209c236c26dc095012ea08a210421ffc1eb703b1212483bc67f7a18ec05f40c1b1f630fb0223bc08fc1fd24809a37dd1bf48d26034b01a54214640f23a1a9ebe0fca843f0165e861547ff017a50bd08bb602da83ee90b588b7a0fb503cb90a3205de0fd8a428d109c0469034921a551a4c06960359035dc0d9006ea035d037e83e7e29be0802887e469fa1a811a4c0694034901ae01acc06bc0fd287e6420841001089c040848ea231f90b080c7f0348058150a280c7602fa062a8200a102410dc04a623751f81084b82cbd0c2a8ffe043f234fd0d408d26034a037dc0d781d41079725e0d165e8b8705e7016b116de750a0c2a8ffe0851a11a4119e0692434aa3ee91a4c069606af01b200db00dde06f7837e829341c510537a31bc189e8907458b0afb826e024dceae4428d0d2a8696035605df447dc10543e2a1f5d0f6f2428d3d281a560c2a8ffe0477811f83d7c0fba4f9f2428d109c0692434aa34980d2c0d5e0359035dc0d9006ea06ef01ae81bf410130e86a17a108d208cf0e288241d14de862d0e2d0c4f8200a2cbd1ffc0550081e234980d240df70f8c210412026044e0e86a21f938a206a048ea21a5021f80d3606af836dc1bac05e845db016d43aa285de02d622c5d16f40ace020a224d81f8e9d5c44db810e83cf437dc202610970bd30ffe05df87be908fc1ebe0f00211b9165c8b2f47ff032e918fe0ca6066381a0411dc9de502d6216b40b4284ac07e3a17940f3c89b7051f0219c4d3c7b0119748c7f0340834383dd28dc74372a1a580d3206ac06fd01a6011f69013085187b64a4442cb9165e8ffe0f71016850b5a1de40b590b7a025607b793db0428e20ce0d5606fb86bc92026050530750ffe0693a1a551a5c8694034b034bc0d680d860356035f811f689c707dd21518170c8fc745ff8301c0bca0f66425a014140a4413e21ffc7802136e507e0dc486e5469301a641a7e069821ed0600187f0b2e47ff022fc3c2e1e8f45138223c091c08c7464f2327d0ca28c7f03208191018fc066503408333c197c1e9107972778c3c500400420422cb93d2a1e5a02d0a24e8097289ce44ab09c686e3a1a580d58177e11f704dc049b8976859723ff83acc1de30eb383cb93c3e1e2a0f25a7a040b429dea0f2d2786c3cf41001165c87fe07ff03ffc12740976425ca29580a500956020c01068118c8c9e464fa19410ca28c7f0320832180c88066503250333c0cea067e0677019c0138c043204e7a17e00b6005b205f781530161e055a155d0b2f47ff02de83bd404ac02d621e7909728bbb049b078bc1aee0dde02f4214c84cfc1001165c8b2f4f190168516f404084321232180ca810174242023ed1aac86ac4357234980d2c069906ef0371c0dfc05ac480982eec2f4424e812ec8a573c5b0d2606ab1e188200217d822ee1836165c8ffe0f0e0168512741dfd44bb2371d136e06960f0c879e8237234193c0c781e1ffc77ae1b8e86960356010e047dc3ff808fc04900eb303cb90a321de30ef0a77c0f01c1234115c231a18fe064103328333c138c273a3bcc10023b168c860246965487ff077d53ace1d6b025d226dceb4c2cbd1ffc05ad049d016b112ec8bc604db879e8597a77943bde05ac42d69de88edd10688200245d81ffc0cba0eb4a26dc095412ea08009100165d10780d090ffe02f10fc787ff015707e3c10051ffc1dd24809a37dd1bf48dfb469301a581a5e0d3f06bb81a541aec1daf10fd0ffe0ee4041a010fc8d46434c81bc80bd085e94ecf8fba8200a76e83b5805e946ef2377d1a4c0694034901ae00d780837020821048e9c410051ffc06e246e3a1b951a4c0696034c835dc0d740698041b81041082474a608028ffe07dd2767c0bd08ddf437821a500d2c06bc069d0750908247462165c8b2f45db016d40b588b7a0eba2759c3b068a56052b8762c0b4285f6049d029fc0c1a85b4468b2190434341a051a0c8c7f0643032780ca808c6422a9017820022cb93ab884ba449d010600b4286814683231fc190c0c9e032a02319091a405e08008b2e47ff03f1d0874079e44db87571127444021ffc04a903cf217947e3c74c420041370126e1d4144bb232e9197c8c7f0322032980ca2745612ec8b2e465d232ed18fe0641034081a180b4285f6053f85b4830aa3ff80aa00f2e45df21370126e0628051b018b412ec9a0b4483a2fb8114c1fa60a32267e09b809373a7712cd080106154bda01790627c100112ec91761975040047ff074a81e5c84dc049b825d919748cbe463f8191018fc0ca603289d1687ff013353a2e261a0c288a26026e024dc12ec8cba465da31fc0c82066503468333c138c0c3f42fa09cf841b8857821d0fc782042405d08aa048d118d0c9f43208ccf8200a1094109e1042117e740e0d248695434c234980d2c069906f7837e80dca526a08028b2f47ff018243974858402410241821f81cde0b30821f90f1a8d3f435021a851a4c0694034b01a941b4e06cd06d70379c0d500fba4236a23590a0a0f664cb081fa5162c08be4204868740abc687a0c2a8ffe041f810a4109c10a343c6a3ee90d2486954697234980d2c0d2f06af01ac81aee06c8037501ae81bf406d50e1a829bd38b40c4f458b01fa514fc057905f7047c82dd8185442a6215b856343ff839528d2603490428c2cc2078d47ff03ee9292e8ffe0298014141ecc91d4444f865843f4c34fc1abc06b206bb81b200d9806d60375037781bfc087e4237218510c2a8ffe041f810a4109c10a343c6a3ee9343a0695469721a610d2c0d2f034c81ae81bf406d5037287144386a0a6f4e2d01470189e86280c7883cb9144c04dc049b825d919748cbb432f232f918fe0641064301910194c0665033481a040d1a0ccf066b0345c202e8c3f431d014b5090a1c5f04e302739139e888e02f902fb80ada1fa6165c860202792182912ae472e165e861542a80188018de052402f4a17a1130c634e0c28861547ff01448146c05190627a3cb90c6004dc049b825d919748cbb465f231fc0c820644034681934199e0d17061fa31d80be8060d4274a15e444bc3ff80a600505050b023381ecc85d10483a3ff832c207e9458b01578d124703c37c88bae03a803e181fbe1b5a0dc8a1090214686924693a1a551a4c0694034b035780dbc0dde06cf036980d5806d006fd041743f241855172e1bfe447d0287c0a20074107c3811e436b41c024214861e078745b89096c1a564282988a830aa6bb80c2a9be90dad06e45085210a3434921a551a4c0696036f037780b2a85964858017a5372e8c6e047790a08d8d21394351c85d10e8d1a6a0c2b04014dc506ef5110e04440222823dc08f80751040b811e80e7c8505046ba35390d508d26034b034ec0d840df70365036fc0de0059542cb26f100c2a84f94537a18d418bc313e0c2a863802908313d10f6862d055785e8830aa6d6837281bb5450f814400f5c8505349f1b91421481090214686924693a1a551a4c0694034b035780d900db6036f037780d3c0d9e06d301ab00da00dfa02cb242c020ba1b97447781624214090d6428287b18d97a14c00a0a65820c2a8b060cb385968b3086e3132ce1ad642829b308d97a1414c27413b836e28e8703dc03e781f4e1b5a0d6d21090214686924693a1a551a4c0694034b035780dbc0dde06cf036980d5806d006fd041747cb46bd836341b5a07a781ea81e8c1ada42120428d0d248d27434aa34980d28069606af01b781bbc0d9e06d301ab00da00dfa3227061542a80283c32ce059542cb22c1c36868479062306bd50d9086c94365234980d2806960349036dc0d5010a302c621148236c1855365e99670517816550b2c858a0d982428d0d248695469301a580d900dde06fd029bd21600638189f1229278d1a0602caa1659365210a3083d9af2830aa1a490d2a8d26034b01b201bbc06ac06fd042c011f6859102460313d18bc29be08028615444381110088a08f7023e01d4408f40e7b45078235d1a9c8d4f4354234980d280696036e037dc0d800dd60365036fc0de0059542cb26be4189e8638058f829bd145c59460c2a8c5e062b89d782729af1830aa287c0a2029be291023ee0c2a86090d72a2c18160e074c02cb21b791a4c069208519113841d0410820022cb9356c8495024b039bc1dbc0eee03be03bfc35aa16610d6b068183402165611de472a0c28883f02148428d1d9c8ee6434921a5509728d26034b032e9197c86de0356037e818fe064402caa16590d1a0d170d5c223bc0b1210a043bb218c00af25fc20c2a90a633ff1a6e0d4706ac11f0e0f0e421496e28d4d223bc32ce11ca42148109021468f1e03492349d0d2a8d26034a01a581abc0dde06cf036980d5806d006fd041743c541855340c059542cb26a3d085210a34cffa3c780d2a858834af1661340304014443823dc0ea20817023c011e80e74850902148425c08da8d4e46a7a1aa10d528d26034a01a581a5e0d3b0371037dc0d8806ca06b784688290c16200537a25f9135c21ee096c19f50d2a81d18d31435390d508d26034b037dc1b7e06f0084e8595830aa3dd8340c059542cb21f78341485880d00a428d0d2a869620f5102414df06154d262287c0a2007410cb0029bd0d9099651b2d06154d07a68ec340c059542cb21620340290a3434921a551a4c069606ef01ab01bf410b020e704014597a1855110e044603a881028343285880d12234981bee0c4f4d0d016551b7c86e0434a034bc0d9a0dae06f381bc4d0fc2cbd0d9806d606ef03798343a199e15af0b2f42a80447054342c7c747c2cbd0aa0059646df21a500d9a0dae056b215a916ec2a1a3414887f0703865843a4c667030a46820340c165634040596436f234980d2410a3306f19ff087aa1228bdf418550aa0083f02120428d0d248d2606db0163118bc64ca11de0478023c8659c0b2a859642c2024180b1219824c7499e9834b10a08ce72428d33c28695438d01a5821408b1f0e2904240851a1a491a4e8695469301a500d2c0d5e06ef036781b4c06ac0368037e82160105d0577060ec3f0c3ffc23940720039501cb80e620e6603810669d335219c142c486584396c18510c2a8fff02cb21b791b7c86e0469301a501a5e06e206fb8357c1bfe06f10627a18a031e207254ccf81cb517dc0579053f199d87ff82c7c39643ffc0b2a8dbe434a0357c32c2072d42c48227c483c61d85fdc5fbd19748cbe463f819100d1a0d17061fa18e8306c100108dc99824573815f01c4e074507db83ed90c08169d0b5282fb8182e88ee4345228ec116c66021ffe197c1caf0c7f0334813c912ac102232ce07e008e521090214687de03492349d0d2a8d26034a01a581abc0dde06cf036980d5806d006fd041743ed4190434741b790dc08d26069781a480d4443da0af260ee0ffc0ffe07ff86229107e046904670652c0f8a0fef43992428d0d248695469301a580dbc06ac02caa23ed0b201f9a165e861547ff03ffc0aa0193445ef017c0168c062103fca399d109c10a34349234980d9806d606db01b78150c0596456b858c8200a20dc1ffc18d044270428d0d248d27434aa34980d28069606af01ac81aee06de0375037781b3c0da606dd01ab00da00dfa08580645c0f1a8f0e0836859587ff064480f508f46082e87a687ff063a80fec0e2f03a681de81efe07c007ed03d991f7488fb42e88121008dc8ffe0433059800f3c89b70254028e809748cba463f832980cc00cc704772134109808987021896328597a177818be85e842f5216d8170e16b231c016560800846e42200221811ce074842ba05bb017dc15920c2a906d4288823d8188c0c4731b30a7f0b430b2f42a801649155e05e942f4216d4177c84a6099b040147ff03ffc0e400e46039401ca40e54072e072fa1cc00e620e66038101c911c9e8e4e472ba174431248d260349035580d700410447da10480908189402caa36f90dc08866034a034bc0d7806f10c54a10f0a5243ffc130c07264266826dc09500a3a0392a12e9144c0937065d232ed18fe064106530331c198c106c44d3a10c4b10c3ffc0b201cb20dbc059542c68181015dc12260c2ca1514ba1c3ff81ffe184e450b838781cfe0ede03dc03df80f808f8607c781ca51e1c8f4643d72614830ee85d11eed18601eed05b802db05ea8597a2eec0bd48b6f099d08364bf88cba83ff0108809748cba463f83238198e06690687820d9134e84f242a3018082f04181015dc12260bc98615830b2858d22270ae64c19222d8bcbc10010a8a102217dc0a7e2e770ae702be03dd930783dee0c2a87fe07ff0154030748ff6431103fb921608ddf4378a41c00d280d2f06db81b800b2a910c0b2905d1053f171287ff860992d06399e0dbc8d2606ab05e5047dc4060683447e815be8abb4677a19e118fe0c86034503478182e85f422e704391f9f0ffe07ff85fcc0e400e46039401ca80e5c0e5f439801c080e488e4e472ba1744c0b4122847dc5f900c2a8fff0577059280e589800047da35590d5c8d26034c81b780dfc059542cb22c7c189e862802c401cb514fc5c8e1ffe048402c8016550dbc8dbf469301a580d5008d64b4f211442f2e1cb6080297e32f7d0c7f191d168b187f0400426e024dc09708956020425f0918fc8bb702da231fc342c1005091208fb46aba1a500d4c446a0800846e422001108110c0748473b229f80af20bee051302b1d09d08cf74323066885972185117ae05ec02f701e651fae8a26049b815e4139e94fa182f05460b43040045972255812ae44022f568ae70bca83ff821ea903c469301a480aea17b00fd30b2f42f4a17a9178c4656080284360208211442452235a1ffc1788438301db81ddc077a477b83b391dae97a042e88ee6881e234981aac08fb424205e510af80ee643bb22fb814fc5bfe21ea891722270c7e4b550185118fc8642463f832180d140d1e061fa18e830645df0bc3410e447dc5df887ac1a586e3c17a50bd485de05dd8313d0bc216b21ffc04391f8f1739481e234980d240d56047da5c300908177143c7217447ddc11b9165c975a42e882e780b98078443c801c240e720786078b83c3c1e2c85a1453f01a051a0c8c7f0643019e80ca816ed11dd0400459721ec11c4e074503e483efc0f128438030202e7c0b9a079c42d0a12a0147406824342219040c8c066a0322849202794100108dc91fa0b5601021088208860ae3058820ed1670182f17290c290614481e234980d240d56047da12102e1817024b86a29f810cc0438021c85c642e44870e073f03db80c32078643d122fb8b3c45c8117dc1e9a0c2896f70b87a1d280f9c06180b3c0f178597216780e320e9e03c723d9d0f529670030202fb860bc1e9917dc5bfe08721f860802857c048b81655086c0dbf420821a5808a206a811ad0d56047da10e43ed4100108dc96a50b7605bb411dc8440044305658200211b910be07094386a385d0c080a3a04db812a0b0741618b72419e919ec8c7f032081a341a2c5a7e0c744f0e1a4c1a4a17dc044a0acd061547ff8287c0a2007c80394a3c390a120a6f436424f2c365412b427945b151a4c06c806db01b781bbc16c7047da1ab10d5c8696034c8371c0dfc11a22c41091602c8169486ab01b881bee08fb48d1024580b20162046efa1bc50d280d2f06db836580dc05a521aac86ac469301a580d6a069506e38468897941488122e5a5218fc9605463f831d80d14183223e416072d1f0ca6432b231fc0c8c068a068f85a2c8b9c5a4c200c31f92c0a8c7f063b02f9c0d1418360d900db6036f05208537c1a481aac0410443b08fb8200259c008109605463b02f9c306c100117dc16700306a31d82c0a10221f9e843921eb0aaf0bd304004597229dc1ebc8ac64302033d92398305e08009670060ba18100f5a07b20b02847c8b31410010d148d17463f8191018fc06702cc50400465d232fd18fe0646063f019c42c0e10220a12507a08028438043711178477811e42bfe89f702828283c0a12087e2c950c86032a08ee87ff015f07dd42cbd0c2a855002c92188018dc440e18fe329a08008ffe07ff81c801c8c0728039501cb81cbe873003810393d1c9c872442be01cb51cae8a7e05f7017440c0811f2060ba581c8bbc3ff81e5c879e47b32289809b80937051d012a009708cba465da31fc0c820cc706630269d2130265e165e861542f5217a50bc40bc7232d0b2e430a217600fd48f674797a3cf917dc060402540137014740c17484284d08a990cbb863f819040d1a0d1622e7042202a2854c863f2190918fe0c860345034788b9c3ffc293a857c057d018f82bf0887e1ccf04014597a3ffc0aa014a3443f01c801c8c072803950395d0e5c0730073301cb514fc15b70a50a34980d240d3b035f01b080d8a06ce06cf81b480dea0df7038002a7c2ba28bc702ac2107810f4854942920172031cc10050c2a8c4f451b016280b288dbf4370a1a580d3206a806cb811a914de844e044f01041138e15bd020f05588200a17940bc405254607820ec27d410050c2a8fff059302c7c2af686e246e32371d0dc886e5469301a500d2c0d2f034c835380d6406b506bb81b201bbc0d86036301bd80d740dfa06bf01a6008d48c4f4447011380902089e0892a10411c9c89c705f701400155e561e0a880c0605c32305d1a1c8c7f0d150b2f47ff817a50bd08b9702da81778129c157c0392249944bdc12d8a5fc2cbd0c2a8fff0a72855740e4885d10281055891a4c0df70627a28d82aa00a6f436521a580d50046a4557817a50bd085b50a98a2de82d6435380d90046a424085540892c2cbd0c2a91a202f5217a50bc405ac45dd016e8189e897f46fba349835ac1005165e861547ff81c910ba205020a91854b0189e953942f1016b1177405ea42db0317d1bfc8dff469301a500d240d4f2a4b0b2f42f4a17a10b6a05ac45bd054c4a7ac190466343ffc111c089e072722fb8a81c10051bee8dfa469301a581a9c069502352113820841005165e861547ff81540081214f94693035380d640d770375011a9111c089e072722fb8155e05e942f4216d40b5884a605bd021dc2a060c4f45df237ed099a8d2f06bb098687ff818a00bbc07254513024dc255604e948b9a4730667c1af80d8406c50a78811a91a9e869406af89078597a2278138e0aaf02f4a17a10b6a05ac42e30171009f408770a4b0401430aa3ffc1bbc8ddf437821bc51a4c0694034b034bc0d2406b8035f01b080d8a06f506fb835980d7806a806b703658189e846a451b02238089c089e0892a10411c9c89c705f701400294e072442e8821dc08028b2f47ff826180a4a84ee041d813e917fe0c0f460ba16880d148d164253031fc0c8204cd03328333c0e4a89c6051304e888d1025f925e449921ffe1cb21ffe087e0e590d4e036f011a9090416521ffc0fff043f0e5f88ba017a9233e17a620f608fb49e1221f929120401469fa1a851a4c0696034901aa00820844e08db083a080308ef0244947e8597a18550bd494390bd3061542a801655282c16520ffc1260430aa154028b6863e081e24f090af80d260a05147286978d96848b810e410fc86a04351235190d280d2f034c836dc0dc006f228bf0d4f435421a500d2c0db706df81bc0218416520aa006a04a0286a287ff03fb820ce04014597a18550d2406e206fb8404c10fc86a04350a1a891a8c8694034b034bc0d3206c4035401b681b2c06f20235211b1285e05ea42f4a10d8122c04104537a11400c5c0c4f451ba1784177616b20c2a848c0637029bd0c5c313e22e80401457da11449d1c313d0bbc317e0d0816860800866e4338a31fc0c8c0c7e065f81021084404a9097507fe07ff04ffd11de141727e10d3f49e213cd82449415862f110c830aa154020788d260371037dc202613c242be049852800862208582377d0de29070034a034bc1b6e06e002c6059488d1125f884b84fa820d013f2483393f982be08a783ff037dc202613f4093907e68858049c89e0c1ff81ffc0fee07f7a40f11a4c0df7080993ce83ff03ff820fa101309f183fb8279c3fbe0ffc13d007fb041ec11f6887e469fa1a851a4c06960352835b824ec840143ff01f99107412a2117d06ae11f7063e0858021f91a7e86a1469301a580dc40d6e26730c5e0b29046d42410596887a1013863b0c3f8914846c831f04688248211e702f5217a520788d2606fb9189830aa113808da857c09d6817a523288c6e05930313d146c4752165e861548b4a2c9823a88a360627a2c7c18dc13a123710436082105e942da85e88200a2cbd0c2a8ffe02a804ce517ac0bdf02f881c780ea80f8e05a3018840ff2934045cb84d8008209385447784e2008d4845126870454045d8498c3db418510aa008fb4227011b508d4857c022a022f90a8207ec420a229f8126c04bc02508251809f0879a43d6214b8144c050005f70241d2460858403008301825560c3f463b017700c1a862a468b21904348c4d2011f6847e09ab01ed924c69354022a01fb10af811b208bc04b209f504fe03020498d08a808b60923841150f588ca645f7031fc0d14305e0aa008ef045d011b10af8058c02ca216407e7c10050aa0097e44bfa17a9177c84a1248511a204bf240ec4bfc1001080287fe07ff03fe81ff6071c071d01d481d4c0efe03e201f140fac07f103f903fd81fde8f1f4975229fc14fc0fd6498301021082a130e03b2214240af8087e469fa1a851a4c0696034901aa00820845108db116a1b7f0b2e45030116024608c0602d0a1a092224341e165c86404643a19150c8206440323033e80cf20684055d81685180c2b7e1a7e86a1469301a580d2406e206b701005165e897e44bfa2598096405ac42520410820022cb90ffc12bd03b22281825988b9e02e6016850d028d064342231fc190c0646064f019500c8a12d108552123808108421022c08c68200222b8091a08c642108408820022cb923e4054c42108102118fc86424322a31fc190c06460345034780d0846720ffc050903f3210e424e48454093181ed12482845e095610f5830083018187e85a1468f232186834419c95142cb90d1a8d1e463f832180d0a0d0602d0a2edc2da41005165e8550034901af80d840d9f036901b880820887e454f811380d4086a1434a01a581a6c0d5f0354035b808da928704bda4a0916de05c40b590b2f425e0171808288b6e0b590b2f44bda2dbc128c05ac44e382e1c0b8a04f842ac214b8164c241e0802924104bf220f845f421f908028d3f4350a34980d2c069206ab01aa011f6846a4227021bc208412c80960149609fc0604246107fe021c87e6883381005165e86920371021f90d4086a1434a01a580d4806a806b7011b108d4897f44bf215f0104e04104453a259c128e16b2116e102220788d2606ab023ed113c48aa10761042245e84014597a117820788d26034901b880820887e4350a1a581adc097f44bf2129012cc16b2244c2b9a20ce0d56090ba23ed089c046a443f21aa10d2c1a86165c8cfa48fd21904173c05cc034105a183ff0486d137e04e11e3f07fe07ff81cc909c01c92080286920208212c88bdc47e823e40ae6454ba22b814fc48220c2a85e946370164920ce1b72165c861447ff847c80a9a91fa057322b7d08b405ed055da211d19de8c7f0c91067c467d231fc0c82068a0347045cd18ec1832165c86144337219c118fe0644034081a341a2e11734617119b830aa17a90bd28c6e02c92420c0db88dbb4627a34980d32062e03640363c14de84d80a4b046823a90c1743220d17843f234fd0d408d26034a035581abe090711f706411a2d05f60b43087e4200a34fd0d4286a2469301a581a5e06a506ab01aa00dc008fb42cb212082234235a130c133610fc861542a8034fd0d4086a2469301a501a5e0d56036e037581b2c08fb42c92188018dc063802f4229bd0a322efa0dbc90a411f70b2f45d3017502d642cbd2268185622f025ee22e68c76030621835180c0be60b430c4f45dd05ac830aa21f90d448d2f06cb01b800b28858a04830313d18de29be165e86154284845e90b74103b02d6225f90bc20d6e4627a1a580c5a0dbf0b29117812fd050904bfa44646b741a2918fe0c7e08111127165f0b2e430a245b4187e8bd702f60c17831d01804306445a443f41a5835441005165e861542a8034fd0d4086a14351234980d280696069781a941aac06b8035f037dc1acc06bc0360037581bce06a806cb01b8011f685944483012080b140a6f42352313d18de05240523017a1130c08be4272016d4081205ac45df22fe8174c04cd44eb84a682e602e782d0c31580b702efa22501042225c05ac45c7017840c228c56189f0b2f430aa16e017740611431a0c4f841d046a85d3817482d6411a0090229be2108198a0802883a045f210410d4c86941a4f05b905b705ea841d08be834b01a8443f423ed082086ac434b06958882059583208191019f40679055d8570863f866282be058c83712371d1a4c0696036f042802ca410882044408c370417a10bd285b5177d040842d0a19150c8c1a121bbc86f2469301a640d240d460851887e883d88fb86930df782120428d0d248d27434aa34980d2806960364036d80d3c06ed06fd02cbd0c2a859442caa15f008d210d60627a42810c5a0c5e02f5217a114de8b87052385e6830aa15400c40058c44778241814de852410f70b2f430aa17a90bd08b8705df831bc0bc805ac4537a3cd90ba842b2165e861542a8016310c40062d02f5217a1170e42de136c269a095810221aac06ec047da10e02f3411b90f840fde11dd0b2f430aa17640bb417a2212489b70f0d046e43ff01f100fe223ba0b1041ce0b12165a1a4c355a0802842404270410830aa1ab01bf441420b2c85ea42f4a18b418dc313e177e41c60de4869906a3087e831c0a6f824e04c884fb81414141e050903d6a1e890f0c860405f70174409500c174268a1a2918fe331e0df8869406dd0245c2c941855189e887e48128df788338d568356037e8839c10210c8c19160c2a8d5606fb823ed0b22313e176c17a21bbc8d2606ab0245c47dc11b91ffe0728039708ee83712349881e411b9165c9060047721fb81fcc1686165c87c103e305a18597a41610a9285e202e285e982a802a7c209c061542ca21561178e04390627a162847dc1855163e05900627a23ed146c058a02cb2233c483c11b91f1c0fe711dd046e47bb81f88477411b91edc07ce11dd0d3f10fd04014597a1a480dc4102e02082129010fc85ac46a322e3c0d3206f20bd3083b080304014597a12c812cc041042d621a610d321b961a4c34fe1b2c8d2f0351087e8200211b90ffc07c403ea81fc4081088ee43212321832a411b91ffc0f7f07ed08ee830aa1ff81ffc100807f703fbd0ff207c007ed831dc18f4313e0c2a87fe031e031ec0c7c0ffb03e281fc81fec313e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 15161 19256 == pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 15161 19256 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {f : Nat → Bool} (m : CertH5.Model f) (extraU0 : Valid f (neg 56)) (extraU1 : Valid f (neg 48)) (extraU2 : Valid f (pos 38)) (extraU3 : Valid f (neg 8)) :
    Replay.Claims f s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.pinC 0 0 (by decide)), (m.pinC 0 1 (by decide))⟩, ⟨(m.upC 0 0 [2, 4] (by decide)), ⟨(m.upC 0 0 [2, 16] (by decide)), (m.upC 0 0 [2, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 0 [4, 8] (by decide)), (m.upC 0 0 [4, 16] (by decide))⟩, ⟨(m.upC 0 0 [4, 32] (by decide)), ⟨(m.upC 0 0 [8, 16] (by decide)), (m.upC 0 0 [8, 32] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 0 1 [1, 2] (by decide))⟩, ⟨(m.upC 0 1 [1, 8] (by decide)), ⟨(m.upC 0 1 [1, 32] (by decide)), (m.upC 0 1 [2, 8] (by decide))⟩⟩⟩, ⟨⟨(m.upC 0 1 [2, 16] (by decide)), (m.upC 0 1 [2, 32] (by decide))⟩, ⟨(m.upC 0 1 [4, 16] (by decide)), ⟨(m.upC 0 1 [4, 32] (by decide)), (m.upC 0 1 [16, 32] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)), (m.upC 1 1 [0, 3, 9] (by decide))⟩, ⟨(m.upC 1 1 [0, 3, 17] (by decide)), ⟨(m.upC 1 1 [0, 3, 33] (by decide)), (m.upC 1 1 [0, 9, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)), (m.sepC 2 (by decide))⟩, ⟨(m.upC 2 0 [3, 0, 18] (by decide)), ⟨(m.upC 2 0 [0, 6, 10] (by decide)), (m.upC 2 0 [0, 6, 34] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 2 0 [0, 10, 18] (by decide)), (m.upC 2 0 [0, 10, 34] (by decide))⟩, ⟨(m.upC 2 0 [0, 18, 34] (by decide)), ⟨(m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)), (m.upC 2 1 [3, 0, 6] (by decide))⟩⟩⟩, ⟨⟨(m.upC 2 1 [3, 0, 34] (by decide)), ⟨(m.upC 2 1 [0, 6, 10] (by decide)), (m.upC 2 1 [0, 6, 18] (by decide))⟩⟩, ⟨(m.upC 2 1 [0, 6, 34] (by decide)), ⟨(m.upC 2 1 [0, 10, 18] (by decide)), (m.sepC 3 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 3 0 [2, 11, 19] (by decide)), (m.upC 3 0 [2, 11, 35] (by decide))⟩, ⟨(m.upC 3 0 [2, 19, 35] (by decide)), ⟨(m.upC 3 0 [11, 19, 35] (by decide)), (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))⟩⟩⟩, ⟨⟨(m.upC 3 1 [2, 7, 11] (by decide)), (m.upC 3 1 [2, 7, 19] (by decide))⟩, ⟨(m.upC 3 1 [2, 11, 19] (by decide)), ⟨(m.upC 3 1 [1, 7, 11] (by decide)), (m.upC 3 1 [1, 7, 19] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 3 1 [1, 11, 19] (by decide)), (m.upC 3 1 [7, 11, 19] (by decide))⟩, ⟨(m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)), ⟨(m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)), (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 3 1 [2, 7, 11, 19, 35] (by decide)), (m.sepC 4 (by decide))⟩, ⟨(m.upC 4 0 [5, 0, 12] (by decide)), ⟨(m.upC 4 0 [6, 0, 12] (by decide)), (m.upC 4 0 [0, 12, 20] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 4 1 [6, 0, 12] (by decide)), (m.upC 5 0 [13, 21, 37] (by decide))⟩, ⟨(m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)), ⟨(m.sepC 6 (by decide)), (m.upC 6 0 [2, 14, 22] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 6 0 [7, 4, 2, 14, 38] (by decide)), (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 2, 14] (by decide)), ⟨(m.upC 6 1 [7, 2, 22] (by decide)), (m.upC 6 1 [7, 2, 38] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 6 1 [7, 14, 22] (by decide)), (m.upC 6 1 [7, 14, 38] (by decide))⟩, ⟨(m.upC 6 1 [7, 22, 38] (by decide)), ⟨(m.upC 6 1 [2, 14, 38] (by decide)), (m.upC 6 1 [2, 22, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 6 1 [14, 22, 38] (by decide)), ⟨(m.lowC 6 1 [7, 4, 2, 14, 22] (by decide)), (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))⟩⟩, ⟨(m.upC 7 1 [6, 3, 23] (by decide)), ⟨(m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)), (m.sepC 8 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 8 0 [9, 12, 0] (by decide)), (m.upC 8 0 [10, 12, 0] (by decide))⟩, ⟨(m.upC 8 0 [12, 0, 24] (by decide)), ⟨(m.upC 8 0 [12, 0, 40] (by decide)), (m.upC 8 1 [9, 12, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 8 1 [10, 12, 0] (by decide)), (m.upC 8 1 [12, 0, 24] (by decide))⟩, ⟨(m.upC 8 1 [12, 0, 40] (by decide)), ⟨(m.sepC 9 (by decide)), (m.upC 9 0 [11, 13, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 9 0 [11, 13, 41] (by decide)), (m.upC 9 0 [11, 25, 41] (by decide))⟩, ⟨(m.upC 9 0 [13, 25, 41] (by decide)), ⟨(m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)), (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 9 0 [8, 11, 1, 25, 41] (by decide)), (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 13, 1] (by decide)), ⟨(m.upC 9 1 [11, 13, 25] (by decide)), (m.upC 9 1 [11, 13, 41] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 9 1 [11, 1, 25] (by decide)), (m.upC 9 1 [11, 1, 41] (by decide))⟩, ⟨(m.upC 9 1 [11, 25, 41] (by decide)), ⟨(m.upC 9 1 [13, 1, 41] (by decide)), (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 10 (by decide)), (m.upC 10 0 [11, 14, 2] (by decide))⟩, ⟨(m.upC 10 0 [11, 14, 26] (by decide)), ⟨(m.upC 10 0 [11, 14, 42] (by decide)), (m.upC 10 0 [11, 2, 26] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 10 0 [11, 2, 42] (by decide)), (m.upC 10 0 [11, 26, 42] (by decide))⟩, ⟨(m.upC 10 0 [14, 2, 42] (by decide)), ⟨(m.upC 10 0 [14, 26, 42] (by decide)), (m.upC 10 0 [2, 26, 42] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)), ⟨(m.upC 10 1 [11, 14, 2] (by decide)), (m.upC 10 1 [11, 14, 26] (by decide))⟩⟩, ⟨(m.upC 10 1 [11, 2, 26] (by decide)), ⟨(m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)), (m.sepC 11 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 11 0 [10, 9, 3] (by decide)), (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))⟩, ⟨(m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)), ⟨(m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.upC 11 1 [10, 9, 43] (by decide)), (m.upC 11 1 [10, 3, 43] (by decide))⟩, ⟨(m.upC 11 1 [10, 27, 43] (by decide)), ⟨(m.upC 11 1 [9, 3, 27] (by decide)), (m.upC 11 1 [9, 3, 43] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 11 1 [9, 27, 43] (by decide)), (m.upC 11 1 [3, 27, 43] (by decide))⟩, ⟨(m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)), ⟨(m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)), (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)), (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))⟩, ⟨(m.pinC 12 0 (by decide)), ⟨(m.upC 12 0 [13, 4] (by decide)), (m.upC 12 0 [13, 28] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 12 0 [13, 44] (by decide)), (m.upC 12 0 [14, 4] (by decide))⟩, ⟨(m.upC 12 0 [14, 28] (by decide)), ⟨(m.upC 12 0 [8, 28] (by decide)), (m.upC 12 0 [8, 44] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 0 [4, 28] (by decide)), (m.upC 12 0 [4, 44] (by decide))⟩, ⟨(m.upC 12 0 [28, 44] (by decide)), ⟨(m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)), (m.upC 12 1 [13, 14] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 12 1 [13, 8] (by decide)), (m.upC 12 1 [13, 28] (by decide))⟩, ⟨(m.upC 12 1 [14, 8] (by decide)), ⟨(m.upC 12 1 [14, 28] (by decide)), (m.upC 12 1 [8, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 12 1 [8, 44] (by decide)), ⟨(m.upC 12 1 [28, 44] (by decide)), (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))⟩⟩, ⟨(m.sepC 13 (by decide)), ⟨(m.upC 13 0 [12, 9, 5] (by decide)), (m.upC 13 0 [12, 9, 45] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)), (m.upC 13 1 [12, 9, 29] (by decide))⟩, ⟨(m.upC 13 1 [12, 9, 45] (by decide)), ⟨(m.upC 13 1 [12, 29, 45] (by decide)), (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 14 (by decide)), (m.upC 14 0 [15, 12, 10] (by decide))⟩, ⟨(m.upC 14 0 [12, 10, 6] (by decide)), ⟨(m.upC 14 0 [12, 10, 30] (by decide)), (m.upC 14 0 [12, 6, 46] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)), (m.upC 14 1 [12, 10, 6] (by decide))⟩, ⟨(m.upC 14 1 [12, 10, 46] (by decide)), ⟨(m.upC 14 1 [12, 6, 30] (by decide)), (m.upC 14 1 [12, 6, 46] (by decide))⟩⟩⟩, ⟨⟨(m.upC 14 1 [12, 30, 46] (by decide)), (m.upC 15 0 [14, 11, 31] (by decide))⟩, ⟨(m.upC 15 0 [13, 11, 31] (by decide)), ⟨(m.upC 15 1 [14, 7, 31] (by decide)), (m.upC 15 1 [14, 31, 47] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 15 1 [13, 7, 31] (by decide)), (m.upC 15 1 [13, 31, 47] (by decide))⟩, ⟨(m.upC 15 1 [11, 7, 31] (by decide)), ⟨(m.upC 15 1 [11, 31, 47] (by decide)), (m.upC 15 1 [7, 31, 47] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 16 (by decide)), (m.upC 16 0 [17, 0, 48] (by decide))⟩, ⟨(m.upC 16 0 [18, 0, 48] (by decide)), ⟨(m.upC 16 0 [20, 0, 48] (by decide)), (m.upC 16 1 [17, 0, 48] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 16 1 [18, 0, 48] (by decide)), (m.upC 16 1 [20, 0, 48] (by decide))⟩, ⟨(m.upC 16 1 [24, 0, 48] (by decide)), ⟨(m.sepC 17 (by decide)), (m.upC 17 0 [19, 21, 25] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 0 [19, 21, 49] (by decide)), ⟨(m.upC 17 0 [19, 25, 49] (by decide)), (m.upC 17 0 [21, 25, 49] (by decide))⟩⟩, ⟨(m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)), ⟨(m.lowC 17 0 [16, 19, 25, 1, 49] (by decide)), (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 17 1 [19, 21, 25] (by decide)), (m.upC 17 1 [19, 21, 1] (by decide))⟩, ⟨(m.upC 17 1 [19, 21, 49] (by decide)), ⟨(m.upC 17 1 [19, 25, 1] (by decide)), (m.upC 17 1 [19, 25, 49] (by decide))⟩⟩⟩, ⟨⟨(m.upC 17 1 [19, 1, 49] (by decide)), (m.upC 17 1 [25, 1, 49] (by decide))⟩, ⟨(m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)), ⟨(m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)), (m.sepC 18 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 18 0 [19, 22, 26] (by decide)), (m.upC 18 0 [19, 22, 2] (by decide))⟩, ⟨(m.upC 18 0 [19, 22, 50] (by decide)), ⟨(m.upC 18 0 [19, 26, 2] (by decide)), (m.upC 18 0 [19, 26, 50] (by decide))⟩⟩⟩, ⟨⟨(m.upC 18 0 [19, 2, 50] (by decide)), (m.upC 18 0 [22, 26, 2] (by decide))⟩, ⟨(m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)), ⟨(m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)), (m.upC 18 1 [19, 22, 26] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 18 1 [19, 22, 2] (by decide)), (m.upC 18 1 [19, 22, 50] (by decide))⟩, ⟨(m.upC 18 1 [19, 26, 2] (by decide)), ⟨(m.upC 18 1 [19, 26, 50] (by decide)), (m.upC 18 1 [19, 2, 50] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)), (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))⟩, ⟨(m.sepC 19 (by decide)), ⟨(m.upC 19 0 [18, 17, 23] (by decide)), (m.upC 19 0 [18, 17, 3] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)), (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))⟩, ⟨(m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)), ⟨(m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)), (m.upC 19 1 [18, 17, 3] (by decide))⟩⟩⟩, ⟨⟨(m.upC 19 1 [18, 17, 51] (by decide)), ⟨(m.upC 19 1 [18, 3, 51] (by decide)), (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))⟩⟩, ⟨(m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)), ⟨(m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)), (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)), (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))⟩, ⟨(m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)), ⟨(m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)), (m.sepC 21 (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 0 [20, 17, 5] (by decide)), (m.upC 21 0 [20, 17, 53] (by decide))⟩, ⟨(m.upC 21 0 [17, 29, 5] (by decide)), ⟨(m.upC 21 0 [17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)), (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))⟩, ⟨(m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)), ⟨(m.lowC 21 0 [20, 17, 29, 5, 53] (by decide)), (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩, ⟨⟨(m.upC 21 1 [17, 29, 53] (by decide)), (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))⟩, ⟨(m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)), ⟨(m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)), (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)), (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)), ⟨(m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)), (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 22 0 [20, 18, 30, 6, 54] (by decide)), (m.upC 22 1 [20, 18, 6] (by decide))⟩, ⟨(m.upC 22 1 [20, 6, 54] (by decide)), ⟨(m.upC 22 1 [18, 30, 6] (by decide)), (m.upC 22 1 [18, 6, 54] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 22 1 [30, 6, 54] (by decide)), (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))⟩, ⟨(m.sepC 23 (by decide)), ⟨(m.upC 23 0 [22, 21, 31] (by decide)), (m.upC 23 0 [22, 19, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 23 0 [21, 19, 31] (by decide)), ⟨(m.upC 23 1 [22, 31, 7] (by decide)), (m.upC 23 1 [22, 31, 55] (by decide))⟩⟩, ⟨(m.upC 23 1 [21, 31, 7] (by decide)), ⟨(m.upC 23 1 [21, 31, 55] (by decide)), (m.upC 23 1 [19, 31, 7] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 23 1 [19, 31, 55] (by decide)), (m.upC 23 1 [31, 7, 55] (by decide))⟩, ⟨(m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)), ⟨(m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)), (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)), (m.sepC 25 (by decide))⟩, ⟨(m.upC 25 0 [17, 9, 57] (by decide)), ⟨(m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)), (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.upC 25 1 [24, 17, 9] (by decide)), ⟨(m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)), (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)), (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))⟩, ⟨(m.sepC 26 (by decide)), ⟨(m.upC 26 0 [18, 10, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)), ⟨(m.upC 26 1 [24, 30, 18] (by decide)), (m.upC 26 1 [24, 30, 10] (by decide))⟩⟩⟩, ⟨⟨(m.upC 26 1 [24, 30, 58] (by decide)), (m.upC 26 1 [24, 18, 10] (by decide))⟩, ⟨(m.upC 26 1 [30, 18, 10] (by decide)), ⟨(m.upC 26 1 [30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)), (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))⟩, ⟨(m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)), ⟨(m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)), (m.sepC 27 (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 0 [26, 25, 31] (by decide)), ⟨(m.upC 27 0 [26, 31, 19] (by decide)), (m.upC 27 0 [26, 31, 11] (by decide))⟩⟩, ⟨(m.upC 27 0 [26, 31, 59] (by decide)), ⟨(m.upC 27 0 [25, 31, 19] (by decide)), (m.upC 27 0 [25, 31, 11] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 27 0 [25, 31, 59] (by decide)), (m.upC 27 0 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 0 [31, 19, 59] (by decide)), ⟨(m.upC 27 0 [31, 11, 59] (by decide)), (m.upC 27 1 [26, 25, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 27 1 [26, 31, 19] (by decide)), (m.upC 27 1 [26, 31, 11] (by decide))⟩, ⟨(m.upC 27 1 [26, 31, 59] (by decide)), ⟨(m.upC 27 1 [25, 31, 19] (by decide)), (m.upC 27 1 [25, 31, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 27 1 [25, 31, 59] (by decide)), (m.upC 27 1 [31, 19, 11] (by decide))⟩, ⟨(m.upC 27 1 [31, 19, 59] (by decide)), ⟨(m.upC 27 1 [31, 11, 59] (by decide)), (m.sepC 28 (by decide))⟩⟩⟩, ⟨⟨(m.upC 28 0 [29, 12, 60] (by decide)), (m.upC 28 0 [30, 12, 60] (by decide))⟩, ⟨(m.upC 28 0 [24, 12, 60] (by decide)), ⟨(m.upC 28 0 [20, 12, 60] (by decide)), (m.upC 28 1 [29, 12, 60] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 28 1 [30, 12, 60] (by decide)), (m.upC 28 1 [20, 12, 60] (by decide))⟩, ⟨(m.sepC 29 (by decide)), ⟨(m.upC 29 0 [31, 25, 21] (by decide)), (m.upC 29 0 [31, 25, 13] (by decide))⟩⟩⟩, ⟨⟨(m.upC 29 0 [31, 25, 61] (by decide)), (m.upC 29 0 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 0 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 25, 21] (by decide)), (m.upC 29 1 [31, 25, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 29 1 [31, 25, 61] (by decide)), (m.upC 29 1 [31, 21, 13] (by decide))⟩, ⟨(m.upC 29 1 [31, 21, 61] (by decide)), ⟨(m.upC 29 1 [31, 13, 61] (by decide)), (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 30 (by decide)), ⟨(m.upC 30 0 [31, 26, 22] (by decide)), (m.upC 30 0 [31, 26, 14] (by decide))⟩⟩, ⟨(m.upC 30 0 [31, 26, 62] (by decide)), ⟨(m.upC 30 0 [31, 22, 14] (by decide)), (m.upC 30 0 [31, 22, 62] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 30 0 [31, 14, 62] (by decide)), (m.upC 30 1 [31, 26, 22] (by decide))⟩, ⟨(m.upC 30 1 [31, 26, 14] (by decide)), ⟨(m.upC 30 1 [31, 26, 62] (by decide)), (m.upC 30 1 [31, 22, 14] (by decide))⟩⟩⟩, ⟨⟨(m.upC 30 1 [31, 22, 62] (by decide)), (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))⟩, ⟨(m.upC 31 0 [30, 29] (by decide)), ⟨(m.upC 31 0 [30, 15] (by decide)), (m.upC 31 0 [30, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 31 0 [29, 23] (by decide)), (m.upC 31 0 [29, 15] (by decide))⟩, ⟨(m.upC 31 0 [29, 63] (by decide)), ⟨(m.upC 31 0 [23, 15] (by decide)), (m.upC 31 0 [23, 63] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 0 [15, 63] (by decide)), (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))⟩, ⟨(m.upC 31 1 [30, 29] (by decide)), ⟨(m.upC 31 1 [30, 27] (by decide)), (m.upC 31 1 [30, 23] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 31 1 [29, 27] (by decide)), (m.upC 31 1 [29, 23] (by decide))⟩, ⟨(m.upC 31 1 [29, 63] (by decide)), ⟨(m.upC 31 1 [27, 23] (by decide)), (m.upC 31 1 [27, 15] (by decide))⟩⟩⟩, ⟨⟨(m.upC 31 1 [27, 63] (by decide)), (m.upC 31 1 [23, 15] (by decide))⟩, ⟨(m.upC 31 1 [23, 63] (by decide)), ⟨(m.upC 31 1 [15, 63] (by decide)), (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 32 (by decide)), (m.upC 32 0 [33, 48, 0] (by decide))⟩, ⟨(m.upC 32 0 [34, 48, 0] (by decide)), ⟨(m.upC 32 0 [36, 48, 0] (by decide)), (m.upC 32 0 [40, 48, 0] (by decide))⟩⟩⟩, ⟨⟨(m.upC 32 1 [33, 48, 0] (by decide)), ⟨(m.upC 32 1 [34, 48, 0] (by decide)), (m.upC 32 1 [36, 48, 0] (by decide))⟩⟩, ⟨(m.upC 32 1 [40, 48, 0] (by decide)), ⟨(m.upC 33 0 [35, 37, 41] (by decide)), (m.upC 33 0 [35, 37, 49] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)), (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))⟩, ⟨(m.lowC 33 1 [32, 35, 37, 41, 1] (by decide)), ⟨(m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)), (m.sepC 34 (by decide))⟩⟩⟩, ⟨⟨(m.upC 34 0 [35, 42, 50] (by decide)), (m.upC 34 0 [35, 42, 2] (by decide))⟩, ⟨(m.upC 34 0 [35, 50, 2] (by decide)), ⟨(m.lowC 34 0 [35, 32, 38, 50, 2] (by decide)), (m.upC 34 1 [38, 50, 2] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 34 1 [35, 32, 38, 42, 2] (by decide)), (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))⟩, ⟨(m.upC 35 0 [34, 51, 3] (by decide)), ⟨(m.upC 35 0 [33, 39, 3] (by decide)), (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)), (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))⟩, ⟨(m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)), ⟨(m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)), (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 37 (by decide)), (m.upC 37 0 [39, 33, 53] (by decide))⟩, ⟨(m.upC 37 0 [39, 33, 5] (by decide)), ⟨(m.upC 37 0 [39, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)), (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))⟩, ⟨(m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)), ⟨(m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)), (m.upC 38 1 [46, 54, 6] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)), (m.sepC 39 (by decide))⟩, ⟨(m.lowC 39 0 [38, 35, 47, 55, 7] (by decide)), ⟨(m.upC 39 1 [38, 47, 55] (by decide)), (m.upC 39 1 [38, 47, 7] (by decide))⟩⟩⟩, ⟨⟨(m.upC 39 1 [38, 55, 7] (by decide)), ⟨(m.upC 39 1 [47, 55, 7] (by decide)), (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))⟩⟩, ⟨(m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)), ⟨(m.sepC 41 (by decide)), (m.upC 41 0 [40, 45, 57] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 41 0 [40, 45, 9] (by decide)), (m.upC 41 0 [40, 33, 57] (by decide))⟩, ⟨(m.upC 41 0 [40, 57, 9] (by decide)), ⟨(m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)), (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))⟩, ⟨(m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)), ⟨(m.upC 41 1 [43, 45, 33] (by decide)), (m.upC 41 1 [43, 45, 57] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 41 1 [43, 45, 9] (by decide)), (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))⟩, ⟨(m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)), ⟨(m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)), (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 41 1 [40, 45, 33, 57, 9] (by decide)), (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))⟩, ⟨(m.upC 42 0 [40, 34, 58] (by decide)), ⟨(m.upC 42 0 [34, 58, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)), (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))⟩, ⟨(m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)), ⟨(m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)), (m.sepC 43 (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 0 [42, 41, 35] (by decide)), (m.upC 43 0 [42, 41, 59] (by decide))⟩, ⟨(m.upC 43 0 [42, 41, 11] (by decide)), ⟨(m.upC 43 0 [42, 35, 59] (by decide)), (m.upC 43 0 [42, 35, 11] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 43 0 [42, 59, 11] (by decide)), (m.upC 43 0 [41, 35, 59] (by decide))⟩, ⟨(m.upC 43 0 [41, 59, 11] (by decide)), ⟨(m.upC 43 0 [35, 59, 11] (by decide)), (m.upC 43 1 [41, 47, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 43 1 [41, 47, 11] (by decide)), ⟨(m.upC 43 1 [47, 59, 11] (by decide)), (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))⟩⟩, ⟨(m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)), ⟨(m.sepC 44 (by decide)), (m.upC 44 0 [45, 60, 12] (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.upC 44 0 [46, 60, 12] (by decide)), (m.upC 44 0 [40, 60, 12] (by decide))⟩, ⟨(m.upC 44 0 [36, 60, 12] (by decide)), ⟨(m.upC 44 1 [45, 60, 12] (by decide)), (m.upC 44 1 [46, 60, 12] (by decide))⟩⟩⟩, ⟨⟨(m.sepC 45 (by decide)), (m.upC 45 0 [41, 37, 61] (by decide))⟩, ⟨(m.upC 45 0 [41, 37, 13] (by decide)), ⟨(m.upC 45 0 [37, 61, 13] (by decide)), (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 45 1 [47, 41, 61] (by decide)), (m.upC 45 1 [47, 41, 13] (by decide))⟩, ⟨(m.upC 45 1 [47, 61, 13] (by decide)), ⟨(m.upC 45 1 [41, 61, 13] (by decide)), (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)), (m.sepC 46 (by decide))⟩, ⟨(m.upC 46 0 [42, 62, 14] (by decide)), ⟨(m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)), (m.upC 46 1 [47, 38, 62] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 46 1 [47, 38, 14] (by decide)), (m.upC 46 1 [47, 62, 14] (by decide))⟩, ⟨(m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)), ⟨(m.upC 47 1 [46, 45, 43] (by decide)), (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)), (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))⟩, ⟨(m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)), ⟨(m.pinC 48 0 (by decide)), (m.pinC 48 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 0 [49, 50] (by decide)), (m.upC 48 0 [49, 52] (by decide))⟩, ⟨(m.upC 48 0 [49, 56] (by decide)), ⟨(m.upC 48 0 [49, 32] (by decide)), (m.upC 48 0 [50, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 0 [50, 56] (by decide)), ⟨(m.upC 48 0 [50, 32] (by decide)), (m.upC 48 0 [50, 16] (by decide))⟩⟩, ⟨(m.upC 48 0 [52, 32] (by decide)), ⟨(m.upC 48 0 [56, 32] (by decide)), (m.upC 48 0 [56, 16] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 48 0 [32, 16] (by decide)), (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩, ⟨(m.upC 48 1 [49, 50] (by decide)), ⟨(m.upC 48 1 [49, 56] (by decide)), (m.upC 48 1 [49, 32] (by decide))⟩⟩⟩, ⟨⟨(m.upC 48 1 [49, 16] (by decide)), (m.upC 48 1 [50, 56] (by decide))⟩, ⟨(m.upC 48 1 [50, 32] (by decide)), ⟨(m.upC 48 1 [50, 16] (by decide)), (m.upC 48 1 [52, 56] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 48 1 [52, 32] (by decide)), (m.upC 48 1 [52, 16] (by decide))⟩, ⟨(m.upC 48 1 [56, 32] (by decide)), ⟨(m.upC 48 1 [56, 16] (by decide)), (m.upC 48 1 [32, 16] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)), (m.sepC 49 (by decide))⟩, ⟨(m.upC 49 0 [48, 51, 53] (by decide)), ⟨(m.upC 49 0 [48, 51, 57] (by decide)), (m.upC 49 0 [48, 51, 33] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 49 0 [48, 53, 57] (by decide)), (m.upC 49 0 [48, 53, 17] (by decide))⟩, ⟨(m.upC 49 0 [48, 57, 33] (by decide)), ⟨(m.upC 49 0 [48, 57, 17] (by decide)), (m.upC 49 0 [48, 33, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)), (m.upC 49 1 [48, 51, 53] (by decide))⟩, ⟨(m.upC 49 1 [48, 51, 57] (by decide)), ⟨(m.upC 49 1 [48, 51, 33] (by decide)), (m.upC 49 1 [48, 51, 17] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 49 1 [48, 53, 57] (by decide)), (m.upC 49 1 [48, 53, 33] (by decide))⟩, ⟨(m.upC 49 1 [48, 53, 17] (by decide)), ⟨(m.upC 49 1 [48, 57, 33] (by decide)), (m.upC 49 1 [48, 57, 17] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)), ⟨(m.sepC 50 (by decide)), (m.upC 50 0 [51, 48, 58] (by decide))⟩⟩, ⟨(m.upC 50 0 [51, 48, 34] (by decide)), ⟨(m.upC 50 0 [51, 48, 18] (by decide)), (m.upC 50 0 [48, 54, 58] (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.upC 50 0 [48, 58, 34] (by decide)), (m.upC 50 0 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 0 [48, 34, 18] (by decide)), ⟨(m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)), (m.upC 50 1 [51, 48, 54] (by decide))⟩⟩⟩, ⟨⟨(m.upC 50 1 [51, 48, 58] (by decide)), (m.upC 50 1 [51, 48, 34] (by decide))⟩, ⟨(m.upC 50 1 [51, 48, 18] (by decide)), ⟨(m.upC 50 1 [48, 54, 58] (by decide)), (m.upC 50 1 [48, 54, 18] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 50 1 [48, 58, 34] (by decide)), (m.upC 50 1 [48, 58, 18] (by decide))⟩, ⟨(m.upC 50 1 [48, 34, 18] (by decide)), ⟨(m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)), (m.sepC 51 (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 0 [50, 59, 35] (by decide)), (m.upC 51 0 [50, 59, 19] (by decide))⟩, ⟨(m.upC 51 0 [50, 35, 19] (by decide)), ⟨(m.upC 51 0 [49, 59, 35] (by decide)), (m.upC 51 0 [49, 59, 19] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 51 0 [49, 35, 19] (by decide)), (m.upC 51 0 [59, 35, 19] (by decide))⟩, ⟨(m.upC 51 1 [50, 55, 59] (by decide)), ⟨(m.upC 51 1 [50, 55, 19] (by decide)), (m.upC 51 1 [49, 55, 59] (by decide))⟩⟩⟩, ⟨⟨(m.upC 51 1 [49, 55, 19] (by decide)), (m.upC 51 1 [55, 59, 19] (by decide))⟩, ⟨(m.lowC 51 1 [50, 49, 59, 35, 19] (by decide)), ⟨(m.sepC 52 (by decide)), (m.upC 52 0 [53, 48, 60] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 52 0 [48, 60, 20] (by decide)), (m.upC 52 1 [53, 48, 60] (by decide))⟩, ⟨(m.upC 52 1 [54, 48, 60] (by decide)), ⟨(m.sepC 53 (by decide)), (m.upC 53 0 [49, 37, 21] (by decide))⟩⟩⟩, ⟨⟨(m.upC 53 0 [61, 37, 21] (by decide)), ⟨(m.upC 53 1 [55, 49, 61] (by decide)), (m.upC 53 1 [55, 49, 21] (by decide))⟩⟩, ⟨(m.upC 53 1 [55, 61, 21] (by decide)), ⟨(m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)), (m.sepC 54 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)), (m.upC 54 1 [55, 50, 62] (by decide))⟩, ⟨(m.upC 54 1 [55, 50, 38] (by decide)), ⟨(m.upC 54 1 [55, 50, 22] (by decide)), (m.upC 54 1 [55, 62, 38] (by decide))⟩⟩⟩, ⟨⟨(m.upC 54 1 [55, 62, 22] (by decide)), (m.upC 54 1 [55, 38, 22] (by decide))⟩, ⟨(m.lowC 54 1 [52, 50, 62, 38, 22] (by decide)), ⟨(m.upC 55 1 [54, 53, 51] (by decide)), (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 55 1 [54, 53, 63, 39, 23] (by decide)), (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))⟩, ⟨(m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)), ⟨(m.sepC 56 (by decide)), (m.upC 56 0 [57, 60, 48] (by decide))⟩⟩⟩, ⟨⟨(m.upC 56 0 [58, 60, 48] (by decide)), (m.upC 56 0 [60, 48, 40] (by decide))⟩, ⟨(m.upC 56 0 [60, 48, 24] (by decide)), ⟨(m.upC 56 1 [57, 60, 48] (by decide)), (m.upC 56 1 [58, 60, 48] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 56 1 [60, 48, 40] (by decide)), (m.upC 56 1 [60, 48, 24] (by decide))⟩, ⟨(m.sepC 57 (by decide)), ⟨(m.upC 57 0 [59, 61, 49] (by decide)), (m.upC 57 0 [59, 61, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 0 [59, 61, 25] (by decide)), (m.upC 57 0 [59, 49, 41] (by decide))⟩, ⟨(m.upC 57 0 [59, 49, 25] (by decide)), ⟨(m.upC 57 0 [59, 41, 25] (by decide)), (m.upC 57 0 [61, 49, 25] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 57 0 [49, 41, 25] (by decide)), (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))⟩, ⟨(m.upC 57 1 [59, 61, 49] (by decide)), ⟨(m.upC 57 1 [59, 61, 25] (by decide)), (m.upC 57 1 [59, 49, 41] (by decide))⟩⟩⟩, ⟨⟨(m.upC 57 1 [61, 49, 25] (by decide)), ⟨(m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)), (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))⟩⟩, ⟨(m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)), ⟨(m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)), (m.sepC 58 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(m.upC 58 0 [59, 62, 50] (by decide)), (m.upC 58 0 [59, 62, 42] (by decide))⟩, ⟨(m.upC 58 0 [59, 62, 26] (by decide)), ⟨(m.upC 58 0 [59, 50, 42] (by decide)), (m.upC 58 0 [59, 50, 26] (by decide))⟩⟩⟩, ⟨⟨(m.upC 58 0 [59, 42, 26] (by decide)), (m.upC 58 0 [62, 42, 26] (by decide))⟩, ⟨(m.upC 58 1 [59, 50, 26] (by decide)), ⟨(m.upC 58 1 [62, 50, 26] (by decide)), (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)), (m.sepC 59 (by decide))⟩, ⟨(m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)), ⟨(m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)), (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))⟩, ⟨(m.upC 59 1 [58, 57, 43] (by decide)), ⟨(m.upC 59 1 [58, 51, 43] (by decide)), (m.upC 59 1 [58, 43, 27] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.upC 59 1 [51, 43, 27] (by decide)), (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))⟩, ⟨(m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)), ⟨(m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)), (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))⟩⟩⟩, ⟨⟨(m.pinC 60 0 (by decide)), (m.pinC 60 1 (by decide))⟩, ⟨(m.upC 60 0 [61, 62] (by decide)), ⟨(m.upC 60 0 [61, 56] (by decide)), (m.upC 60 0 [61, 52] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 60 0 [61, 44] (by decide)), (m.upC 60 0 [61, 28] (by decide))⟩, ⟨(m.upC 60 0 [62, 52] (by decide)), ⟨(m.upC 60 0 [62, 28] (by decide)), (m.upC 60 0 [56, 52] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 0 [56, 44] (by decide)), ⟨(m.upC 60 0 [56, 28] (by decide)), (m.upC 60 0 [52, 44] (by decide))⟩⟩, ⟨(m.upC 60 0 [52, 28] (by decide)), ⟨(m.upC 60 0 [44, 28] (by decide)), (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.upC 60 1 [61, 62] (by decide)), (m.upC 60 1 [61, 56] (by decide))⟩, ⟨(m.upC 60 1 [61, 52] (by decide)), ⟨(m.upC 60 1 [61, 28] (by decide)), (m.upC 60 1 [62, 28] (by decide))⟩⟩⟩, ⟨⟨(m.upC 60 1 [56, 44] (by decide)), (m.upC 60 1 [56, 28] (by decide))⟩, ⟨(m.upC 60 1 [52, 44] (by decide)), ⟨(m.upC 60 1 [52, 28] (by decide)), (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.sepC 61 (by decide)), (m.upC 61 0 [60, 57, 53] (by decide))⟩, ⟨(m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)), ⟨(m.upC 61 1 [60, 57, 53] (by decide)), (m.upC 61 1 [60, 57, 45] (by decide))⟩⟩⟩, ⟨⟨(m.upC 61 1 [60, 57, 29] (by decide)), (m.upC 61 1 [60, 53, 45] (by decide))⟩, ⟨(m.upC 61 1 [60, 53, 29] (by decide)), ⟨(m.upC 61 1 [60, 45, 29] (by decide)), (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.sepC 62 (by decide)), (m.upC 62 0 [63, 60, 58] (by decide))⟩, ⟨(m.upC 62 0 [63, 60, 54] (by decide)), ⟨(m.upC 62 0 [60, 58, 46] (by decide)), (m.upC 62 0 [60, 58, 30] (by decide))⟩⟩⟩, ⟨⟨(m.upC 62 1 [60, 58, 54] (by decide)), (m.upC 62 1 [60, 58, 46] (by decide))⟩, ⟨(m.upC 62 1 [60, 58, 30] (by decide)), ⟨(m.upC 62 1 [60, 54, 46] (by decide)), (m.upC 62 1 [60, 54, 30] (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.upC 62 1 [60, 46, 30] (by decide)), (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))⟩, ⟨(m.upC 63 0 [62, 59, 31] (by decide)), ⟨(m.upC 63 0 [61, 59, 31] (by decide)), (m.upC 63 1 [62, 55, 31] (by decide))⟩⟩⟩, ⟨⟨(m.upC 63 1 [62, 47, 31] (by decide)), ⟨(m.upC 63 1 [61, 55, 31] (by decide)), (m.upC 63 1 [61, 47, 31] (by decide))⟩⟩, ⟨(m.upC 63 1 [55, 47, 31] (by decide)), ⟨(m.bitC 0 0 0 (by decide)), (m.conC 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 0 0 1 (by decide)), (m.conC 1 (by decide))⟩, ⟨(m.bitC 0 0 2 (by decide)), ⟨(m.conC 2 (by decide)), (m.bitC 0 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.conC 3 (by decide)), (m.bitC 0 0 4 (by decide))⟩, ⟨(m.conC 4 (by decide)), ⟨(m.bitC 2 0 0 (by decide)), (m.bitC 2 0 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 3 0 0 (by decide)), (m.bitC 5 0 0 (by decide))⟩, ⟨(m.bitC 5 0 1 (by decide)), ⟨(m.bitC 6 0 0 (by decide)), (m.bitC 6 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 0 0 (by decide)), (m.bitC 9 0 1 (by decide))⟩, ⟨(m.bitC 10 0 1 (by decide)), ⟨(m.bitC 11 0 0 (by decide)), (m.bitC 11 0 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 11 0 2 (by decide)), (m.bitC 11 0 3 (by decide))⟩, ⟨(m.bitC 11 0 4 (by decide)), ⟨(m.bitC 12 0 0 (by decide)), (m.bitC 12 0 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 0 2 (by decide)), (m.bitC 12 0 3 (by decide))⟩, ⟨(m.bitC 12 0 4 (by decide)), ⟨(m.bitC 13 0 0 (by decide)), (m.bitC 13 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 14 0 0 (by decide)), (m.bitC 17 0 0 (by decide))⟩, ⟨(m.bitC 17 0 1 (by decide)), ⟨(m.bitC 17 0 4 (by decide)), (m.bitC 18 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 0 1 (by decide)), ⟨(m.bitC 19 0 0 (by decide)), (m.bitC 19 0 1 (by decide))⟩⟩, ⟨(m.bitC 19 0 2 (by decide)), ⟨(m.bitC 19 0 3 (by decide)), (m.bitC 19 0 4 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 20 0 0 (by decide)), (m.bitC 20 0 2 (by decide))⟩, ⟨(m.bitC 21 0 0 (by decide)), ⟨(m.bitC 21 0 1 (by decide)), (m.bitC 22 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 22 0 1 (by decide)), (m.bitC 24 0 0 (by decide))⟩, ⟨(m.bitC 24 0 2 (by decide)), ⟨(m.bitC 25 0 0 (by decide)), (m.bitC 25 0 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 25 0 4 (by decide)), (m.bitC 26 0 0 (by decide))⟩, ⟨(m.bitC 26 0 1 (by decide)), ⟨(m.bitC 31 0 2 (by decide)), (m.bitC 33 0 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 0 1 (by decide)), (m.bitC 34 0 0 (by decide))⟩, ⟨(m.bitC 35 0 0 (by decide)), ⟨(m.bitC 35 0 1 (by decide)), (m.bitC 35 0 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 35 0 3 (by decide)), (m.bitC 35 0 4 (by decide))⟩, ⟨(m.bitC 36 0 0 (by decide)), ⟨(m.bitC 36 0 2 (by decide)), (m.bitC 36 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 37 0 0 (by decide)), (m.bitC 37 0 1 (by decide))⟩, ⟨(m.bitC 39 0 0 (by decide)), ⟨(m.bitC 39 0 2 (by decide)), (m.bitC 40 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 40 0 2 (by decide)), (m.bitC 40 0 3 (by decide))⟩, ⟨(m.bitC 41 0 0 (by decide)), ⟨(m.bitC 41 0 1 (by decide)), (m.bitC 41 0 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 42 0 0 (by decide)), ⟨(m.bitC 42 0 1 (by decide)), (m.bitC 45 0 0 (by decide))⟩⟩, ⟨(m.bitC 45 0 1 (by decide)), ⟨(m.bitC 46 0 0 (by decide)), (m.bitC 46 0 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.bitC 46 0 2 (by decide)), (m.bitC 48 0 0 (by decide))⟩, ⟨(m.bitC 48 0 1 (by decide)), ⟨(m.bitC 48 0 2 (by decide)), (m.bitC 48 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 0 4 (by decide)), (m.bitC 49 0 0 (by decide))⟩, ⟨(m.bitC 49 0 1 (by decide)), ⟨(m.bitC 50 0 0 (by decide)), (m.bitC 54 0 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 57 0 0 (by decide)), (m.bitC 57 0 1 (by decide))⟩, ⟨(m.bitC 59 0 0 (by decide)), ⟨(m.bitC 59 0 1 (by decide)), (m.bitC 59 0 3 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 59 0 4 (by decide)), (m.bitC 60 0 0 (by decide))⟩, ⟨(m.bitC 60 0 1 (by decide)), ⟨(m.bitC 60 0 2 (by decide)), (m.bitC 60 0 4 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 61 0 0 (by decide)), (m.bitC 61 0 1 (by decide))⟩, ⟨(m.bitC 0 1 0 (by decide)), ⟨(m.conC 6 (by decide)), (m.bitC 0 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.conC 7 (by decide)), (m.bitC 0 1 2 (by decide))⟩, ⟨(m.conC 8 (by decide)), ⟨(m.bitC 0 1 3 (by decide)), (m.conC 9 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 0 1 4 (by decide)), (m.conC 10 (by decide))⟩, ⟨(m.bitC 1 1 0 (by decide)), ⟨(m.bitC 1 1 1 (by decide)), (m.bitC 3 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 3 1 1 (by decide)), ⟨(m.bitC 3 1 2 (by decide)), (m.bitC 6 1 0 (by decide))⟩⟩, ⟨(m.bitC 6 1 1 (by decide)), ⟨(m.bitC 6 1 4 (by decide)), (m.bitC 7 1 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 7 1 1 (by decide)), (m.bitC 7 1 2 (by decide))⟩, ⟨(m.bitC 7 1 3 (by decide)), ⟨(m.bitC 7 1 4 (by decide)), (m.bitC 9 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 9 1 1 (by decide)), (m.bitC 10 1 0 (by decide))⟩, ⟨(m.bitC 10 1 1 (by decide)), ⟨(m.bitC 11 1 0 (by decide)), (m.bitC 11 1 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 11 1 2 (by decide)), (m.bitC 11 1 3 (by decide))⟩, ⟨(m.bitC 11 1 4 (by decide)), ⟨(m.bitC 12 1 0 (by decide)), (m.bitC 12 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 12 1 2 (by decide)), (m.bitC 12 1 3 (by decide))⟩, ⟨(m.bitC 12 1 4 (by decide)), ⟨(m.bitC 13 1 0 (by decide)), (m.bitC 13 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 13 1 2 (by decide)), (m.bitC 13 1 3 (by decide))⟩, ⟨(m.bitC 17 1 0 (by decide)), ⟨(m.bitC 17 1 1 (by decide)), (m.bitC 18 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 18 1 1 (by decide)), (m.bitC 19 1 0 (by decide))⟩, ⟨(m.bitC 19 1 1 (by decide)), ⟨(m.bitC 19 1 2 (by decide)), (m.bitC 19 1 3 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 20 1 0 (by decide)), (m.bitC 20 1 1 (by decide))⟩, ⟨(m.bitC 20 1 2 (by decide)), ⟨(m.bitC 20 1 3 (by decide)), (m.bitC 21 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 21 1 1 (by decide)), ⟨(m.bitC 21 1 3 (by decide)), (m.bitC 22 1 0 (by decide))⟩⟩, ⟨(m.bitC 24 1 0 (by decide)), ⟨(m.bitC 24 1 3 (by decide)), (m.bitC 25 1 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.bitC 25 1 1 (by decide)), (m.bitC 25 1 2 (by decide))⟩, ⟨(m.bitC 26 1 0 (by decide)), ⟨(m.bitC 26 1 1 (by decide)), (m.bitC 29 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 29 1 1 (by decide)), (m.bitC 30 1 0 (by decide))⟩, ⟨(m.bitC 30 1 1 (by decide)), ⟨(m.bitC 30 1 2 (by decide)), (m.bitC 30 1 4 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 31 1 0 (by decide)), (m.bitC 31 1 1 (by decide))⟩, ⟨(m.bitC 31 1 2 (by decide)), ⟨(m.bitC 31 1 3 (by decide)), (m.bitC 31 1 4 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 33 1 0 (by decide)), (m.bitC 33 1 1 (by decide))⟩, ⟨(m.bitC 34 1 0 (by decide)), ⟨(m.bitC 34 1 1 (by decide)), (m.bitC 36 1 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 36 1 2 (by decide)), (m.bitC 36 1 3 (by decide))⟩, ⟨(m.bitC 38 1 0 (by decide)), ⟨(m.bitC 38 1 1 (by decide)), (m.bitC 40 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 40 1 2 (by decide)), (m.bitC 40 1 3 (by decide))⟩, ⟨(m.bitC 41 1 0 (by decide)), ⟨(m.bitC 41 1 1 (by decide)), (m.bitC 41 1 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 43 1 0 (by decide)), (m.bitC 43 1 1 (by decide))⟩, ⟨(m.bitC 43 1 2 (by decide)), ⟨(m.bitC 45 1 0 (by decide)), (m.bitC 45 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 46 1 0 (by decide)), ⟨(m.bitC 46 1 1 (by decide)), (m.bitC 46 1 4 (by decide))⟩⟩, ⟨(m.bitC 47 1 0 (by decide)), ⟨(m.bitC 47 1 1 (by decide)), (m.bitC 47 1 2 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.bitC 47 1 3 (by decide)), (m.bitC 47 1 4 (by decide))⟩, ⟨(m.bitC 48 1 0 (by decide)), ⟨(m.bitC 48 1 1 (by decide)), (m.bitC 48 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 48 1 3 (by decide)), (m.bitC 48 1 4 (by decide))⟩, ⟨(m.bitC 49 1 1 (by decide)), ⟨(m.bitC 50 1 0 (by decide)), (m.bitC 51 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 51 1 1 (by decide)), (m.bitC 51 1 2 (by decide))⟩, ⟨(m.bitC 53 1 0 (by decide)), ⟨(m.bitC 53 1 1 (by decide)), (m.bitC 53 1 2 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 54 1 0 (by decide)), (m.bitC 54 1 1 (by decide))⟩, ⟨(m.bitC 54 1 4 (by decide)), ⟨(m.bitC 55 1 0 (by decide)), (m.bitC 55 1 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.bitC 55 1 2 (by decide)), (m.bitC 55 1 3 (by decide))⟩, ⟨(m.bitC 55 1 4 (by decide)), ⟨(m.bitC 57 1 0 (by decide)), (m.bitC 57 1 1 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 57 1 2 (by decide)), (m.bitC 58 1 0 (by decide))⟩, ⟨(m.bitC 58 1 1 (by decide)), ⟨(m.bitC 58 1 2 (by decide)), (m.bitC 59 1 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.bitC 59 1 1 (by decide)), (m.bitC 59 1 2 (by decide))⟩, ⟨(m.bitC 59 1 3 (by decide)), ⟨(m.bitC 59 1 4 (by decide)), (m.bitC 60 1 0 (by decide))⟩⟩⟩, ⟨⟨(m.bitC 60 1 1 (by decide)), ⟨(m.bitC 60 1 2 (by decide)), (m.bitC 60 1 3 (by decide))⟩⟩, ⟨(m.bitC 60 1 4 (by decide)), ⟨(m.bitC 61 1 0 (by decide)), (m.bitC 61 1 1 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(m.bitC 62 1 0 (by decide)), (m.bitC 62 1 1 (by decide))⟩, ⟨(m.pairC 4 0 7 0 (by decide)), ⟨(m.pairC 4 1 7 0 (by decide)), (m.pairC 4 0 8 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 11 0 (by decide)), (m.pairC 4 1 11 0 (by decide))⟩, ⟨(m.pairC 4 0 16 0 (by decide)), ⟨(m.pairC 4 0 16 1 (by decide)), (m.pairC 4 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 16 1 (by decide)), (m.pairC 4 0 19 0 (by decide))⟩, ⟨(m.pairC 4 1 19 0 (by decide)), ⟨(m.pairC 4 0 21 0 (by decide)), (m.pairC 4 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 25 0 (by decide)), (m.pairC 4 0 26 0 (by decide))⟩, ⟨(m.pairC 4 0 28 0 (by decide)), ⟨(m.pairC 4 0 28 1 (by decide)), (m.pairC 4 1 28 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 4 0 32 0 (by decide)), (m.pairC 4 0 32 1 (by decide))⟩, ⟨(m.pairC 4 1 32 0 (by decide)), ⟨(m.pairC 4 1 32 1 (by decide)), (m.pairC 4 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 38 0 (by decide)), (m.pairC 4 1 38 0 (by decide))⟩, ⟨(m.pairC 4 0 41 0 (by decide)), ⟨(m.pairC 4 0 44 1 (by decide)), (m.pairC 4 0 47 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 4 1 47 0 (by decide)), (m.pairC 4 0 52 0 (by decide))⟩, ⟨(m.pairC 4 0 52 1 (by decide)), ⟨(m.pairC 4 1 52 0 (by decide)), (m.pairC 4 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 4 0 55 0 (by decide)), ⟨(m.pairC 4 1 55 0 (by decide)), (m.pairC 4 0 56 0 (by decide))⟩⟩, ⟨(m.pairC 4 0 56 1 (by decide)), ⟨(m.pairC 4 1 56 0 (by decide)), (m.pairC 4 1 56 1 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 7 0 8 0 (by decide)), (m.pairC 7 0 8 1 (by decide))⟩, ⟨(m.pairC 7 0 11 0 (by decide)), ⟨(m.pairC 7 0 16 0 (by decide)), (m.pairC 7 0 16 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 19 0 (by decide)), (m.pairC 7 0 21 0 (by decide))⟩, ⟨(m.pairC 7 0 22 0 (by decide)), ⟨(m.pairC 7 0 25 0 (by decide)), (m.pairC 7 0 26 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 7 0 28 0 (by decide)), (m.pairC 7 0 28 1 (by decide))⟩, ⟨(m.pairC 7 0 32 0 (by decide)), ⟨(m.pairC 7 0 32 1 (by decide)), (m.pairC 7 0 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 7 0 38 0 (by decide)), (m.pairC 7 0 41 0 (by decide))⟩, ⟨(m.pairC 7 0 44 0 (by decide)), ⟨(m.pairC 7 0 44 1 (by decide)), (m.pairC 7 0 47 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 7 0 52 0 (by decide)), (m.pairC 7 0 52 1 (by decide))⟩, ⟨(m.pairC 7 0 55 0 (by decide)), ⟨(m.pairC 7 0 56 0 (by decide)), (m.pairC 7 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 11 0 (by decide)), (m.pairC 8 1 11 0 (by decide))⟩, ⟨(m.pairC 8 0 16 0 (by decide)), ⟨(m.pairC 8 0 16 1 (by decide)), (m.pairC 8 1 16 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 1 16 1 (by decide)), (m.pairC 8 0 19 0 (by decide))⟩, ⟨(m.pairC 8 1 19 0 (by decide)), ⟨(m.pairC 8 0 21 0 (by decide)), (m.pairC 8 1 21 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 22 0 (by decide)), ⟨(m.pairC 8 0 25 0 (by decide)), (m.pairC 8 1 25 0 (by decide))⟩⟩, ⟨(m.pairC 8 1 26 0 (by decide)), ⟨(m.pairC 8 0 28 0 (by decide)), (m.pairC 8 0 28 1 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 8 1 28 0 (by decide)), (m.pairC 8 1 28 1 (by decide))⟩, ⟨(m.pairC 8 0 32 0 (by decide)), ⟨(m.pairC 8 0 32 1 (by decide)), (m.pairC 8 1 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 32 1 (by decide)), (m.pairC 8 0 35 0 (by decide))⟩, ⟨(m.pairC 8 1 35 0 (by decide)), ⟨(m.pairC 8 0 38 0 (by decide)), (m.pairC 8 1 38 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 8 0 41 0 (by decide)), (m.pairC 8 1 41 0 (by decide))⟩, ⟨(m.pairC 8 0 44 0 (by decide)), ⟨(m.pairC 8 0 44 1 (by decide)), (m.pairC 8 1 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 1 44 1 (by decide)), (m.pairC 8 0 47 0 (by decide))⟩, ⟨(m.pairC 8 1 47 0 (by decide)), ⟨(m.pairC 8 0 52 0 (by decide)), (m.pairC 8 0 52 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 8 1 52 0 (by decide)), (m.pairC 8 1 52 1 (by decide))⟩, ⟨(m.pairC 8 0 55 0 (by decide)), ⟨(m.pairC 8 1 55 0 (by decide)), (m.pairC 8 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 8 0 56 1 (by decide)), (m.pairC 8 1 56 0 (by decide))⟩, ⟨(m.pairC 8 1 56 1 (by decide)), ⟨(m.pairC 11 0 16 0 (by decide)), (m.pairC 11 0 16 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 11 0 19 0 (by decide)), (m.pairC 11 0 21 0 (by decide))⟩, ⟨(m.pairC 11 0 22 0 (by decide)), ⟨(m.pairC 11 0 25 0 (by decide)), (m.pairC 11 0 26 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 28 0 (by decide)), ⟨(m.pairC 11 0 28 1 (by decide)), (m.pairC 11 0 32 0 (by decide))⟩⟩, ⟨(m.pairC 11 0 32 1 (by decide)), ⟨(m.pairC 11 0 35 0 (by decide)), (m.pairC 11 0 38 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 11 0 44 0 (by decide)), (m.pairC 11 0 44 1 (by decide))⟩, ⟨(m.pairC 11 0 47 0 (by decide)), ⟨(m.pairC 11 0 52 0 (by decide)), (m.pairC 11 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 11 0 55 0 (by decide)), (m.pairC 11 0 56 0 (by decide))⟩, ⟨(m.pairC 11 0 56 1 (by decide)), ⟨(m.pairC 16 0 19 0 (by decide)), (m.pairC 16 1 19 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 0 21 0 (by decide)), (m.pairC 16 1 21 0 (by decide))⟩, ⟨(m.pairC 16 0 22 0 (by decide)), ⟨(m.pairC 16 1 22 0 (by decide)), (m.pairC 16 0 25 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 26 0 (by decide)), (m.pairC 16 1 26 0 (by decide))⟩, ⟨(m.pairC 16 0 28 0 (by decide)), ⟨(m.pairC 16 0 28 1 (by decide)), (m.pairC 16 1 28 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 16 1 28 1 (by decide)), (m.pairC 16 0 32 1 (by decide))⟩, ⟨(m.pairC 16 1 32 0 (by decide)), ⟨(m.pairC 16 0 35 0 (by decide)), (m.pairC 16 1 35 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 38 0 (by decide)), (m.pairC 16 1 38 0 (by decide))⟩, ⟨(m.pairC 16 0 41 0 (by decide)), ⟨(m.pairC 16 0 44 0 (by decide)), (m.pairC 16 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 16 1 44 0 (by decide)), (m.pairC 16 1 44 1 (by decide))⟩, ⟨(m.pairC 16 0 47 0 (by decide)), ⟨(m.pairC 16 1 47 0 (by decide)), (m.pairC 16 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 16 0 52 1 (by decide)), ⟨(m.pairC 16 1 52 0 (by decide)), (m.pairC 16 1 52 1 (by decide))⟩⟩, ⟨(m.pairC 16 0 55 0 (by decide)), ⟨(m.pairC 16 1 55 0 (by decide)), (m.pairC 16 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(m.pairC 16 0 56 1 (by decide)), (m.pairC 16 1 56 0 (by decide))⟩, ⟨(m.pairC 16 1 56 1 (by decide)), ⟨(m.pairC 19 0 21 0 (by decide)), (m.pairC 19 0 22 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 25 0 (by decide)), (m.pairC 19 0 26 0 (by decide))⟩, ⟨(m.pairC 19 0 28 0 (by decide)), ⟨(m.pairC 19 0 28 1 (by decide)), (m.pairC 19 0 32 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 19 0 32 1 (by decide)), (m.pairC 19 0 35 0 (by decide))⟩, ⟨(m.pairC 19 0 38 0 (by decide)), ⟨(m.pairC 19 0 41 0 (by decide)), (m.pairC 19 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 19 0 44 1 (by decide)), (m.pairC 19 0 47 0 (by decide))⟩, ⟨(m.pairC 19 0 52 0 (by decide)), ⟨(m.pairC 19 0 52 1 (by decide)), (m.pairC 19 0 55 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 19 0 56 0 (by decide)), (m.pairC 19 0 56 1 (by decide))⟩, ⟨(m.pairC 21 0 28 0 (by decide)), ⟨(m.pairC 21 0 32 0 (by decide)), (m.pairC 21 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 21 0 35 0 (by decide)), (m.pairC 21 0 38 0 (by decide))⟩, ⟨(m.pairC 21 0 44 0 (by decide)), ⟨(m.pairC 21 0 47 0 (by decide)), (m.pairC 21 0 52 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 21 0 55 0 (by decide)), (m.pairC 21 0 56 0 (by decide))⟩, ⟨(m.pairC 21 0 56 1 (by decide)), ⟨(m.pairC 22 0 28 0 (by decide)), (m.pairC 22 0 32 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 22 0 35 0 (by decide)), ⟨(m.pairC 22 0 38 0 (by decide)), (m.pairC 22 0 44 0 (by decide))⟩⟩, ⟨(m.pairC 22 0 47 0 (by decide)), ⟨(m.pairC 22 0 52 0 (by decide)), (m.pairC 22 0 55 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 22 0 56 0 (by decide)), (m.pairC 25 0 26 0 (by decide))⟩, ⟨(m.pairC 25 0 28 0 (by decide)), ⟨(m.pairC 25 0 28 1 (by decide)), (m.pairC 25 0 32 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 32 1 (by decide)), (m.pairC 25 0 35 0 (by decide))⟩, ⟨(m.pairC 25 0 38 0 (by decide)), ⟨(m.pairC 25 0 44 0 (by decide)), (m.pairC 25 0 44 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 25 0 47 0 (by decide)), (m.pairC 25 0 52 0 (by decide))⟩, ⟨(m.pairC 25 0 52 1 (by decide)), ⟨(m.pairC 25 0 55 0 (by decide)), (m.pairC 25 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 25 0 56 1 (by decide)), (m.pairC 26 0 28 0 (by decide))⟩, ⟨(m.pairC 26 0 28 1 (by decide)), ⟨(m.pairC 26 0 32 0 (by decide)), (m.pairC 26 0 32 1 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 26 0 35 0 (by decide)), (m.pairC 26 0 38 0 (by decide))⟩, ⟨(m.pairC 26 0 44 0 (by decide)), ⟨(m.pairC 26 0 47 0 (by decide)), (m.pairC 26 0 52 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 26 0 55 0 (by decide)), (m.pairC 26 0 56 0 (by decide))⟩, ⟨(m.pairC 26 0 56 1 (by decide)), ⟨(m.pairC 28 0 32 0 (by decide)), (m.pairC 28 0 32 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 32 0 (by decide)), (m.pairC 28 1 32 1 (by decide))⟩, ⟨(m.pairC 28 0 35 0 (by decide)), ⟨(m.pairC 28 1 35 0 (by decide)), (m.pairC 28 0 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 1 38 0 (by decide)), ⟨(m.pairC 28 0 41 0 (by decide)), (m.pairC 28 1 41 0 (by decide))⟩⟩, ⟨(m.pairC 28 0 44 1 (by decide)), ⟨(m.pairC 28 1 44 0 (by decide)), (m.pairC 28 0 47 0 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(m.pairC 28 1 47 0 (by decide)), (m.pairC 28 0 52 0 (by decide))⟩, ⟨(m.pairC 28 0 52 1 (by decide)), ⟨(m.pairC 28 1 52 0 (by decide)), (m.pairC 28 1 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 28 0 55 0 (by decide)), (m.pairC 28 1 55 0 (by decide))⟩, ⟨(m.pairC 28 0 56 0 (by decide)), ⟨(m.pairC 28 0 56 1 (by decide)), (m.pairC 28 1 56 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 28 1 56 1 (by decide)), (m.pairC 32 0 35 0 (by decide))⟩, ⟨(m.pairC 32 1 35 0 (by decide)), ⟨(m.pairC 32 0 38 0 (by decide)), (m.pairC 32 1 38 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 0 41 0 (by decide)), (m.pairC 32 1 41 0 (by decide))⟩, ⟨(m.pairC 32 0 44 0 (by decide)), ⟨(m.pairC 32 0 44 1 (by decide)), (m.pairC 32 1 44 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 32 1 44 1 (by decide)), (m.pairC 32 0 47 0 (by decide))⟩, ⟨(m.pairC 32 1 47 0 (by decide)), ⟨(m.pairC 32 0 52 0 (by decide)), (m.pairC 32 0 52 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 32 1 52 0 (by decide)), (m.pairC 32 0 55 0 (by decide))⟩, ⟨(m.pairC 32 1 55 0 (by decide)), ⟨(m.pairC 32 0 56 0 (by decide)), (m.pairC 32 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 32 1 56 0 (by decide)), (m.pairC 32 1 56 1 (by decide))⟩, ⟨(m.pairC 35 0 38 0 (by decide)), ⟨(m.pairC 35 0 41 0 (by decide)), (m.pairC 35 0 44 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 35 0 44 1 (by decide)), ⟨(m.pairC 35 0 47 0 (by decide)), (m.pairC 35 0 52 0 (by decide))⟩⟩, ⟨(m.pairC 35 0 52 1 (by decide)), ⟨(m.pairC 35 0 55 0 (by decide)), (m.pairC 35 0 56 0 (by decide))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(m.pairC 35 0 56 1 (by decide)), (m.pairC 38 0 41 0 (by decide))⟩, ⟨(m.pairC 38 0 44 0 (by decide)), ⟨(m.pairC 38 0 44 1 (by decide)), (m.pairC 38 0 47 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 38 0 52 0 (by decide)), (m.pairC 38 0 52 1 (by decide))⟩, ⟨(m.pairC 38 0 55 0 (by decide)), ⟨(m.pairC 38 0 56 0 (by decide)), (m.pairC 38 0 56 1 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 41 0 44 0 (by decide)), (m.pairC 41 0 47 0 (by decide))⟩, ⟨(m.pairC 41 0 52 0 (by decide)), ⟨(m.pairC 41 0 55 0 (by decide)), (m.pairC 41 0 56 0 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 41 0 56 1 (by decide)), ⟨(m.pairC 44 0 47 0 (by decide)), (m.pairC 44 1 47 0 (by decide))⟩⟩, ⟨(m.pairC 44 0 52 0 (by decide)), ⟨(m.pairC 44 0 52 1 (by decide)), (m.pairC 44 1 52 0 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(m.pairC 44 1 52 1 (by decide)), (m.pairC 44 0 55 0 (by decide))⟩, ⟨(m.pairC 44 1 55 0 (by decide)), ⟨(m.pairC 44 0 56 0 (by decide)), (m.pairC 44 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 44 1 56 0 (by decide)), (m.pairC 44 1 56 1 (by decide))⟩, ⟨(m.pairC 47 0 52 0 (by decide)), ⟨(m.pairC 47 0 52 1 (by decide)), (m.pairC 47 0 55 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(m.pairC 47 0 56 0 (by decide)), (m.pairC 47 0 56 1 (by decide))⟩, ⟨(m.pairC 52 0 55 0 (by decide)), ⟨(m.pairC 52 1 55 0 (by decide)), (m.pairC 52 0 56 1 (by decide))⟩⟩⟩, ⟨⟨(m.pairC 52 1 56 0 (by decide)), ⟨(m.pairC 55 0 56 0 (by decide)), (m.pairC 55 0 56 1 (by decide))⟩⟩, ⟨extraU0, ⟨extraU1, extraU3⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107)) (b2 : f 2 = false) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = false) (b43 : f 43 = true) (b60 : f 60 = true) (b70 : f 70 = false) (b71 : f 71 = true) (b77 : f 77 = true) (b96 : f 96 = true) (b100 : f 100 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [4, 65, 77, 78, 87, 121, 140, 143, 155, 193, 200, 214] := by
    by_contra hno
    have : (pos 2 ||| neg 32 ||| neg 38 ||| pos 39 ||| neg 43 ||| neg 60 ||| pos 70 ||| neg 71 ||| neg 77 ||| neg 96 ||| pos 100 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 4/2=2 by decide, show 4%2=0 by decide] at ek; simp [b2] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 78/2=39 by decide, show 78%2=0 by decide] at ek; simp [b39] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 140/2=70 by decide, show 140%2=0 by decide] at ek; simp [b70] at ek
  · rw [show 143/2=71 by decide, show 143%2=1 by decide] at ek; simp [b71] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have b2 : assign p 2 = false := by
    rw [show (2 : Nat) = CertH5.slot 1 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (1, true, false) (by decide)).mp ⟨i, (coord (q i) 1 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : assign p 32 = true := by
    rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : assign p 38 = true := by
    rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : assign p 39 = false := by
    rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, true, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : assign p 43 = true := by
    rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b60 : assign p 60 = true := by
    rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b70 : assign p 70 = false := by
    rw [show (70 : Nat) = CertH5.slot 5 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, false, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b71 : assign p 71 = true := by
    rw [show (71 : Nat) = CertH5.slot 6 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (6, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 6 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : assign p 77 = true := by
    rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : assign p 96 = true := by
    rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : assign p 100 = false := by
    rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : assign p 107 = false := by
    rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (assign p) result b2 b32 b38 b39 b43 b60 b70 b71 b77 b96 b100 b107
