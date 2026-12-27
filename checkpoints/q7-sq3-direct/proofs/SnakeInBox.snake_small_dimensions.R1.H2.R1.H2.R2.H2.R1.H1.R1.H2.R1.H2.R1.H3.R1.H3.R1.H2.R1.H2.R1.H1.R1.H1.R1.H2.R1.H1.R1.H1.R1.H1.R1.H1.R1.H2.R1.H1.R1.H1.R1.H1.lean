import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (leaf 1275109379))) (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539))))) (.fork (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 13087318147) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011)))))) (.fork (.fork (.fork (.fork (leaf 37935634227203) (leaf 81923079708803)) (.fork (leaf 90719172731011) (leaf 108311358775427))) (.fork (.fork (leaf 90719709601923) (leaf 108311895646339)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))) (.fork (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 21441483431939) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (leaf 13745036271623))) (.fork (.fork (leaf 22541129293831) (leaf 40133315338247)) (.fork (leaf 22541666164743) (.fork (leaf 40134925950983) (leaf 13745036271621))))) (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666164741) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 110511187370119) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (.fork (leaf 41233498071043) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42334217674757) (.fork (leaf 42334217805837) (leaf 95118293049477)))) (.fork (.fork (leaf 112710479093893) (leaf 112711552966797)) (.fork (leaf 119691183116071077963448452) (.fork (leaf 119691183188128672001376388) (leaf 119691183188135269272494218)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 43432789811215) (leaf 43433863553039))) (.fork (.fork (leaf 43432789794823) (leaf 43433863667727)) (.fork (leaf 96217938911367) (.fork (leaf 120295719821861886777966726) (leaf 120295719893919480815894662))))) (.fork (.fork (.fork (leaf 120295719893927177464438922) (leaf 9346855575561)) (.fork (leaf 18143082831881) (.fork (leaf 82209907429036952849072140) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))))) (.fork (.fork (.fork (.fork (leaf 85222285795459) (leaf 1220629)) (.fork (leaf 46732801187861) (leaf 83418980732527781374738436))) (.fork (.fork (leaf 86321931657349) (leaf 99516339658901)) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))) (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 30238650327047)))) (.fork (.fork (leaf 47830836371463) (leaf 47832447049751)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))))))) (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (leaf 118209782161559))) (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)) (.fork (leaf 1253401) (.fork (leaf 18143619751945) (leaf 84628054252200188107210772))))) (.fork (.fork (.fork (leaf 101715094462613) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251)))))) (.fork (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675))))) (.fork (.fork (.fork (leaf 12550627475) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 52229017165851) (leaf 52228882915351)) (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))))) (.fork (.fork (.fork (leaf 122606218076311) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 123708011454623) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (leaf 54428443107331))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 55528357437477) (leaf 29139809902597)))) (.fork (.fork (leaf 55528894308389) (leaf 55528894341157)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 99517413499013))))))) (.fork (.fork (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (leaf 126945623549545180858433668))) (.fork (.fork (leaf 126945623585573977877397636) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 30239724199943)) (.fork (leaf 56628540203047) (.fork (leaf 56628540137479) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127005875298439)) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 22542605918217)))))) (.fork (.fork (.fork (.fork (leaf 57727112241189) (leaf 57727112241161)) (.fork (leaf 57727112224777) (leaf 89464347826477860678582308))) (.fork (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))))) (.fork (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))) (.fork (.fork (leaf 103915460059277) (leaf 130304812884139)) (.fork (leaf 130304007577765) (.fork (leaf 130303739076749) (leaf 130304812884109)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (.fork (leaf 129363770408739961713229964) (leaf 129363770408741611181998220)) (.fork (leaf 1433647) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 131403519221927) (.fork (leaf 105015105904807) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458745999) (leaf 129966536164050399005032590)) (.fork (leaf 129968307114532419996565670) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))) (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670)) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (.fork (leaf 62126769446957) (leaf 62126769446953)) (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 130572843752768134553338000))))) (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 64325524299827)))) (.fork (.fork (leaf 33538661720085) (leaf 64325524299813)) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 134702322573477) (leaf 134702322573461))) (.fork (.fork (leaf 134702859460773) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 65425170161715) (.fork (leaf 65425170161703) (leaf 65424633159703)))) (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))))) (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841239)) (.fork (leaf 135802505322675) (.fork (leaf 135802505322663) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 1515577))))) (.fork (.fork (.fork (leaf 35737953558581) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288703129)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (leaf 67624059232283))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 67623924883483) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 95509714816837451367415836) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053)))))) (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 35738356211759) (leaf 35738356211743)) (.fork (leaf 69823350956087) (.fork (leaf 35738356146207) (leaf 69823350956079))))) (.fork (.fork (.fork (leaf 69823350956063) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 192) (leaf 4362592317))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (leaf 4362575929))) (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 8657575997) (.fork (leaf 4362543153) (leaf 4362543137))))) (.fork (.fork (.fork (leaf 8657575993) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953526449)))))) (.fork (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))))) (.fork (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 1613893)))) (.fork (.fork (leaf 46734412161093) (leaf 55530505183301)) (.fork (leaf 55531042054213) (.fork (leaf 55531042086981) (leaf 46734412128261)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)) (.fork (leaf 117111747322053) (leaf 125907840344261))) (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 136617030286625992909299906) (leaf 136617030250594996665729156))))) (.fork (.fork (.fork (leaf 136617030286623793684693124) (leaf 136617030286625992707948676)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 56630687948871)) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127008023060679) (leaf 118210990497927)))))) (.fork (.fork (.fork (.fork (leaf 127007083520135) (leaf 127008023044231)) (.fork (leaf 137221566956385805480247430) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 40136939708425)) (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 114912455614661))))) (.fork (.fork (.fork (leaf 128107132035271) (leaf 128107132035269)) (.fork (leaf 128107132035209) (.fork (leaf 137825513366366805143617672) (leaf 137826103698205960868233352)))) (.fork (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160)) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688581))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 59928551710733)) (.fork (leaf 51132727140421) (leaf 59928820162629))) (.fork (.fork (leaf 59929625501773) (leaf 59929625468997)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012))))) (.fork (.fork (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 52232238784583) (leaf 61028331806791)))))) (.fork (.fork (.fork (.fork (leaf 61028197556295) (leaf 61028197556239)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590)) (.fork (leaf 1712209) (.fork (leaf 62127843434573) (leaf 62127843434569))))) (.fork (.fork (.fork (leaf 62127843434513) (leaf 62127843418185)) (.fork (leaf 62127843418129) (.fork (leaf 62127843385361) (leaf 123709085556937)))) (.fork (.fork (leaf 140244250453817950360633488) (leaf 140244250521373594172883088)) (.fork (leaf 102158438020456222074355730) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1744981) (leaf 51133264076821)) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 121510330785989))))) (.fork (.fork (.fork (leaf 134705007206611) (leaf 121510330785941)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628)) (.fork (leaf 141453323878914215296663700) (.fork (leaf 141453323896930263274913940) (leaf 1761367)))))) (.fork (.fork (.fork (.fork (leaf 65426915254343) (leaf 65427317907539)) (.fork (leaf 65426781003847) (leaf 103367511432038939215151174))) (.fork (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614))))) (.fork (.fork (.fork (leaf 122609976631495) (leaf 135804653068499)) (.fork (leaf 122609976631447) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 135804116066455)) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 66526426865689))))) (.fork (.fork (.fork (leaf 66526426767385) (leaf 103971162662587912732344344)) (.fork (leaf 103972048137830297584074776) (.fork (leaf 103972048137830297449857048) (leaf 123709622509769)))) (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 123709622493337) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 136904298930329) (leaf 138003542139035)) (.fork (leaf 138003676356763) (leaf 1810525))) (.fork (.fork (leaf 68725718556749) (leaf 51132995575837)) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 121510330736797) (leaf 139103053717661)) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364353055)) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212113) (leaf 145080544100153216969933008)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7181492323) (leaf 7718396003)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7181459491)) (.fork (leaf 7718330435) (leaf 7718330403))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15369789635) (.fork (leaf 15369789603) (leaf 15504007363))))) (.fork (.fork (.fork (leaf 15504007331) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (leaf 64328745918563)) (.fork (leaf 59930162520133) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (.fork (leaf 128108474425541) (leaf 128108474425509)) (.fork (leaf 134706081079523) (.fork (leaf 130307497681093) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (leaf 134705544192165)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671)))))) (.fork (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))) (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (leaf 136904835899593))) (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))))) (.fork (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004750229731) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))))) (.fork (.fork (.fork (.fork (leaf 139104127590605) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732))) (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))) (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)))) (.fork (.fork (leaf 149311194236051052899713198) (leaf 1974385)) (.fork (leaf 70926084202605) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643))))) (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093)))) (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329300565)))))) (.fork (.fork (.fork (.fork (leaf 68727329300533) (leaf 68727329169461)) (.fork (leaf 64328208916533) (leaf 112434676557187077582389332))) (.fork (.fork (leaf 112434676557187077582258228) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 139104664330421) (leaf 151125025727869210456785076)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162423) (.fork (leaf 69826975031351) (leaf 65427854778423))))) (.fork (.fork (.fork (leaf 113039213253971786519593046) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310192311) (leaf 135805189939383)))))) (.fork (.fork (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)) (.fork (leaf 151729562420147570182111414) (leaf 2039929))) (.fork (.fork (leaf 66528440393817) (leaf 66528305946681)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))) (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 152334099125940578825339064)))) (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8255332459) (leaf 8255332411))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 17114816755) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))))) (.fork (.fork (.fork (.fork (leaf 139105067180221) (leaf 139105067049149)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430))))) (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578693311)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224555201)) (.fork (leaf 141303956119745) (leaf 4210947))) (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))))) (.fork (.fork (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4276505) (leaf 4342041))) (.fork (.fork (leaf 4210971) (leaf 4243739)) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4325661)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4243749)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243755) (leaf 4292907)) (.fork (leaf 4309291) (leaf 4227373))) (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4358445) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4276533) (leaf 4325685)) (.fork (leaf 4358453) (.fork (leaf 4210999) (leaf 4260151)))))) (.fork (.fork (.fork (.fork (leaf 4276535) (leaf 4243773)) (.fork (leaf 4227393) (leaf 4292929))) (.fork (.fork (leaf 4325697) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401))))) (.fork (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4227405) (leaf 4243789)))) (.fork (.fork (leaf 4292941) (leaf 4309325)) (.fork (leaf 4342093) (.fork (leaf 4211023) (leaf 4260175)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292943) (leaf 4309327)) (.fork (leaf 4342095) (leaf 4211027))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (leaf 4276567)) (.fork (leaf 4227417) (.fork (leaf 4260185) (leaf 4276569)))) (.fork (.fork (leaf 4342105) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211039) (leaf 4260191)))))) (.fork (.fork (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4358499))) (.fork (.fork (leaf 4227429) (leaf 4243813)) (.fork (leaf 4309349) (.fork (leaf 4211047) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (leaf 4243835))) (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4243837) (leaf 4325757))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4325759)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))))) (.fork (.fork (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221)))) (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4489613))))) (.fork (.fork (.fork (leaf 4505997) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085)))) (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (leaf 4522393))) (.fork (.fork (leaf 4538777) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))) (.fork (.fork (.fork (leaf 4538779) (leaf 4424093)) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711)))) (.fork (.fork (leaf 4456863) (leaf 4489631)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))))) (.fork (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (leaf 4407723))) (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645))))) (.fork (.fork (.fork (leaf 4506029) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4489649)))) (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (leaf 4424125))) (.fork (.fork (leaf 4440509) (leaf 4489661)) (.fork (leaf 4555197) (.fork (leaf 4407743) (leaf 4456895))))) (.fork (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (leaf 4506057))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4424145) (leaf 4489681)) (.fork (leaf 4506065) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (leaf 4424149)) (.fork (leaf 4440533) (.fork (leaf 4473301) (leaf 4407767)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (leaf 4440541))) (.fork (.fork (leaf 4489693) (leaf 4522461)) (.fork (leaf 4538845) (.fork (leaf 4407775) (leaf 4456927))))) (.fork (.fork (.fork (leaf 4489695) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (leaf 4407779)) (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4506083)))))) (.fork (.fork (.fork (.fork (leaf 4555235) (leaf 4440549)) (.fork (leaf 4407783) (leaf 4424169))) (.fork (.fork (leaf 4506089) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))))) (.fork (.fork (.fork (leaf 4407791) (leaf 4456943)) (.fork (leaf 4489711) (.fork (leaf 4424181) (leaf 4440565)))) (.fork (.fork (leaf 4473333) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (leaf 4555257))) (.fork (.fork (leaf 4407803) (leaf 4440571)) (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))))) (.fork (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4489727)))) (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 11543085067)) (.fork (leaf 11677319179) (.fork (leaf 12080021515) (leaf 483339)))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 13422362635) (leaf 14227767307)) (.fork (leaf 14362001419) (.fork (leaf 1794059) (leaf 15033171979)))) (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 942091) (leaf 1990667))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138803) (leaf 16643981323)) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))))) (.fork (.fork (.fork (leaf 11677319187) (leaf 12080021523)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283)))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 13422362643) (leaf 14227767315)))))) (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 1794067)) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (.fork (leaf 876563) (leaf 1925139)) (.fork (leaf 1204331) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))) (.fork (.fork (leaf 94568200896536) (leaf 10201030680)) (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 10201489432)) (.fork (leaf 136349643374616) (leaf 11543085091))) (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 483363) (leaf 1531939))))) (.fork (.fork (.fork (leaf 1335355) (leaf 1597475)) (.fork (leaf 1335363) (.fork (leaf 13422362659) (leaf 13423108168)))) (.fork (.fork (leaf 14227767331) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (leaf 942115))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 95669054717996))))) (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076)))) (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 11543666732)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136350985551916) (leaf 98967723868206)) (.fork (leaf 11677425710) (leaf 11677491246))) (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 123156980039726))))) (.fork (.fork (.fork (leaf 11677818926) (leaf 11677884462)) (.fork (leaf 136351119769646) (.fork (leaf 12080078900) (leaf 12080144436)))) (.fork (.fork (leaf 109963242962996) (leaf 116560312827956)) (.fork (leaf 117659824472116) (.fork (leaf 123157382692916) (leaf 12080472116)))))) (.fork (.fork (.fork (.fork (leaf 12080537652) (leaf 136351522422836)) (.fork (leaf 548923) (leaf 1597499))) (.fork (.fork (leaf 1531971) (leaf 13422362683)) (.fork (leaf 14227767355) (.fork (leaf 14362001467) (leaf 1794107))))) (.fork (.fork (.fork (leaf 15033172027) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 16643981371) (.fork (leaf 13422362691) (leaf 13423370312))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14227767363) (leaf 14362001475)) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (.fork (leaf 15033172035) (leaf 876611)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 942147))))) (.fork (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561655005256)))) (.fork (.fork (leaf 117661166649416) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 13422714952) (leaf 136352864600136)))))) (.fork (.fork (.fork (.fork (leaf 117661971955796) (leaf 123159530176596)) (.fork (leaf 14227955796) (.fork (leaf 14228021332) (leaf 136353669906516)))) (.fork (.fork (leaf 123159664394326) (leaf 14362173526)) (.fork (leaf 14362239062) (.fork (leaf 136353804124246) (leaf 1794155))))) (.fork (.fork (.fork (leaf 1794163) (leaf 15033262176)) (.fork (leaf 15033327712) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x1ffe5004424881dc00f0c0f4e07afa1ec40f693eb608d88fff27fd2225c08ea076d03c281e490f2a0f2f9f5b046c465f23ffc9f8e85020281814100a0a0506077381dd41e2e07a803e901f4c1f5e07d843ed03edc0fb84fe4239ecef182aa013549fb68653027f13f7588553f260f3a8b5f9ddd0a3e43ef22d780d044eed67e501e750a0204901ddf32eb139ac84f9063f9305097d2446f0f73046628dd04d602471686a7da13f090c0c07e603fe4a04a7dfa1ea80f6b3eb29b0c0fff27dc81fe40ff407e494094d3727da93eb50c493b9a0fd13eb61ffe043003b603b7c1dee877d077f813567d5c1eca50253e911dec079107af01f8c1fde07f89405040067cca10200f5207b003d9926d01eaccf2f430013bd03db432f99edc85d2031281898189e0efe079701f740fd246c742aa13e100ffc8cff27772168816be07a144ff10dfc657c28f90d040b5e2776a28f910ae07a142480140497e6bbbe6607b2f7d39ac86ed4378213e40ddc06f103b301d40962533b20800cf64420303bb80ef84f2f430081de19de606000f030a3e465f33d190ba00c0e060781e501f6c0fce042b81e8109204f564577c6df851f21fb916be4eed5ddf21bb50ddc0766080382bb8466a1613467f81ff50a024c1f96854f4242aa05a4c0c033cbe0800cf3a440781e341e3ccf2f430013bcc3ccd3bd49e66cf3607df4a02a50133bb916bced3a9e5e8fbe678d13bcc3f543ffc9e42878403d483d781ebe87b124da03d599ddc8b5e05af81ed99e023cda9e3c877d03caca0287ff93c641dee07928aa704fe9e014f16477b01e465014100108d8cf024226011340f1a4f0803cca33fc085a3b7a67772168816bf146e0ca64f0445af13bbc78f410b49ddc3c7a905d280a19ff3bfa19fe4ef28aa709fe277d217440ef9321e9dee8600257bc03b8300120ba644414da5014155016bd3bba0ca7263a085a07ee932f042c866d04222772a18901dfe0f2f03da01f700fd00ff794090fff26c613b510a040ee703ba83c5c1e9c07d203ec33b54147ccab303ef21a0897e651ba994828fa147c8fff2761a17480ba60efe03c001e600fba07fa676421240a30428f9956607fe434112fcca3043ffc9d5c85d002e881df00efc079403cb03ed80ff284d52759233fc8e648a3e42481321c3d0428f90ffa868225f9cc76a71ea19f40cfc0cfe067f814880a4c05280294814a8245c86e24371a1b910d0806860687835581b6e0d5f068701b489d2c87749c134e3f672f939b49d208770271407b6a73c139ec2c44482e274501e665024100108d88a3e657c21130089a044e03b692f7d0a0007895791a13b17b8a3b690c670eef03f5311c0a30c28f90a6004900a30939b9859086ee2642210c00edb2be20f03013e147c889703b601e180f1c079a6732212408e381e0e147cce6042808ed683c1ced6a6c9428f90a640a5f27219395d112e076c03c74af882003393914dc0a6f029c014e40eec0eef03c6483c8b11139290860076d8aa74e4726413377c3c0c11b108e8079962384c7483b801e180f6cc47098fb0fff077bce35a6f8013549c70843003b6cbf887ff938149c66079207afcdb9a7182225c0f0d30469c124e0b2712228f90af44e2703db21a0897e731f60c0004fe26ac403b82003383d14dc0a6f029c014e40f184e1425efa27bc147cce1603f521404a30c194c0c0125ea147c868203f52ed3809fd25e69404c732263a31cbc3ccc28f90921381e1e2c0f4f97ed4c7d0a30cc748200228f91ffe04040202810180ed80774077bb37e90921326e147ccdf743414de0a5efa2bb88db48a3e430001e050a03326a08008a3e47ff813480a640533052f93779080804050203010c00ed80774077bb377c95201e0677d132669bb4889703c301e3a501410011ffe4db326dda12480928077007a783d7d9b9c07b65df44c7d851f213f80c00403b434e21a750d3c868403430343c0af406a4036c92b680c4687a34307026b87dea1e921ffe4db803f24a02a5fb928090fa80abe02bd4c2e8200211b11ffe080e040781130113c076d078b01e498e6407995df410b1c8590966b03c121e410ddc04fd0865af0e08e4685b3078fa17e82c4485a502aea1b4114ee0684036205838236a3ffc08f00793639b259f03cd415d89b06889703b601e181e2e078e03cb01e62502534f409aa0fff26b7a14081dce077503c503d380fa407d843ec83edc0fbc8cff051f218008e64c6880248079d865f23ffc9ac285d202e9819881dfc078003ee81fe90ffc8cff264db350451f410019aa88492024981ec00f6c8cff027f0180201d41a710d3c86840687caf2a6a01354595e01e069a9687e503f5233fc769c04fe931d4d4943ca4bf187ff90b591e2c079243cca33fc147ccc7442484732821801db41ddf2fc60ca64d34421801db40ee00775077781df80f0128129a58850203ba03c581e9e07d407db01f76502428f999308682057b9348d13de053002808135663f411b1147c8cbe6658213480a644d154281814100a0c0ee703c503d380fa531ce0800846c451f232f99a1284920249812501dbc078403d801ece6214100108d8cd004203010c40866077c077f131be36d533f50f180fcf985d4cfa45cf81e5260fc32f999a48625062783cb8147c84f9264d3273499204c8a437701d9899ba07d0667103dfd135c07c94221812980a283b5d639c1644860f810e4141e049a25fe89bea06fb335076b64b12032f23afd0ec68dd60378cc4b83a6b2ff03a84100108d8ca02422601134089c4c7464e693240991486ee071b813e4147ccb4503c4226b81e1e8c1f021c9318d9892062a2391b30082c4487894368b1bed81be86860258031fc1abe6e9e09aa046c451f232f999468504028303b9c0f140f4e03e912c01092051ba147ccbdf42480518498fa4c9b45cf81df263b4517028c0145d94050fff03fc81fe81dee079207af81f600fc9135a1c1c8708437701bc41d3c4bf58ca907021fb6c654830046ba82bd0584d85b836be147c8534861b122e43722343c0da52be298f888571e6d146e0a2e931dd0f00079897cf1461263a2215c3d045172501530500f7289ae258fc3a2851f258890da086d1434201a180d460d4f0259012c488f846389077061d04b78307c0872145c44d7b303c098c4c49262a914b98d0686234291c42182fd058890cbcc6fb475fa1d8d09340dd6037881e250dd407048565122e6017a1b890964068424de036be01ed2e140f4889ae03d1a307c08724ada601781a8d0d4886a6434201a180d14069403710345c0db006be08ee4ae28200228f914dc0a6f029c014e40fca428142950148423b8cbaf03e1b2c64135c1eea147c8cbe650132ca00c1207c8519a826b82c268f7e4293010e42cdaa3340d47078e03cb4a028200a11b50ab4065e475fa1d8d1bac06f1037501c10777c889f02284340821c8307c141e049a2187a477c356437580de20700037842b283b803bbe50141f5250150e1193b0732a147c85018e5b0cbe650123038181e07fd467f81800466a30fe094c051485cd05d225f081ff9769e0cff02114730851f21404a30432f995f2cbac42e90174c0cc40efe0797010b41fbc885703d0b0ed88e5a8af725dc12ee90886061a25de822592d0284280212010e4087006854687241fd0d0c0d0f05170353c0d4243721a2c868406a73b5d83e4a108a4f6c14a80a4211dc65d781f25963249ed47bfb0135ddf4110c0c3449919547040065c912db50a6c0a6e0537814e00a72077603c601ea80fa407e5026a82af80af4428142110123823b8879e434aa1a181afe169364f6c28882002124c09280ede03c203d380f6004d625c301e9110ae4b461e6d057a0236232f90886061a231c235391a9e86a9434201a180d140d1606d781a540dc606c208ee048b8112c8621421c018380ac2400011dd04d5258492d9d1ddc078d07e74a02a5b1a3b7c0f0a07b29405042d05770100108d8cb1765a6a10c40864043303be11b69969c1bc703b72108893da07724b11212c40da291c18c71167e1a2d4b4243ca0215c0f0484f925a281e21084528a20c344b4009174b41a5944b1e82114b36837121b910d080d0f06d781b482c440620602a8307c84ac32f98e469622425881b410da286d2434201a181a1e0daf06a781a840dc92c36197cca02460781824088623350b09a1488099096cc1a9f4a0243e42215c0f408422943b0c1f021cc74983bc03c780fdc085725880f3f82e630dd065fc108885b24a190f8b0621460f8183809685d9a08d88cbe4282014181dce078a03d401f4c87048422042b85a050f3a868564f681a1a557c108a577c588a2a9c1a710d3c86840687815e80dc406d9376906008db54ae5424883b7c0f0a07a803d501ec80f6a0f6e426ac9c0a56ba1ea485932b66112c86214221015c40c3008ee42b4a16d8332410e623e4215c7ffc3cda95804ac1026b12b300fd4078103cc81ff40ffc07de25018fdf867f92b0d958c042d03bc044e236543f3c2cc249921f7d042d24df8f3f82168fbf82aa129e8953a4ab2429b03bb80f1a07d307e701fa40f888fd64269ca0a867fc732826b12aa519ff2aba1a9f0e8a955886007fa3473243cf2ed39fff41fa80f02079903fe81ff80fbd280a0d2a8d2e434301a201a9e06a221b90466254981fa80f02079903fe81ff80fbc07ca4269ca02867f827f8951e8600905d04d62544214d80f1a07d307e701fa652e4100194fa4a3d4537029bc0a70053903c601f941f9e3b4e92f307d203ec83ede539529b11dce07d203e981f7919fe4a51250f079d84ff012388e46c3884c65244543594100108d8ca634407811d00f1a079403ccb28ae51f529650a6c0eee07e701fa41facca5a426b015ea391528a079f52941173e05d003be01ff519fe4a51251407a082334a3d8200211b194564a322520a10180862043203b721e0509ac057a236d26f1d8e7c632a947607a243cf033fc333806008e6104d60247015e00800ca024537029bc0a700539852905d2077f01ff90f428cff04ff0ed3e391c11987ffcbb4f94334a1942e8017440ef8079403d903f381fee4a1d03fea1801fff527b40fdc8aef026ac6f082e6232fd941e85d902ed018a00c520eff079781ed24df5282509220edf03c281eaa5024180232ad28050a6c0eee03c681ea409ad280a15ed26d68de9195693f03ffe61648ed382c4486000369a1e040f331bca93da49c10b49815e8085a0778078f013588aa6c7390b1bc73c8236b1cb57e3449cd24f3a23bd78fc11b59396bd1f64eb8235d11acc9d5445f011e51c1c8708437701bc41d3c438447673f5e83803263e37441005115e08174375301341bac07001a5408d6931f8ed6e376d1b0d0ddc06ed038103a788ca888d7446b2ed6c8e58743a93683d5a0c01154e2270fffa0fd006668e3106d0436921a101a1e0daf0372048ba192c135a3774100109240493024a81ec00f660601026a926990a50122e437121a100d3900ee15de04f9201da1a710d3c8684068781b880db206224311a32f90c1c066446773f19821683c780ef007d5026ac55382d44254821c8307e3a0c6f3ddadc1001147c8fff029b029b814de0538029c81dd81dde078c03c701ea80fa807e303f221f980fd0497a424814618b49a28f90aa8484342d10215c0f3cc9714298c815a477a28f91ffe0576057b8c6997e1c425b214801ee9850284220296027fc1f2ec92542c0124c00b528b1f0322921d57de0062a0316109490d080d1606bb01b341b5e0623460b12504159e85b305b7211e8929086ee0376c94683b4918e614741bd41cee0e7e074f02bfe49fc1124820842f2080285cc4567a22590b660440058bb1b750a8c05450557811a0102e8bb7425604218365236591b2e868403430343c0d2806e206e701acc0db3227e08d88cbe43f02169018bc07e1616d8188d0c44860e030a818600cc886e243732d9350d08068a02288160408a40d76036f034bc159ebed24477210d408920c7f024182b9916fc4901437701bb647fc3b5c0cf8fb3e080285cc46f381c081cee0741074f011a515fc059e423102abc153c0817420b212845dbc15e0913c8b1f0c370eef8916407e04236228f9197cbf0e212f1096c0f7487c344d711fbd8632052c07cba3178852042db0311a18890c1c0615030c019910dc486e65b26a1a100d14045102c0811480d3806b206bb034bc159e88ee42248120c0a2a0ae6452b22df809b8104305cb212cd08d287494252811881bac06f9038c82238268428f91ffe058021b3a16a513fe06ca46cb2365d1f2e868403430343c0d2806e206e701acc0db211dc237ec0cc851f21f850b4807e061b3af0e114be052c04ff81bb81f2e86ed073b839f81d3c06451ddf02bfc7de0425e212d81f0d90c48b7e02e002e590e928dd603828385c90fa0cae6370c8758315018b090d0c25242d981a101aec10bc159f0cae436f236f91b7e868403430343c0d2806e22129237380d660509873104014236a2c5d8dba8546022b46d882b922b990c2a04400224817313f1e860e212929dad0d0806e346bb01b780d0c0acf465721b200b66062a0597a2e5d162e88b603a4a15148d9e8dd605dba12b00e321342147cc83942998297c15dc429308ee02bba14ac1dc5135c1dca10ae482f424883b7c1e1c07aa079bb1d548a5c8b5f1eaf482d42bc46da820031d588aa685360537029bc0a70053903c701e798f74855405af91fd81f2ec8006407819690dbc8dbf43420343c0dc406d990273f0c63f69007828b07d250a10057a8199046c4321014580cb286de4fa4a1a100a1009b7034a035780dd03ed344772121512c432f98fdc85210292847713e920d2f432d21a280c590936147c89ff23f7a14b80d003f0c63a93bbe82113ffea3b4c7eb83b3245fdddf41f858fce862c23ba865a8236228f9197c8664437121b8d0dcc8684034301a281a2c069c0359035d81b5e06de069b035fc1b3e0d2f032ca196918fe47b90315031780fc0c7c304772145414ac8a0e02111178c8f6a852c7ffd0a3e423d0142014ac851302111178c6e368a5e8f6b166172e50a0f024d0295913ac61e608da8cbf43dd31e5509060515052b2137430f289d702bc011080c448623444b212190c2a0c16021a82df8215804794382a1c190e108dd6037601bc41d9e0ed60767118e4c1f411b11ffe08ee42e1011e808da8cbf42bc0188d15cc8c16085e01100159e85b323bd817290b8605c4023ca1c150e108dd6037883b3c1d9c46ca0e92874a46eb01bb0394e876836ff0cbe436f236f91b7e868403430343c0d2806e206e701acc23b91b5208d896d3432281b791b7c8dbf434201a181a1e069406c781b881b9c06b308ee0164d0b2c8485237e88eea3aa0400857b441082490124cc16c28f9197e86ea4376a37580ddc072803b30401cbc44149423b88694469721a100d1006a3035118c78221818688d3e1886222a345a0c021f560c020fbe03f746f4a375077883542343c3584100508da889f046b87838300013f88c7714ba147c868288e140a4147d0705470721c211bac06ee037883afc1d3c0ece7ecf46b98a5d471f0c651002889b41b4d0d140689226d122e43722343c1a1c44da0af404d50236a28f9157c46fe07ff21a080cb88ebf43b021d850ec68dd6037601bb80de2070503a181ca81d2c0704046b273d48da688ef3b750600860d0508236b8a56836821b490d080d0f035181a84096b11f22c4486d3434501a24b40c1804466b1ba62c1f1b7a5290263f1fa73f678300c6daa16d0cbe838021c111bac06f103a681d900ec6fd960a4205253e9306015e7f439020d10e77073f02bfc2c6c1df01dfcffd62dd411e6197c8521028b10c8c3324100508da86ea0382bcfb8200a1bb40e040817445784699dbd10e088d8c842d1fbd46c4519b433e83f745538236a38380e280e36039501d101d2c075a231e047985773f51851f215508c764699479701ff90d0443a7057701354147ca3350311a1889183e061a07bfa1f25135c0857051f21e850a0246a0519a06ca87ffc68e86d7a36d90d08068a034a01a354c6c32f98d248c0e060781e5015dc2335187d468743c502bb809ab179216ac85aa42c002c7c804c86ee8ca945e1226d04d6232c11959874e08570200211b1147c8fff232da15d885ac844c02268113811bc07826192ab8100a020daf436c22d590b54bebc034201a180b000b1f0368036b80dc40dce232a217517ed286ee02a6830b886e00e0e03c4b037d18fe6eba7edc0aee03c14306851f21a080f32057a860d040142e621bb40e04072d072f81cc81d3c43844e652235d11acbb5b23210205d107e0ab742f405498200a173108140415055ba2fb82a9cc7a451f4194c09ab18de7fbc28fa088711f6466e04004236232f98ba4857622f2a1130089a044e023a83cb8080608de2192b0c145c080daf436c21b650d080686068781b401b5c06e2036a837380d3c46011629a3c7d169e078262f1918207d7805d45fb4a19800c1c0c5702da032b90cd88bde08c284b3851f227fc0f12c31d61b80fb4909389ea2147c8fff02c00215c0f0485a962ed917d113fe07894322832b90c59162a147c8cbe5fb5afaf00ba8bf6946170190c0a9a05f046572257c129c066a0efabdb59b8691784b40c28f90a62fd1e0d068689434201a281b5e06d331a70a3e42988401d0ec887664767237580ddc06f18063046c451f232f98b0a846622bfa27fc8b4a45af42c002bb88b4c8504028283edc08e004730b40a10a0084806834342a34390d080686068781a381aac06b203480357c0d2c045321c43127d214c15e008d88cbe62d32140c0a08050507db90bb43eb4dc361834100108d8844c02268113808ea0f2e03c4b164c58a68f1f458f831780af019921f9f219107cfb0bca0b00057a21829161c0f2086450657218b086e40d5e03710fb4c81dc3ffc163ed88e28b8458043cea123888550e2228c1154e8aa4455022b4a1c150e0c870846eb01bb00de207000398037f81cbc0ece046ba2359200e4367216e915810fac85a41f5d046d62af90d9c8ac087d642d203eb952901ba185f9370d86fd100743b221d9952900dd6037701c008058451e21bf23f990b481fda0af10e660ddac02d883d046d629f115110e0087024821a37580ddc0764080390d9c8580b14e11ae88d64e870b14d86cec02d80590705438321c211bac06ec037881c000e600dfe072f03b3811ae88d6480390d9c85bab14e147cc4df433e814c4200e868203b221d991d9c8dd6037701bc40e0006ed038402bba28d4235d529042b289c145060f050cbe6289a18940c4c0f2e03ff2dc3032b4100108d8c505422601134089c089e023a81e140f1a0794020181089ede4123a1c0c32f989e08c0e060781ec81f9c07fd461f236bd0db28684068781a0c1b7e04d6220c01fb9226c07a05ddf0a521ca4c135485ac87a803e981f7989cc079d4247027f887530e22084408d754a410ac8805809f60228b530a1d7a1198881e0aee226a913450f0a07a803d90135a16b41e340fa60fce026b4306865f311c989948c0e060781e5009ad109209aa042d223d8108808d88a3e465f30e650a06050402828141808e0047303eaa5a0508480428057b81a0d0d0a8d0e4344a1a100d0c0d0f034501a380d460d5606d781a401a9e0d5f034b01b4c874498d3467f814a00fbc8501224da12a009d884ed4647845e851f217510c18164803dca26b86122404d2240b123011acc2b2445b0383981ba13ba08da87004380a1c091bac06ec037701c140e86072a21b2047987cb2909185ca863208a7061a131f0c1f0975046c423a828f98192447344f78140486dc1e660845108209aa042288dd42ca147d09ae0f850a3e465f3110513de050104ff9109c88c68cff03ef01e6575ac100108d8c45b422601134089c089e023ac337a22c81f7a183411b1197cc4224281814100a0a0470217685a05084804280341a34390d080d0f0347035580d6406de034b0114c14ac8659432224298236228f9197cc429428301e280fb243825fb70fdad0fbcb2b544d7033fc0f8484fe221510e212d02844a0341aff500d0888d246681aca197cc42346070303c0f2823350c414420860d0cff874b18dc61db0400620a046c8236a1ba92d7c91a646eb012214a2432f9181c0c0f03ca2f3f822601134089c089e87470cff33350cbe431281898189e0662033183cb80f6a07e9026b013e4084443b30b40a1a0d0d0806de032c01ff9876c042d07ef211b5147cbf1a021205a05085006834342a34390d0806860687834580d460d5606d78353c1abe0696035084770878c844002248110c429287c9425a811e886940f7f44d710d590ddc0e0e038681c501c6c072a03a201d6808f2c364051b90e140fa089164284026f9116c095f374f046d451f222590872043807bfa12d020fe848321dc01f25135c309108844356830d028b8264415d815ec40a31fbd0a3e428081ff96e18196228c004d5057710ea90f290e7e28dd0ea285b81aca28b90c1a857c8af7874943342d033b9576b704037b7907c24b040110c264432f9181c0c0f03d021358864c44da87205a0608d88cbe452b214540a2c08ee4332216d88d8c1a0d1a1c86894d7821a101a1e068a06d79b018236232f90a085a1a803228fa1d3c07617877042d0fab09fe21be08cfa16f86de8b40a2bba00541a450d26989b034201a280dc2065a4c4b1883831c831bdfad41a101b5f0c960c1c05093b5343254577063641b5e9967432d21a121a24f0e10ddc06ed7da30a3e42868e4e50a6ab1ab0ee8877990a34051d21a1afd000e00bb4d46eb075d851f21c0811ae88d64228822d809dc8513051f826fc0fa0850d7df50c1f0311a14880a4c04b944af964483223c768236a235961230c92147c850108d50aef0b4db00340d129af04345030b8b0f4100de56c1e650b601e0a8662068948be961f8341a1a250d08068a06d781b780da60659432d261d40bba45728064188215dce7be121e11e608d8862c0284818380cd885b63aa118794254017510c189cba147c89ff1fb5a401d0ec88ece46eb01bc40e00070885650a0f024d04e18236a32fd1c1c0e960824216c40b64172680145a06197c86de46dfa1a101a1e06d0037101b648004188a197e88d648eba1c010e0485c306eb01bb8199c87057d8327a842ea214240da0976a315d0a3e44ff83e5918bc42e54322012a02d9a13b62d0284240341a88dc0d080d56137d06840341bb5a9b808401834212d2a154c2b1860716508b40a1a252c42428a2d028683468721a250d080d0f0345036bc0dc806d30b1106520d7841406051c18003db41cc9dd5411b52cd63baa4377038381d2c0b9642e181711fb442bdc772a428c615c01bb80e650a720dda91a64377038380ecc3d9e219742aa147d0cbe46d7a1b650d080d0f0371036fdb0d427fdf87c36bd0db086d9436d21a100d0c0d0f034401a501aae0dbf035a072bc657410050b98855d42ae2150c0a883c7d176f0abe85030abe849906944c3021a10c2bc1234850e477208da8e0e7fed0e0e074b01d987ed4432e80e01f0e0d288d2f434201a281b5e06e68199424c612e909bd19fe122e43f521b890dc686e6434201a180d140d1606bb035fc1a5e042d20510fbe851f3052c0f7489ae03e1aaa750c3404432038212c41afe86c2434301a280d4006a9025a098fa12dc0708b49a2d7ca30c32f91afc8d7f434201a181b5e06e37fa109fe05ffb972865f235f80dc4066445bfa76b83730664821110494827007ea4b49a1550829607ba60d1908e1245c86e24371a1b990d0806860345034581afe0d2f8145422703e1a110c0c34407046bf235fd0d848684034301a281b5e06a0035481889096804b1131f046c6026907d50dc486e3437321a100d0c068a0365035fc0d900d2f042b81e797edcc20504773040c0fc0bd1f463f9081d0e00870246eb01bb80e0a0713038c81d601d2d04c611ac88b6837f046d4241811085e3e0ae6423ca2df80b80070543f0a37585290263f075f879b976b6fd9a83748d7e46bfa1b010d82868403430343c0d100d16036201b280d2a06c903748215c08d8846d43cf2fdb983ac86ee070701c501c6c0e9603ad104c411dc8483178f8479865f23ffc0e040e9e03b08732911ac88d75dad8197918fe08b60228818a8837ec0f62081816150cc885aa430c02dfc7dd433be1ffe07e045ab0e6000b2c1f860b98c0f4437701c081d3c07610e652ed6c0cbc885703cf30365199e060e207b02b390fc085b31cc0064d40c701dbe43248bb786bb235dd0d7a8684034301a200d280d7e03710345c0db0069906e7901c0245c07c360268518508d8846d5fb7305e411dcc0cc4241811080bf42f1f05732fff508f285c0066781c151c1c87e146eb01bb852903f5803a101d25b07c11e8087008964220105a90ddc0e9e03b08ed6c0cbcc0d9431501838142e05b60cd904014236a28f9197c8e0e038681c501c6c072a03a203a580eb440e4023ca1991146e196f066781838142e05b6200a25ba437d8047c4336300ad102e8451031501519f644307c0872413346bb235dd0d7c8684034301a281a7e0d7e037101b600d4c407009170188d096a04b2097506532094aed3810ae3f6b0f3d0c1f021c85688236a28f908f40438023ca2b3d146e05b3728f0fbe421602ffc7fba1e7a0b44411907df210b00f3c85b002d6016b80fd487e143f022ffcc8c411b10aa80b5e05ab863410fd487e16081103f90dc486e3437321a100d0c068a06bb035fc1a5e41030477211080b802b9a0870ffde0b680c57207b247a82c1432f90cc8864105bf89dad0b2686c0468786c98307016d0567411b5147c8cbe465fa38380e540766207201991199e060e066722b390a3805b3206d8535865f233980cc03f4f45bf276b8e6b073e9f87c1bb818fe732a3cf00a1f08f30cbe433229dad19cc0b7f05bf01f857e9ea948131f81bb80ec23f6639950cbe4311afc9c8de410010cfa0cff0294014a40a54122e437121b8d0dc886e6434201a181a1e068a068b01a441aec0d7f0687034bc807ec06e429b029b814de0538077781e300f1c07aa03ea01f8c0fcc07e803f522d7a051412402c9ef0be08da8a3e42110215c0f3c849002808fdb980e007c36049210e480fe87ba4477826b978fc11b1112c8acf42b4211080b66061e0477215c90b6a0b7e03f0217290e928e9646eb01bb80e0a07028059046c4236a112408700ae74573223b90c3c0b7e024182b3908f285b30382a42902e54110c0c342b9e80d887912d03406a43b69681a03423c58b40c100108d88a3e4211101482d028897022601134089c089e03c281e340f2a0f2f02018632109200b5f7b79094e030d040842ea50139147c850103cc96819ecf9681837521bb50de08dd6037701bc41d7e076603a80ed6c39ac865e5faf0fd8a01343c781f7c5a06183e093635c53ef208010cbe4259a1a710d3c8684068781b880db2ff4222ea36be0e0007088059052608fa922e8940900782d73f6d8200a11b511ac88d74e7abf638236a28f91c1c0714071b01ca80e880748074b01d688028c018023ca28dccb7c11b5147c88ef050fb94a851f232fd7e9e85ca4332814707ea416fa2d36a146460b9b078d83a1838197c8d0e4b2f26bc11a1e06163685062343063fdc82ba217043324c245da3c32f91afc06e20332217040c3015d20b6a2b3e3cf011e60800846c47ff81010080a04060218010c408640434023b01db01dbe0774077703bd81dee877d077f8100811be0472026abfda82dc1aff9848bb4582ea218588de410887f723fce4295048b9289a1b8a129c0c2f0b7806229fb5876e8311a6bc83114215c73de8daf46db21a100d140d1f06af035f80da00dae034681751112c8c2e02908293c15ce8bdf02a6817b9fa2428f9197e8fff02168215c0ef0876e424802d7c0c181607044b214a80a4a0a4f0311a1b610db286860687834781aae0d770367036fc7f021f8f42b4a29dc0bc00bbe053f016cc16dc877942298333c09c20ee644ff8116011ae87004380a1c091bac06ec0377039d80ec8073e074b033390b1885ca42e18aff851f214c4200e868203b221d991d9ca94803c0a37580ddc06f1038001bb40e1008d75f7c8fbe059a8ed527ed828fa7df0235e0a02efa26122dfd67b3c2e5a7dc640ee7ea011e60cbabf620cbd065d5faf065e822b3cfb82e6232fd0c940c9776ad05cc465fa18e018dc0bb743248cce82e623a780ec2065d432f2325c81e4287c29aced61dad4609c65fcfd1851f43afd0ec68dd6037881ba80e0a07043a5f2948200f3ecf451b986982002277d0be0883608bd0a3e450f3f3c8cb3afb49b1241731197ea63f14a407640199c88d6463781c010e02870446eb01bb00de2071c071f01d8c09b4065e516505c442734100108d88a6f029c01e300c30062246d7a1a100d280d7e0477217042b942bdddf4413e430f28cbe434e21a790d080d0f06af01b64309413b67df2235e08720c1f3f1f0a3e43410401d0fd4876443b323b3952900dd6037701bc40e0006ed03840235d7df23ef80228b5948c3235ae8eaa846d8236a64d408ac11e608008493024a184982490124c259c100114de053803f0a186016fe72920800846c42908146011dc8431021908968200211b1197c880e040781134089c3ed7433a8339c0ce836ba399d177646d7a1a101abc051609dd0c5e195d070203993c468236a32fd1c1c0e9603b3011e523d8172a0e00870146eb01bb01cec073e057f858e8236a475d219685c405bb847982e68177009aa3e7203cca33fc0b988cbf5f430fa4d18fe064503c82a5204c7e0bb7481a236bd0d080d5e0371040ed199e0cce42e18fa800f1084a620fb0a3e461b0147030e2867c46eb03b590e0006ec046ba23591bae07063a1d0cbe5f46040e00c46866442ee8b008371436bd0db2868406878620c1b7e32ba0c8405160277235790d080daf036f0188d0bba32ba09383e5703170f45d09c0868406aba1b880d0c103b46df276c865f2194c7c023e5203c4a12707a2e868406af01b887cae103b5f2f813811aae8686036c018897ca6591a1ffe05dd03190188d0db28d0f02168365c5ab440e10a1206d84bb8bdc59ee20cbe82e6232fd7c063e185f160f8b918fe3e3f046ba1c010e088dd6037881d340ec8076305dba19245d428b2a197cbdbd422c01a101e3e8d5e0371013b9147e05160306019910c468c5f02da01b613d8219b208da9bad7b990a3e42e62a5204c7e1d90583c82edd612284551139219380a5a08d742e181c010e088dd6037881da80ec655620b988cbf446b21c010e088dd60378839d81cfe074d03b201d8c176ea2ca4637818e8199c8afe0324873e87bb819760b98bdf3197f067e029101498245c86e24371a1a100d0c0d5606af81b747b8a07895ee884ee8808af6480ddc0e0e03b30f76411ac87004382237580de20e76073f81d340ec60afe05dba8b290c980c6f0e7d01975199ca42745f30170c59f411b5147c88bf0230811e56122850e029696008236a31fc0c909bad058f8909d39949cfa0e6b01bb811ae975f23bb3dbb09bd0a3f028b0199120708630036c25dc44dfc36bc81a41355edd42efc4dfc51717b603da01ec6813e5ed9c3c3d135c1e223776bc4f1ec60799851f219f40a6606820803a72450f32a94802e6813f80f209b434e0f0614c0cb298c40dbd05cd7b39052877b1046d5dc50cbf9ecd215d9ecccf635ecc413e5e56c51717b280799427f1b818211013e5ec64173108b01bad446ba1931261414a1e7ccf450377685dc1eaa0f5541e3ebd70081a236bd0db08684034301b880d8a0a7e02c1a16150b6605b40315040ed3d4010c8437703a580b948b7e028b1d96863f8ede908da9cfa0e652735811ac88d74377066200c180a7e070701d201d2c06234e8701b610d0c06c502c1a16cc0b6805ca481da122019cc2e3e7970f53a1abc8d5f434201a181b5e06e37a3505cc465f2ede93310060c0311a36bd0db086d9434201a181a1e0d3f06c781a901aae069e0c3caf47d18fe3d2d05dba1d354c7e0dd603c821c000b2a88d745bf811600cc890b30f130a3e4324813b9094c0513051f81e2130fe18ef03c4a3c3d0c7409ae0b1818698200a11b539f41cca4e6b3d018311240e00c3040ee1aac0daf0b0804e085eb017347a06868406af0363c780a1bd64e8e874900ddc08d6446ba38383a1c079042a69b9e86d786f1831141bb811ac88d7470701158115e0479445f0817833f033fc0a44052609172ef610f3286e24371a1b910dca868403430343c0d1006a306ab01b101b5e0d5f036e81b480d443cde02ea213b117bc13ba0b9a05dc1e5f03c7d147c8a7e03060160d0b0a862042d9818a8177e0632030d043210f1287884c7781bb81e1e84ee439501d201d2c050d04d7019210b9485354efd82c7d95741088797004de03c4a6eb518fe13ba147c8499024e024d80f128f0f422c018e80a1a08d7493984e8851f2f0901e3ebc741deb0f0e10ddc06ed038101cc81d3c07611e4e233fc77b087994280bc3e851f2f1dd791405d4436821b490d080d0f036f01b9077b2850104ff81e650f128659432d218b1ded417310bb80bb75e3e01e6537600f1e4211010052d88bb5b02a3015710aa0205e147c945c44ff81e25093861ee78ea51720c84620e788cedea147c8bd61e31a245c0920053008242ef6031908e0e4348a626c0ddc068403cca6f591abcf0160b98bc2e1e1c21bb80dda0702039903a780ec20bb75e25af1501e3c9bb01e27879982a28f13c0f32bb5b0211055d825401910374e910e0cb3145c5e1f01e6578840f1e5ddf0235d11ac84566d6d3c3f03c821089cc041531e1d4108811ae845632873b5b0cbd3c024321bc018236a32fd1c1c0e9603b30432d172c85b802dcbb889ddf3be8851f233fc245cbbd843cca1b8d0a02068606af81b21e09428f977aa3bd60a2e2f03919fe122e43cca1b8d0dc8850103430343c1abe06c803690175117ac3c101db607908236af03465fc1089e024f01437ac86ee070703a580ecc10cb4c420b96863f9c0d9e000efb9dbd4eda82cb4471032cc28f914be050104ff872450f328789462f019690dbc8dbe434201a180da00d570362817513e7e26fe77d007995deda15e0348c99922225046d4b3e059ac775488d7446b21bb81c1c0e960865a2e5911fc048808f30aee383f064220770aee38f1052a1de5122e9ddb0a3e851f21770777207905ddb061b814fc3bc84295048b976f206e248c598c89ddd81e6508443b7a4a2e228f90b9885010e05a98fd3e1c100510bc085f102f062d1db6865a851f21088776a849028b90a3e5dbd2ee1c0f32bb98053f051710a023b791dd421bb81d3c076176cb0e960865a2e590b660b7e02c1a1b110d8a868403430363c0db0060c02ca230fd15be188e147c966b4280945c8236a32fd0e9a8e9e46eb01bb80e920e0e03b30432d172c8b7602dd0433023cc33fc2da68645036f236f90d08068606c781b140b2a859648e522b788c8c10b478f428f919fe122e43cca1b890a02068403620160d0b0a85b3031510da888811ca82a68703118fe6f720950095f02ea218c8270c173176b61cca432f215710aba8bee02f40bb7830d01298e63c58a82e641001084c6202428c860e360f0bb7431b0cce83bca1de91dcc8c5e03228caf830007fe830007ea865fa79cd0b7c8665033708b283294dfd40af004014236a28f9754a079903ef01ff80ffa07b603c081fa81fbebaf154a40ea2075e804794382a1c191c1c8e0f46eb01bb00ddc0ddf038001c580e460728073701ce00e9206fa038881c681dac06ed039b0235d11ac846302310205d115c0411020a8105076108a57026a828f9197e861d0899a1470199c9de803e02131519be061121850a3e429aa13587606bafc22670cbf430e814490ce2067005cba58042be428f9197e851006672170c111c1ccc430ab50782300235972161c0275dc2d6d026a9d4a8200a11b5147cbab61d60011e50e0a870647072383d0e108dd6037601bb81bbe06f1038001ca00e70074906ff01c680dda071507670235d11ac8535445784068102e9d98020e01354759207ca4851169b851f232fd2ee084cd425b21440199c9982067b0b968c9aa1bb80e280e36039c83a580eb410eb426b065c8899c11b52eb6046d423ca1c150e0c870846eb01bb00de20749074783b38754e34aa226704d31a5507ca867f8e4bd0b003a881d4ea3d380faaba891f5d04005d472124809260494024a83b780f0807b003d983d590f5a85a60c16a2938c17ce5fd751604d574f90fbe42d307e182d3397f8236a7274730087004381237580ddc0705039c83a5821d6b9ff08f304014236a28f909fc3a0f023ca1c150e0c8e0e4707a1c211bac06ec03770377c0de20700039401ce00e920dfe038d0393c1d1e06ed038a83b3811ae88d65cc001160115e39821cc204068102e9d98041701070747a8b6f02e522e5d655c0b8f429aa3398141c19821d23a16980ef407907449046c478f01de00f9887c54cc90186808862dfa423716fc9d1601fb10f9886451d0b828f90a6a8a3e465f232fd683699920288032b9199c862c06733139851f216980ef4079003e72e85c744634230a6b16871f1d0a3e465fa1874742e05354288033390af80b964b43833d809a03e3a6954051e5957033980b94b13a42d981425cf8428f909061935437701c501c6c0725039c83a580eb410eb5cca8c6ad141c0a571cff21710cb9c28f9730439841cf1a61a50a1a05100673079e10b6639f21cf807cc82d301f3973d80623431121838f50432f91b5e86d8434201a180dc40dce033221839535c11b1197cb9be42d301ef50ef40790060f8188d1b5e86d8434201a180d280d3f037101a901aee08ee443b025d912ee84b5430d0e7040a2487ce4667816e0093a066442e5228bc16fc7da6727285b302ab056a8200211b11e3c077807bba1fb1183e062346d7a1b610d080686034a034fc0dc406a4035a835dc11dc887604bb225dd096ab9a15c9ca16cc0ad4841002f00541865f214490f988ccf02dc012740cc885ca48cc828bc0c820b7e3b2d0a3e45b7878153cf085ca452b8333c0b88196f1cc10b608730c85a607ef03c790a2c1e400fecdafe1fbc85a60fed07ee42d307f5881984019c9b013f809aa39721cbca1f65cb04e5d90f281b760fdd39461ca403c785c421f3208008cbe4537029bc0fa407e507df22ab9359e8d6f435ca1ae90d080d0f034401b880db206e030330abe0200a11b5729e04794382a38391bac06ee038001bb411ae88d644578205d08c430a81f5d061d0c9aa1bb80e72057c21d732ae0a6b16d30feb2d9036ed196f0b95046d422c0235d0e00870246eb01bb80e0a07390875a11e572728b6f47e90a3e4f3c22878f02c32f90ba40625031303bf81e5c1b121fbd0400465f2e004722885d202e9818940c4c0c4e077f03f791fcca751032b21b791b7c86e0434201a180d100683036281ae80a78058545572106581ac100109fc390c42490124c1e9c07b013a9982d826ab90a86eb38388200232f9706e38ec16b68e3c914dc0a6f03f283ef90fc087e1455725c581ade86ba4311a1a100d1006e20370019690cb28668307b2d894dbb03f5d0fdc17160f7b9f3a8200a32fd163e29481c61843ad30dc06ee03810235d11ac8451045b011883a1c88174382a1030115c0411020a037580e2c074905cba2e590b6605c306672333c0ce20cdf02628c74847e638c61b2f28518834410010a7031cd0f7504004200a11b570708dd6038001ca01cdc074203a48235d11ac845102300118c08c404794383238391c1e86ec03770377c0df40711038d01d000dda0e77038a81cd8102e8afe0206022b8082204151c4ba29b80a720fbe43f023e5d169c7cba08008cbe5c1da9cb070be8b4e03bc81f3570f8360f4667866483d4021460311210251b5e8a97034201b401b5c06e21b5c019910ba8864203170cae851f232f9197e888e0b652e1b10a380cce4667816e839989601430c030580cc898fe0c470a3e42e6214d53998861504cfa1341096c84bd04af217e02c028bef708b0a3e43e623f5d0ef00c5e0cc9032b918fe064203220e0f9111c3844029aa173139988615030d01f15133e84d0425b212f412bc85f80b00a17202cf428f9197e9ccc430d01f150a38854e197cb60f4667999d8dbb01f310fdcb886705811b608da8ee703e901f640faaa74e1c0d2e0a411ac870046eb01c141c2e381508f304014236a118008c404794382a38391bac06ee038001bb411ae88174228822b8f7f4b6250a9418d9032ca190cd86c10050b98846002e2023593b06870046eb01cb81cec0e7f03ae82bf8167c8bee1c02210782a9428f9122c90a563df0400423622038101e047503ca03cb81e3c8f1f45a7013f809aa6e0a0800846c42aa0dc6d101c080f02268113808ea0794079701e6519fe09f602bc0de6c1e3e84d60cc90df7d6e168af76fb9079056298707832cc11b56f3aa63f14a40dee011ac87004380a1c090e068dd6037601bb81bbe06ea037c81c141c2e0710038981c640e380e76073f81d740ed40dee0717038f80e48074303a881ca81d2c0733191b04798200a11b5197c84600231011e50e0a8e0e46eb01bb80e00074203a481bb411aeb60f440ba333c115c1ea003c4a188918bc0daf465721a100c84611a0f20ac532da704014236a28f9197c8cbf42c00dc5515ee04d60c6c8b8106ece86ee037681c08326a08d7446b211e508b008af0382a1c190e108789440ba37580dd806f10231020f80838072803a481c681d1e0ece1b9501e410f1086451a550d2a109a08cae429aa14400c2a062c06672188919cc7a8608da8a3e465f232fd1bde0df6070701c340e280e2f071b01c940e540744074b01d680ecc0ed7023cac6ad14ae372a03c4265bc2dd205ca43388333919cc3740046ba235908b0046003c4a1e410c8a0cae43163139838021c050e068dd603760377c0dd40710038e01cb81cec0e7f03a681d741bcc0e3e039f01d441d6e0733191b02bfd8b743ffc0c340443028a018891b5e868406a703578398e84ee45ef019140c8405a93687370042e90174c1dfc07fe467fb70e8875a1bb80dda070203990235d6d6c235a13ec277d519a06de8200a43ad30dc06ee06ff81c081cbe0732046ba23596d2070120802846d451f21731197eb6860875a1bb80dda06fd06ff81c080e5a0e5f039903a7811ae88d6445b0dad86d2ab690040ba1169117c0462041f8107008f2855c455b21c191c1e8708487f217900dd80ddf03788295c143c0bb7438d01c541d9c112a066722f5809aa32450673015e06d7c8cff1ae18ca8409fc36c54b0434d89ae106d0d6d8285a46d7f07c6485116819b4b0f8e83ef01ff40f0207ea6d57062248c91f698322025582f84100508da88af0c9a8205d08f2883f0382a2ad91bac058a318b04014236a28f96d2ab690040ba22f8107e041c023ca2ad90e0c8e0f487f21bb01bbe0a57038d01c54225407ca430d1ccc9b48010050b988817441facc78200a1028082a16c4055b2154d08c004630e87261e8b57c100508da8576057b8ca4411ae88d64228822d86c1a8b1f02300a52008c404794382a38391bac06ee038b01d080e9206ed040ba1030115e0411020a022b82d8c04d51b07a333c6cbc07de03fe81ed80f0207ea1ac135b08200232f919fe363e1b1aa29b80a72077603f281f811f2e8c5e1b26819910c8406180c278cae823621b890dcc86840345034580d880daf0697816190c4691dc02da815983c0c23ba147c87d6595aa9de90a200d574262a1a18182c47a20800b62c42490124c092a0ede03d32d3810a1087ca48d2362142e6869196c488644167c23179b1143ffc5c0816a61dccd6c2197cb61943bca3b9933101992062f09db033241001197c965e0cc4010250cc8894f0321014582d9a277e197e85be3017046d451f21731197eb4395a542d4ac6b18192a1acc0d6b5115c04d51ad7237581bee071e039401d240a6a851304878147008f28706470721c210dd806ee037883a3c0e3a0e9e07670cab8199c85ca4667819b80b661102424c81280176e8bd61aef013e5aebc33fc0fbc07fd03db01e040fd4165e2d0335d103ef01ff40f6c078103f535b09ae10d70c6b928f4e07d721f5931b205a42da504005adea124c0f5a87ac42d2182d9aa707e083faa473558ac06d9432291f79adc01fc10c8a313a4f50231a9ad7a19086b621c1f432ca18b42322444659a81ea03999199d197d1d9308db04014236a28f9197eb56d4487822f83bcc9e05429aa337c0e50872946eb01bb00dd40dee037e0205d325c0414098b046d451f222fc0a32462208008a6e029c81f850fc08f97462f01690f96c28f9141c0a5702868144009aa16c61a700d4c009d2d60619fc851608da8cbf5ab6a1220117c090e1aa8237580e20071903b201da8199cb507430a8d5b80ffa078103f51ccc867fb5628200a11b508f287054383237580dd80df706ff011690814119608da8cbf4244022f8121c355046eb01c400e32076403b5033396a0e86151aa881f800ef2d2b26a9cd51a0e84074963cd04004537814e40fc285a4032285b4d2388165a6a7e877c03bd23b9959a819920ea898a79a9c017293cf087494377037580e24d4d262b6874246eb01c400e32076a1a83a1855a55c1f791f5c87d6467f81690f7f4100508da8a3e465fa1160115e350342440243c117e08be04870c6ad326ab4124b840205d141c05100377016cc1bae8cce471b03b5c0dd80ce6038885b1809aa35075a700185469b03507430ab4cd82e6213410cf88bef12bd04014236a28f9197e84794382a1c191c1c870846eb01bb00ddc06f1039401d240e340e8f037683b38102eb4aa029aa5dc1141c0510030a85b18199c8ce6067b017290b6634e0026a8d361a66c100109240493024a81e9930f284de4bb8869d8236232f90a08050503ef23eb919fe06450311213b9221a36be0800b4bb4537814e40eec07ea43f0a33fc0c8a062246d7a1b610d080686034a0925d0d3011dc32710cbe5a5721df00f02877a4773233fc0c8a06224cc9032b91b5e862c234134ac03fe9ccc867f88cd4311428f9692c32fe08da8a3e465fad251684631ab023ca1c150e0c870846eb01bb00de2072803a483a3c1d9c0535428e0cab8ba2c11b50b988cbf430e8d1bd0910090f04870d1e5684e05ca43a4a1d291bac06ec037501c4c0e320758039205d7c096c04cd42892267d0bec0665186f0a3e42e6232fd0c3a05354ef321ca10cca0dd6038998e08200a11b5147c85cc465fa187408f287054383238391c1e870846eb01bb00ddc0ddf0378837dc0e1c071e039401d080e9206fa06ff01c681c9e0e8f03ac81c740e2a0ece025b0d0fc0a6a8519028e0cab808ca8cce42e52102808381e58433704409186e85d509470a3e465fa295c62b62dc0491485ca851f232f909ac31a619228cc5d141c0a571a078cad4684632a11a14233fc66a8860918768f7e83feac4b998eac56d2ebe90150e850cbf422c0d06d326ab4124377019c40e4a144a08da84794382a1c191bac06ec039181d241d1eccfe08da84880dce19358236a28f90a1a051019d9a22bc67d43404023ca64d50ddc79e2080285cc4382a38391c1e8dd603770377c0dec070e038b01cc00e7a0755075b01bb41cee0715040ba2bfc12dc083f186f02add162e85e30c7b04014236a32fd0b90058a19e6811e50e0a8706470721c211bac06ec037701bc40e60075903af03b580dda101a07670205d199c883f19dc02add0cf891050ca3040142e6222fc117c1935440ba1bb80dd48dd743ad03b5c30d28dd6037601cc00ebc33b8033e2194517dc1105156f05cc430e81871220a05f5156f04014236a17310c3a339658ada1d090e86874443a2a37580dd806ee06ef81c140e26072e039881bf40df007180757811e512dc045a4c97022f80828041566fb04014236a17310c3a33794244022f83cf085ca437701d250e9486ed072f81cc81bac06ec040ba1c4c1c5c0756020881050082a096e0261218490baa05e2629304014236a1731197e861d023ca76f90e0a870647072383d1bac06ec03770377c1bee071603a481d541bfc0711039081c740e2a045a42e52136412dc040a0208810500cf204654261213d10c2485d5095d046d599d011e50e0a870646eb01bb00e46074203a483a3c667e2c4956280c56c0b948b8f46730c74c3686971033170cbf422c014490cca05b8281f046d42440ccc5326a8458037701c941d2c17440a250a3e5624ab140664a975f450f01ba90dda8dd6037701d0862b679e2663a05ca43a521bb00e480512466785b1984ec32fd0ce2315b428921d190de21c9a08da8a3e465fa64a865e4053548dd81ca10e52872a46eb01bb00ddc06ea038281c4c0e380dee037e038780eac04794eab825b83bcc9e0558d585d7c09b40ccf0337016cc614a32a118e90cad42d8cc29a08da8cbf42898243c08f287054383238391c1e870846eb01bb00ddc0ddf037881bd81bee070e038f01d080e920755072783a3c0e2a0ece04b70cab80b9485b318528c748656a32b642dc01160199c8ce6192b0b12d19fe2e3459622c4e90a120a160f71313a43070188d1b5e86d8434201a180d540d5e06e7019b10caa062c032a18879950b2ad8236232f90a06050603ef21ee519fec3b639f832fe197e85b302df219b8614a066506678c7480a3c9011027885b19853c100108d884310219010cc08ec077c03c0a1de50ee4877a566a033fc0c34172a0b8b06228236a28f9197e87004380a1c090e068dd6037601bb81bbe06ea037c81c141c2e0710038981c640e3807200397039d81cfe074d03ac01d740ec8076a06f3037b80df80e1e0717038f80e48073e03a181d440eac0eb7039503a580e66047942418c8d815fe04d6192a077990a6a9e05451b816cc19be096e18598c91463dc8781467fa3f3851f2283814ae324818ad817293cf08b7e0cb7814405c66324563dd319318d30c90d0f6c8cff5c6f040042362c7b90866047603be01e0519fe30ed189881dc56268315630d30401451f232fd08c005c402e52c7e5635685b80ba883339394eb20e4b748205d115e0546190e066c110fe850d025e0c8746434b2103af30c9e3ab91105054f0ab782e6232fd176e99b04250812f012fe05ea42ac0168512bc0678099d040142e6225b8111e840a0e9ca2a7c087c064e064f02cf9176e84da02c401624161e0ab742f281788139e04c20a250a3e465fa2bf83b06b15b02df22cf90a6a8665054f01468328428f915fe04d618dd8c795146e196f029aac56c2e5411b1197c8cbf44b70c69863981de64f02a16cc19be30b318e90c62d0a50052318e9a141861da1ee613ecb12e197c860803fea3df919fe043941150a3e465f2283814ae315b02e5279e116fc0a1e18df8b8e8631689f662d507d903ef2c41909f83e5a08d88a3e465f2c64c634c31ab45070295c6352850603ec81f79620c8cff027e0c3b5868c77990b707816147c8a0e052bb1a483f5233fd54ec11b1197cb19646070303c0f908620484f8110c1b6c88ee48ee01a2808705bce6316852818ad1df3851f232fd146e196f0b74814d50b94867162dd0401451f21731197eb0cf45070295c620c316518b5219c40b90315b46672c5b9117c16e9048b225b85896841e02868c378156e84d908828c458176e85e30b1d0401451f2205d115ec54e147c85ca4f3c265bc0a20b12e147c8cff18ad0c56c0b949e784cb78333c0a200a1e613f1ce9197f0cbf58988c4d0199c9e784673016cd8a4415180b1cb14c031ea143409c8087f082d05cc42ea8178c0aa62ade0b98b13a43070188d1b5e86d8434201a181b9c066c43150620d0b1c8bd64feb0cbe433221b893310868406d7998b865fa33780ce21636080285cc465fa1160115e04d9040ba22f8622c05124667833780ce205ca458ba2df80a8a0bb745eb0c46d197c99882cd90cbe4cc4019910c841ea03b2d0401451f218740a2018694c1e279e10b8a0446020f010740b140ab744f3844140ca275320802846c465f214100a0c07de47d7233fc31b230d803eb2c3b40f729869587621714115e0817445f02459088004460b0401f09229e188a0872823608028a3e42868144030d285c51870a151861bc88174b74896e82c7218a80c8a32ba0c3a054602a2810f80c2404a409850a3e42d2019650cb48643062f063f41f2c850d0f73046d451f232fd3bcc85354f02a333c0a26051a024505d44146e066e066f8136812dc30b3185c21f590fbc8fae467f816918544c29c5896ac5004e7033fd857c100540a284c14209043e8236279d130c01f00447727d310a107d2631b25b4e614a30a3589720514b60843e867f8c2612d8208ae16280b1253ce898ea48c887c010c1a471a087c045a50288139958a004a342ee1e748236a32f911de047a1750219f819fc0cff0291014980a500529029502bb85d7ab07503cc81f780ffc07fd03db01e040fd42eb40cc9046d423f0120411febcfa5d7caf1f179b0bd1c600a301118340c1a860cc8efe17f18fde876f0bf8c7ab41dd85fc63efa08d8846d42e6232f9605a07cc43ea81de00cc886e2437221b990d080d0f0345035581a1c06d20697823b96090862a17f78235d08a80456023f03f5d43b006326077046d42e62c0e40fd8a94815b68bd9508a20454023f0138543b0049c05dba2f582ea410010b803033581a01038204c11718174100109c28937022e810250888bdba0800846c465f23ffc5fc684310219010d008ec0472033221b890dc686e4434201a181a1e0d7606bf8367c0da4301402ba22b9d0a94170a185c061e086005d4820022038101e0f2e081da1e250dc486e443420343c1aac06d25ff90455046ba1c010e04afef46eb01bb80ec807395fbb046d42e6261fd315c862a05df8175117ac0bb757f78235d08a8047e43b107004380a1c090e088dd6037601bb80de2076403b403a580ec6bf665f042fd0046ba1c090ddc07395b090a3e465fa143818debd420b988cbf516501971176eaef3084c8965c3186333a08d8846d42e6232f908a20454022a823f808ac047e10ec02edd17ac2f8e17d6214141e9c07d207cb21f59489e2fb9431916e784dfa35591aae86ac434201a181a1e0683036801ae00db006bc0d5805d4865f232fd5f1c0664437121b910d080d0f06ab034380da42f9957c9218a82190a2ca4377074dd0cca76ea0f4c0f9703e721f35498205d4429f190e82002138509242f292d370cbe431283138189e07d047f329144137e86ae4345036380a78161608da85cc465faa52056da2f65422a0115411fc0456023f087604ccc0bb7464b88b293c46866d033289245262c11b1197c86644371a1b990d0c068a069b034bccd8c28f9197e88d7438021c050e04870446eb01bb00ddc06f1037501c280ed00739074b01d8c3020053557a7a2ddc47f6333a08028cbf42e5274dd19ee23e8152907011262c32f90ba005d106070303c0ef8079403f725c1c3104235d0e028702437601bb80e140e960c0804828236a28f9197e874d43a7298fc1bac06ec038001ca00e920e8f0e8008d78200229b814de07d21216089143f0c1e500f1298ae4c20903b857b8bc310e9a874e474f21d411bac06ec037701bc40e00072803a101d241d1e0e0e03780235d3a16235a147caee5438021c050e0487034382273e91bac06ec03770377c0de20e8e03b201c280e58072a074b01ccc0ec62ef3029aabac508a8bbb608da8a3e465fa12040a2211f90b95046d465fa23f808fc05ca4e9ba19e44c86752608da85cc446ba235908a808fe022b011f843b00bb743010bb4d1bac0e57039803afc0a9220c00cbb0401465fa1ba80e0a0e8e0e870205d107c083f176281729171e8cf6033ca12583a523a590dd806ee039601cc80a922ade3c5090661ffe07f903fd03bdc0f240f5f03ec01f90245c86e4468783438b40c1005147c85cc465fa295c0cf40cce506482edd45948bee0301031b80cdc0ab75065048286378cce8236a28f9197ead8145070295c08fc048102870287c0a2208ff0f400235d0e008701438121c0d0e088dd6037601bb81bbe06f1037c81c640e680e76074701d340ec8076a073781cf81d6e0739074b01ccc0ec60cce46730b74d0aa804d602bc032fd1ffe2e5b172521f615cd685ca433c9cfa87ff83d380fa407d843ec81f791f2c9810027e02bfc1f5cadfd0c6c81f5918bc05a40cb50cbf47ff81fe91efe87d04c080172915fe07f6433c873e8183e2dfd03ff23f9909f805a431ef0cbe465fab881302005ca457f82df80cf20cf616e0073e8553a2e3316fe8b8dc5c6c8c0e0304040bc3e44b6303db4b8d158a6b1425c5ab8960800846c421a01dc50ee48c1f205f079943c823c3d0f1087894cc90587009f8633a5896ad9203e0ab11c3dc46648fa643ffc0ff2079207af81f900f7c8f9e47ff8157833242dde07fb213f03e98ae02458f8b8100b528cbe460f8188d1b5e86d8434201a180dc40dce0ed486648365266406cbc3ffc15fe07f442d201fc50b18858d42a2863d8200211b1197c908b084f8186811dc86224517011141b5e86da434201a201a9c0d7e037101ad009928664452b218b009080cae42baa2f780b2008370a9d05cc430e873e90c920bb7484c8180c0cbc85e802b7015f42aec3ffc5b7e981003fc81fe81dee079207af81f600fc807be43f6a13500af20fff137bab7010c2a1af020d1196608030fff057f8b64c0ff207fa077b81e481ebe07d803f201fd10f7c8f9e43f6a13500af205cc47ff8b6890b4c05a307fb21fc50b1a863805dba19240cba85c6220b0fff16ca03fd90b9885c602a50b6590b1a863805dba44140c9219761ffe19180fe304fc34932d843c5118d9027e1f4c83ca01e650f1284fc3705040042490124cbb641eb40fd88fae03fb01e40dbb41874157c15f2085a1de24838a69515e38b1155aca2d6d422b016e411ae96b1438021c051bac06ec073b01c280e58073e075b82bfccab4b5a41fdc87ec45a707f096b303f7d0b463f9e0b4c5b0259e02c53162b0b3505ab6ad1603d681f841f5c07f65aaf07de03ff01ed80fd40578026b011b5147cad4a447f0235d0e00870246eb01bb80ec8072a59ed046d451f21731197e861d168f22bdc5a4a2cf5029aa1ca10e52872a472b237580dd806ee037881bf80e0a0713038c83a381c5c0756038101d303aae08d7446b2172908ca847d05c7a33d80cca177058e90a3e465fa1d913b788dd6039401d24e7dc28f93c5e0b97429aa1d250a260dd603b22ce682d201eb00fac07e007f3013580af0046d451f2b3dc5a0488fe046ba1c010e048dd6037701d900e542c720a6b1d37437701c0811ae845503e6a13e00c8a2cf44316066486574333d67a414d50a26b39a197c9eb9432181904ccec11580b7208d7438021c091bac06ee074703a583a9274de0802846d56390235d11ac8454022a823f808ac047d045b0b14c58ac2c89112da20b8107e2cd143c0a1de50b481dea599e23671fdd0a3e465fab2d10a380cce46678b3110c8a7ae60ab88ab642f2054983f821f3918bc09f613e82173408008a7e0306059780c468409436c212780d0c06d53619236703f823e390f9c8c5e04fb046c1594c2c814667829fc4fa0860c024f18a882e6232fd0c3a0af70865a2e5d0ddc074943a52387c0e640dd6037601571156c8713072701cd01c5c0e6f03ab0179012dc051e42af019940ada84a402600613851f232fd20348a360377033390e900e963a9305cc465fa1874199c8cf702e521d250e948dd6037601c4c1c5c075604b705ad1628411b5147c8cbf438021c050e049e5446eb01bb00ddc0af7038983a381c5c0756074b07524199c9d37428e016cc090005b904b70814447e62c53162821ff50fea85a40fe50799478fa16903c84b125589685a407c72b11c3dec1f29588e1f020f7887c642218427d5a34100508d8846d451f21731197e8fff03fc81fe81dee079207af81f600fc80ff643fa216980b4807ed43f8a115811ae87004380a1c091bac06ec037701ba80e260e7603b2037981c5c073e03ab03adc0e540aff029aa144c57920aee16008205d08180546026a816310b1c848002de818a8082c8cce42f4814700c7a8f8f44db0427c236089f60322823b909521cb148878cae84170135808d8846d451f232f9197e8fff04fb0191457988ce60332814701f1e896e084f846c111dc845d15eba120040a207be460f810e80c468daf436c21a100d0c06aa06af01b880d4809df427721991201484aa026c21868c52c16310b1a85450315018f5195c89b6036f21a100d540d5e310f0cbf46672333cf5cc15080b78163208028a3e47ff82c7c4c7e294815282118808c62b2315b6814d50a262baa03fc81fe81dee079207af81f600fc80ff644fb0aeb0102eab280e4ea6b3826a82bb95c4c32fd571c8454046ba1c050e0486ec037701c280e7c0e9615c92ae6516ee05b90667219e958cc1005090485ca4209816700b34058c56330cbf554e2a9480cf4333a197ea71914622333916eea3da197e8fff022a0235d0e008dd607270add81f1e851e4673019e85538855415bc016a50b00ada20d94a0b81b2f0a3e465fa1470199c8ccf065f27ae50c840644333b072a5389a1bb808a8070211af0a3e465fa3ffc0a262b2842060115011ae87004380a37580dd8071c0727039d81cfe070a0717038f815fc2b3807c7a1470199c8ccf07ff8ad140f7c8c1f0311a36bd0d0806940b390477158dc32fd1ffe087702412337c40b004c547cf2126418bc27d0453f018313d641731197e84c6028f233980cf40cf702cf22a78176e85dc0cc90aab539968c5703220cae865fa9c6452060cce54a1a8c4839c21ce51bac06ee037501c140e041d0e11af0c1f021caa6c851f25e6515ee05761582a14704e32aae6426b0aa7408180b9f02e881df00f2805ce05cf047350f9091922c630cbf430e8333951888b77022a0235d0e008701438121c0d1bac06ec03770377c0e38070a03ab03adc0ed00e96039981368090485ca443b847c8166e2763030a018f8339411b5147c85cc465fa33980cca051c138ca135808a808d7438021c050e048dd6037601bb80e260e76073f837981c5c07560e9ba25b80b660480102884e4947e60a9e055782edd082c85dc024c8aa74557c2aba4b4907c98236232f90a06050640310400555b2124c2ed81eda553eaaad42218aabc5560aaaa3bd31de80f79079955550f1f865f219912332611218ae060e0311a36bd0db086840343034fc232a8dce086084b483c4077a07b7c46b83e1c11b5147c8cbf5535219940a38271942060115011ae87004380a1c091bac06ec037701c4c1c5c075604b709be13ca89d3742bb016cc090005b905bb081444e9c272c13a88a6f909a623f30899a9d4c4eb20400484f85b281e3c0f77421c8477023608c1f04178581c44b418b0336432fd1ffe0cce54622115011ae8701438121bb00ddc070a039c8a9480ff207fa077b81e481ebe07d803f203fd90fdaa99c05a707f18f2a22ddc9c7c28f9197e861d046b21c010e0287024381a37580dd806ee06ef81ba80de806f9038801c4c0e32071c0390039381cec0e7f074701d600eba070a070f038f80e58073e075b81da00e540739074b01ccc0a6a851314d3279510aec29ef150e8333951888b77022a0120908782a170af90cbf4332833dc3a6e8b3f42dc8afe8200a1731197e8cce546222ddc08140454044701209082608770209012d853fa05a053b182add15fc8bb7458f22f9c0be2063c04cf013650a5c17310c3a0a9e05dba30dc53e4051e4257013d909b28c7709d10a3e428c825784cf410050b988cbf430e831fc0cf40cce466782ddc0b948b7e02cc82cd853b484540241210f00826057c455ba9d8cc2141005102ea9d642aa28fc865f2a69c4e9c272c13a88a6ed08aa29c7031f019c9182c04d514dfa188d318236be147c85cc42ea819410a3229be4269818683d4632fa0f8c87c545a707ca851f217310904a80b14d8a17540ca0851904f301120210c17310c3a0bb7464f81368094604e502be218f815ae19ca08ac655a1ffe07f903fd03bdc0f240f5f03ec01f901feca99742950cbf46672a3110b7a294f0905055414b10a64c4e32a312197e840c022a0a6300b428cf7171d11dc112d0400451f21731197c8cbf47ff82a78176e85dc14b4233980a380cf707c7a2cfd09a609f6057f216000b5286ca436621a100d140683034a01b882c6286e10204a412d0cc886440255032b90c5872c6197e8cce45c702cfd15fc85bd501b0a3e465fa3ffc18fe067a06672333c5286845414a702bf852a08a9e032822bb83d72851902698f8f85c70b3e826b252782e6216f4501a054605dba2a79470c1d91398c8dd6023101c0046b410050b98861d1491023590e008701438121c0d1bac06ec03770377c0dd40e76073f83a380e7c073903998205d153e0b8e059f22bf908ac05bd140682edd0be40ab742ae215082bec100508da85cc47ff8118808c6059d040ba1ba91bae9c9d04fb037580dd807f143800395c0e600eb603af0235d0ca08451022a823f80baa05f207cf22add18bc27c20a9304014767a1da11bac06ec037501c0480e42ddc51c028f6046b21c05318ca3ce0802846202ce22c98200a17310e0087014381a79511bac06ec06ef82bdc0dd4072c03998205d153e276305dba15240be42ade1ffe0580022b016a511ae96b146cba1b310e02870242bb0343c0d1406ec037701b840e14073e074b012090b94843502cc8a1ed0b1a862a031e05b1865741005197e8fff13f9023590e008701438121c0d1bac06ec03770377c0dd406f4038981c640e380720072701cd01cfe0e8e03a901d600ec8070a071f01cb01cde073e075b81da00e720e96039981d50102e8cce46678a1dc51108b77141ba17290aa80a9f05bf099290b00045602d4a12090d948d97421a81a101a1e0d7e0371288487ff81fe80fc828671fed0cbe4f2a215d84ed6287b5433a198c1dfc0f2e50f1079903ef01e0409ac8526197c8fff06070303c0ff29e54541ba15d80aa80a9f061f299290db2858006878365c2d4c10011ffe28574249812541e9c0f5f541ba1550153e264a42c0016a509fc06ca4342184b82e623ffc508887d845bb87951506e857602aa02a7c4ec6264a45dba160017ac04d602d4a1b2921e2365e0b988fff14048a0dc0fda8b4e03f8a11580b7a280d05dba1544171c16860b98861d05bb879510b94a82a0241211584c94855105dba44e84e3415f20802846d42e62187408fa280b025b0a0544c948551020f01080176e8c3704cf014793a9c84d9463b819c9179e13a232ac859814068658d0c780b1e4339215b0547c44e818ec2c7a0c3a043d0af90fff02aa02a7c4c9485a142c0011580b7a05a9424121b291b2e8684068781b880db20cbe4332213544fe82e3a0a8a2ede323c85762eed04014236a32fd1ffe0462040ba73180dd486ed4e4e833391bac06ee066781c000e600749075b03b3c11ae8451022a823f84f4a07f903fd03bdc0f240f5f03ec01f901fec87f153e20f9e865f29ea0195c86de46dfa1a101a1e06e21391a1b640cc886760c4504d54f630a9e176f05cc47ff829dc22740bb7431f02f5827da9109060b01ef909340a0f0f74013850ba891151aad057a13d4a183009380a7e0311a6c3123361b623d728cbe43210737c332417311ffe05ca4865a2df8166e057613af215502d8c276305dba18f817ac18c3426a830580c468daf436c21b650d080686068781a0c1afc06d003710355c1b2e0dbf02d4a16a94ed6277a13be89dd10ba2077c03ca1681865f218940c4c32ba08d88cbe4281814141f2c8c5e137f0400465f219914edc8493024a984b82ea218b40c8432ba08008cbe4537814e00fa407e507e7862fc2b94173122740ab742f181788c61c9cb04e9c275113aba1fa90fc08b4e1f7d275503db275493a9813553a5c1eb1169c3d5a0ffc8fe645a70fde83ef21f59169c1f564e5a063e0c61a30580c469b0706d7a1b610d0806861391a355c489a91090b6309cc54e680fd743e623ddd0c5a049d050784e185a703c7c0ef25a6e0f3207810b4d8fdf853f1b0c82ee272983fea1fb9169c1fca197ca7234342036bc0c448c2e35a70cbe436801b880dd005d443322185819de9f69399d06102c0305cc465fa9b180cf40bb742ee27108200a1ca120401caa08028a3e465fa9bb411ac87004381237580ddc06ea073b039fc0e540e96040ba14d50a380cf7059fa168515fc8a9f137c216e42e543ffc0ff207fa077b81e481ebe07d803f203e3d0fda84d3223304014236a28f91ffe0462040ba1ba9393a0dd61358a1c000e500749059b8235d0a6a8455047f014700b940f8f43fc81fe81ebe07d803f203fd90fe28f9e4269813f018bc061a02bc066480c448cae46d7a191088b4100508da8fff032709a944d628551054f0205d0dd48dd6038001d2411ae88d6447f02cdc0b940ff643f8a2d383f6c1005147c8cbf5325237580e000728046b214d508c40cf7133a08178200a28f9197e84560e4e8235d102e87004381211880aa20dd60377039fc0e5410d80b430401451f21731197e8fff128381fe40ff40ef703c903d7c0fb007e4026a8953c4b062636531f899984cda86650325019750cb885e305dba75c817cc0535467b899d0102e8462374b0dd746ef272740dd80ddf03a001cf09c8417314866a643032ea19710bc6265f176f0401475fa1d8d1bac06f1037501c1080e411b50b988cbf47ff88b290cbaa3ba0336831bc17cc264a46eb01c000e1c0716046ba129008fa05780262877a03df410050dd40e76073f8205d15fc04620b4105cc464b884fc4be62ede0e9a8e9e43a8237580ddc06f10380038380de074be08028fff03fa2975448668ccf130d298911d7e876346eb01bc40dd40704040ba2359105c08b646cf0fff116528ee80fe285a303f6a18080cba8c7f02bc1eb98200a11b50b988cbf47ff897c44be60bb743a6a1d390ea08dd6037601bc40e00070e038b01d780de008d7446b2205d08a20455023e811841f3c8652027c019710c54066d0252013140f7c849a0507813854668355a0c6c21d00cb9040142e623ffc1d7e876043b1284fc1bac06ec06ef874903a3a074d03b401ccc11ae88d6440ba2edd22740456041f818d80fe2867242d181788156e1fb608028a3e465fa3ffc0cca25c3475fa1d851bac06ee037501ca8102e85354417014701f1e8578424d0fff12de219244b22865d4301015e43f6c1005147c85cc465fa3ffc4b2e08d7446b2115408ac07f142d181fb54b448603032ea19790cf40c9602f4014d544b6872a441f81bb80e642ade147c85cc465fa2edd0e9a8dd6039403ad80a6a8c7e033d065c851f232fd0e049d244377019e886ec28f90b988fff02ea819243ae4065d429aa18080fda85a303f8a11584176235e0802846d451f23ffc11fc0480046ba1c010e0287024382237580dd806ee037881ba81cec0e7f03a681d740ec80e2e039501d8c102e853552b3894703fa41731197e8fff023109558199c866e066f888680cbc8bb75064817940fda84c502bc890fc3df41731197e867a067b874910cba8be60b430a3e42e6232fd08a808d7438021c050e04870446eb01bb00ddc06f1073b039fc0e9a075d03b2037980e14072a03b1814d54a46a5270241294ad0cdc0cce433d033dc3a48865d45f3016790b102bfa0b98865e5165094205dbc3ffc10ee07be42bd1de887ff81fd14a380482443b81ef915dc77a2147c8cbf47ff8944d0cf4051c0e7d03e3d22321fb6197e8fff0667216f40cdc07f1432e28b280b460652507007ed82f2924882e6232fd483285761277a115011ae87004380a1c090e088dd6037601bb80de20e8e03a681d900e140768039c83a580ec623fb47d90a3e465fa87604992866510e0a19243ae41e23429aa11540a380cf7046ba1c010e0287024382237580dd806ee037881c4c0e380764070f038b81c7c0756075b83a583a6e876304b7082b516ec1fae08859e669219a333c16ee04d5497f05cc446b288bc37a01c020f9c85a30f9b21eb4200211b1197c8cbf45eb088bd47761dba045b08b294774066d06378924449248a6f029c81dd80f1807d203f283f3c485887e143010197518fe24974342036bc0c448618033221b8d0dcc8686034501b201a5e925208d8869406c7823b90b802cbe085a922a08028c97023101975102e86021229244d8200a32f949028663077f03cb80feca44111b408178236291d508ea07941213a1e410c04065d4f500662018fe231b2077046c465f291a448d48504028283b9c1f2c87d544fb8180917fc915523441df119b4100108d88cbe522b210c40864077843bd2180833101654032ea1991112c9ea005bf831fc0a42765a485a913615ee077803f72145921f046d87f32168c3fb41f590b463eba0802861d02be21ce10e748dd606ef81ba81d1c0e97040ba64d82e541ba93aec375e183e6c220dd486ed46eb01bb80e000e57073701cd411ae8548023e9601865fa3339458a8766513921bb880d4180913043ef90fc085a30fc3052502462424878f23c7d0b461e4208d88cbe4477214140fa407d907cb288dc26f482ad42fe84d548270a3e4f17886c50a6a84540f2a08d7851f28f8d08a808d7438021c050e04870446eb01bb00ddc06f1074701d340ec8070a03b401ca80e720e9603b1814d53ca8a3ee465fa1994438286490e9ba73e816ec061d0af904004236210c40868208a0ee305cc465fa333916ee23e811f30bb7831b0426433947525192e1cfa271f046d451f232fd4362857610ec08f010cca21c14324875c83c468535422a828d80a3808d7438021c050e048dd6037601bb80e26071c070f038b81c7c07560e9ba25b809b4048005bb08144b20c87ad17ac222f445b08ee10f66885218dc063a458b04004236232f946f484060218810c80866047603be03bf8473607784301076e80cba99880b2a031fc0c980c97044b289c80ef485211162a333c3d40231a0cc904014236a32fd47048462023187318102ea272066721ba91dcc8dd6038001c380e2c0ebf046ba12904594847d0336813140ee28a0f45d3077a4edd08b290a94191803bca16e418dc76fa197ca34442e9018940c4c0c4e06278198c1e5c235f07ef218083b74065d43260325c0feca25b4417010a02d02907f4342a12300b800515022116268200a28f9469207f642310205d09f206ea4e4e837581fcc870003940235d0a6a84510289813b91abc8684029e01b102c2c15280b2c86c8434301a14b4dc32fd4678901a423181bb80e900e9603b315e9913908b15199e233242e801e50239a8daf434201a0cb40c100108d8a30f440781130089c089e023a872450f1284f8024e08c641e3c86020edd019753d401988063f8325c20768790428b02dfcecb48c5c3b748b2a0c540c6e027023c7d0d5c853e0345036382c2c11b1197ca2e84281814100a0a050603e903e5909f022fb07d728bf00faa86020edd0197544688c7f3189054a361b04014236a32fd08c408174375237580e00070e038b03afc11ae84a41165211f40cda04c503dca1268c22c10010802a2c64537029bc0a7222ce464b81188102e86ea4e6b072741bac0fbe43f021c001d7e0aae446ba8b290d708451031501a180d8a1616447e08d742288115912bc43102e64205d0b9490a40dd504f9457f0cbf50902333908ac07644dd108d78200a11b5197ea29c44170205d44b686ea4e4e8325c1bac21204e6b01c000e1c0716075f8235d0948065c4228811f40c54066d0262821381fae87cc47bba1268141e0c1f0f5ca763914fc7ba20802a265464b81188102e86ea4e6b037581d7e229150a3169b83e6288dc080084014236a32fd192e0462032ea19713c4688174301019b40dd487cc46eb085180e00070e038b0102511ae84a4023e813141eee9ea0021d0283c183e46fe197e8455046ba1c010e028dd6037601c700ec80e3e026d0333918de273a44be042d03f6218083b7420d90cbb0cbe4cc401991191c7ae60802881748c68465830c0cef8200229b814de053903f021f85448a0fbe4301076e80cba865e463f818a80b2c858546c7a1a10362432f9155c990d46b7a6b3d0cec4682197e87004381237580ddc0e8e03b203a58af4c100109380937204d0daf0311a5a050c18161f0d130401465fa23590e0087024382237580ddc06f10375039d81cfe0e8e03b203a580ec60817466722ddc0b948b8f464b888590cb88c6e15fd0c9702a885a08200228f9197c8cbf42490124c092a0ede03c203d380f6021f2445b023590e00870246eb01bb80ec8072a0667214d5199e0513027c812cd0d38869e43420343c1abc06e2036c8597c276c11b109f204b3434e21a100d280d5e392505cc45dba84490e9a874e474f21d4116ee0dd6037601bb80de2070003a483a3c1c1c06f0046ba76ac46b417310baa21c11089218d816ee21d00edd065c909f842640ce493ed0767a1da10ed28dd6037601bb80e0a075d03808755c4282235e08da8a3e465fa19943b8a867a033c814d50e548e56437701bc40e04074c046ba23f82e54100508da8a3e42e6232fd323c1e2f0b5f014d5102e9e54046ba235908aa08fe022b0107008c204620865a2e5d0ddc074943a52387c1d3c075c075f037580dd80713038c839381c5c218b42ea86f590cf4194a0b988cbf45dba4321094816ce4336813140cca04b60f2c217d0f2641005147c8fff03fc81fe81dee079207af81f600fc804d510a9014d50e5087294395237580dd806ee037501c640ec80eb703810235d11ac8454022a81158102e857a02e6232fd1ffe2154433285b390baa1bd6433c05dc01f1e90652d030cbf50a60cce90812115008aa045602bc084cd199e85163a9c147a085a1fb608d8868c034b1e0890a18cbe865f25a051a1c9ad135e108d64e8706528200a3afd0ec68dd6037881ba80eba0704040ba235908c404610ca50401451f232fd1ffe2120428e019e8422c0f8f43f6a7358102e882e021411b08301019750bf28ebf46eb075282e6232fd199ca11243b221d990baa0dd6037703ad8b67428f91ffe051c088b8f8f8200a32fd199c876443b2a1d991bac06ec037701c000ebc06ed080d06f5911ac9c040ca505cc465fa3ffc11ae87004380a1c0d0e088dd603760377c0de2074d03b201c280e580768039981d8c41c8857602bc81fb539f4867a066728324176e8bee02f9055c865fa82ec199c8ccf41bb05cc4e7d28324b11c32fd41b0866e032e231fcf5cc10050b988482505fa73e941920bb745f7017c80ab8865e455ba831c18dc04130a9306360301865e82e622b5815ae0672431b032d8176e8bee156f0fff03f6a66283b1c7ae6147c8cbf47ffa0b383420343c0da006e2036c9074828e019e81f1e9cfa083285a6c3f6c27392456136a147c9f42046ba1c010e02870246eb01bb00ddc06ea038981c701cec0e7f074701d340ec8070a0717038f80e7c075603b401ca81d2c053542898821d09fc07b63fb70c1f0311a46f44bb4307c0c469f8d0ad30400503fa124809260f4e03d801ecc305a1eda1ffe1fdb502581fe40ff4079203ec01f9009aa0aee065fa3ffc3ec80f9e503003339199e1e7448c88818940b005bd033703e3d0fe284e8431681830093262a2090484353fcd0a3e47ff833980a381b4347c7a191009545a66147c8cbf428e01464199c84da033709ce82e6232fd0c3a04c342602337cb59479510aec04d50200280fd14dc053803bb01e300fa407e507e79fa7865f280a90c4a0c4f033183bf81e5c06610c7ba1969182c06de46df21a100d0c068303588307c1efe9f8902861f499005211b1197c8503028301f64402e04824e9ba63640cb4862a0fbb819c91f2c84e8424c825f8308a1ee6147c8cbf45bb82dd8199c851c0c6c825b80cb48659432207eb831fa1ee60800846c465f27fcd181e060803be01e50239a8daf46db21a100d140683034a035f80d1a08ee48ee01108112c8ae744371f3b865fa7fb116ee0cce467306d0d0b9a7c1609049d37421a8333c3ce8919107ff818300c4686d84343066481aee06ce032d215a90c5a2dba08008401465fa3ffc0f3207de03ff01ff41fec878103f5079510aec04d60ea522af83c229e9f0fd7012090b949d374f57210d410ee0cf705c7a333c18fe1d8e440ba11883d40060c041702a7c0c449af00204a16810db08540057f21a180b00472608da85cc430e82ddc09001f7f4b5904c0865fa7e7116ee05b9066721f8119cc18f1460b0307c3efe1eea08d884824e9ba10d4199e1860047727e3d182c067243150196923b87e320c46856848cd06d886dfa343c0d18781a080084014fbf8120910ee0817441701025081c081e2ee9046d451f232fd16ee048006672130d0a3825ba0b98862a062f018b80ce487d6460b02c790c46913a06d7a2edd0d080bd622310cbe436801b880dd011740ba90fff03fc81fe80f2407d803f2013583e9886de46dfa1a101a1e06d0036c8188d0c44860c051f232fd1ffe1e7448350333c21b63e3e0cb4865943171d8e836f236fd0d080d0f034a01acc23b8295a08a20455022b1f398284845b90ac80563161d04190813176d3ce904004f79a7c383e2284fc0f8c07cac3e148a6e029c81f8118bc065a48880585865f21894189c0c4f07f3219691b7c8dbf43430343c1aae06c5036c826fd0b0a85844292015880aca188e0fe48c5e032d236fd1a1e06d9026b11cd83e803e7c1f2e7c2a08008492024a85e743d642bb813ec1efe0f818135439221d8e384704d50f80218b8dad41f350c5a6d6a08d88cbe4281814140fac8f96462f18aa8dbb03f5d0fd897162069079903ef01ff80ffa07b603c081fa80fa28fe742bc01354f724178509c286d6434406ad8200211b13d8086320306029f83d8c9b070311a36bd0db08684034301a501afc06c3036281b5411dc8b0e42c2a17850b68057e42c881648093c1ea002baa1110204c18303d728623428487ae8ed4c1a186e7476383d7285090307076a50c4690281b9d046c465f27a800c448daf434201a500dc406e80477276fc332428f9197c872a074b074dd0a6a85ca46678144c16fc1ea0031127658234036be33ac32fa08028a3e465fa235d0e0087014381237580dd806ee037501bd00e260e8e03b201c280e540e9604b7214d50a38099704cb0333916ee1d494241221dc102e8a9f023104218236a28f908fc0a1f046ba12d90e008dd60e270cbf474b01d982198172a348c707e197e9dd10f02a77990cdc1972197e870003a101d241d7e08d742e52789432e411b5147c8cbf42e52120411fc05b905bb814d53b420c7e46672128c146c59f608028461041f0267828f432fd0e0087024821a37580ddc0cf703b218268200a11b50b988cbf446ba235908a80455047f01158102e8b974865a11840e9286ee06eb037fc0eb807610deb21c140e320e4e032ea77250be21da80332851e8236a1ca91cac86ee037881c080e98647e08da847e024096b1833702c582df411b53c2c86ee0e9ba23f80b7208d74380a1c110dd806f1075b81d8cc6d41c080eb80761046ba757432e411b10f808c1f0b038188d08720daf434201a5011dc91dc022108968236a28f93bf686ee038102359121e0488029aa5b242e5411b5147c872a074b014d50914172a183e0439237f046c43e52427c0c3408ee48ee01889088604380b7a0db683e02307c360e5a0608da8a3e486b077550ddc07020c9a82359121e05354394a39590dd806f103a181d300b7c172a147c8cbf439501d98c31411b5147c876143b1a1bb80de2072a0382192082e6277150cb885d518fd046d4deb274900ddc08d7447f1d37828c1daa865fa33390ec89d760ecb046d475fa1d850ec68dd6037701bc40dd40705074703a580e0808d7446b223f83a1c503e0b8233be0c6262be080288d7446b274383a569d98020e099e8236a1c050e0486ec0377038b81d2c04c3424005ca8200a20f8232c188919de922c1b5f06ea038285d7c23cc10053b1a11b639be752e08c00462023ca1c151c1c8dd6037701c000dda1628102f046d446b21c011bac0705073b039fc08f28afe02e20b3f82e202cfd0b10172a1bac06ec03a483a3ca07c100508da87284394a1ca91bac06ec037701ba80e0a0eb7038101d8411ae88d6432e274b4102e88be023ca115408ac31fa11ac870046eb01c700e40469e11ae9d5311ad175f022a84798236a745880d413f0e0f423b90a2a404e11ac91d909ed061c30e31d453a8f1b761fbf0cbf433295e88e98227d8e1042f5c0bdc062246d7a1a100d060d7e0b40a100108d88432021a0ae782e182a7c2d0c28f9197e872a074b01d980a6a90d70b951d15396d08d74e8708d68457822b863f4100508da84794232a11501bfc98dd102f05cc438021c111bac06f103a681d8cde9c17310dd486f046eb01bc41d7e075037a708bf396f0cbe4e670323c0cc885d443070479c3684100508da8462397304014236a28f9197e9cd8457b873d4102e88be0231011e511fc047e02e5214d519ee2e3e21b0172a0e089ce84378818080ec6197608da8a3e465fa235d11ac88af022a011e5121e0488029aa17290ce216fa0b9887004382237580de2074d03b182edd0c0619760dc486e443420343c1b5e06d20b8906228236a59f0e01c17310dd486f046eb01bc41d7e07500b15065d864701918e5b46bc0b40c6f3865f41d8437ac86020cbb0514099304014236a1d910ecc8ece46eb01bb80de20700037681c2011ae88d6440ba118008a811e6197c85d44e5021b4119ce610e116e05152c6d046c42848404d0c6204ea028a826fd08a423ba08da870508e190b28311236bd0d080d7e0ae505d443242467c368c11b50dd486ed46eb01bb80e000e0e046ba235908ac046008f31b2109d904004236228f91ffe044c022681138113c078503c881e490f2a0f2f0201811c4085a0f1e4e1c870a113de1c78428081e65383e8644387707824e2d271ad17ae0bde0311236bd0db286840687835780d241b9b09d90a3e42ea2707c0da086d143cca1a100d0c05000348835581abe07894c6426e6c310c895f373b0a3e4e1d81e650a0007894e26017510da086d1434201a180d220d5f0dcd84ee865f212a013bc8d5e46afa1a100d0c069106ab036bc0dc618c84311a18890a4a0616089f09bf8dcc8463832cc2d7816ae05ad05af81e650f208f1f43c1227f8383e9a464e0f05c580cb2862346df24430dd9c28f93838868203cca27d8e114664832cc66480cb286440dca8cbe832181904da1c6f180c448daf436ca1a101a1e0d5e06bf036780da006e203490175117ac1c0002541ba782a685968200a59ac2cf80ab6446b2235d082a0462102f08d74865a23f8875c31fc0bdc0bde0def21918197c866446678323c1ffe079042e1015d50880044303c426fb10ddc1bd6032207998236a28f9197e8e0e038681ca81d2c07660667214700b8610a5029aa604023cc1e0937366e760c86059443cca2df837ac90cd172d05cc474f01d84176e865d42f1865c85dba37583a6c17510da086d243420343c1b5e06e4325f048e112d1bc10311a36bd0d0806d02c8f06180dde21b911a1e06d22c8f11bc197d05d4436821b490d080d0f06d781b9035e8188e197c8cd603340584851f21404b0ec12a02f8418e808b0065c446ba1d8d0de21c1209e0852013bd05a1446b239fd1bac1c0208c404600bcc847986478596827d04ec886685ca829001484c64432f913de18240dc986d0d0cc06902197c9a464c2b030780cd0065a46df236fd0d0c0d0f069b8355c0db209bf0311224f80bda12ce36fc1b434cc9186a82dc067282e6869190c1c0623436ca343c1b7e06440cb30400423626d0508620432021a01df00f028cff0daca173436bc0623436c21b650d0c0d0f06bb836fc09fc0cbe4d23219690cd215a6197c84fe0d23219a03324196a3696062346d7a1b650d080d0f06bf036fc09fc0cbe4da1a196519ce06740ae9060c02ea21b410d080daf0311213f830ae62fa345868d60dc81992197c9b2a46070303c0c1007fd4310233fc1b5e86d8436ca1a100d0c0d0f0341835dc0d7204004d96a1554d5541001155c881f33a91ad80d85a33fc36109b2243722343c1a1c5a6e36406c6a0a2a23ba197c9b1945eb818580cc8866836251b180d78169b865f26c45182e05dd03322339c3474195a0ba886d3434501a24b4dc5c18b4dc18b42f0c3f9d35fc860c0b4da1a0d1a1c86840687836bc2cc0188e0dc806d3329105100ce51aea4d78817510da086d243420343c1b5e06e4091701889197c860e317f0a9635dd06834d6b8d0e8307014f0155c9a21359f1ae1491721b890dc886840687836bc0da416470c41062346d7a1b650d080d0f036801ae40ba88a9623f10580359106840687836bc0dc86b260ba886d2468781b90c5fc35bd0d728684068781b880db2122e0c4504004d1206a9d245c86e24371a1b910d0806860687835bc1aec0daf06bf834380da41ab002ea230b8152c0620455721580103e673a0800860c029e81881155c8570020c815a1081a10260800846c465f23ffc34ca1a770311a36bd0db086d9436d21a100d0c0d0f034401a0c1afc06d006d701b881aee06ce035c81ad00cc886180d40817510a7a0aae420c81025081a056a45b7268e011ec051614ad0400465f22a58155c881f0204a20bc08300575433a05f08200269b5185c0622436ca343c0d720a9605572207cced432f93310060c0332217510da0868406d797768d260183808008cbe4311a36bd0db086d9434201a181a1e06830368035dc0daa06b902ea214f4155c84190204a1034103c056a433485e186170188931c236be19fe1a4548be969b88b298f8865f268b0346a86600d1e81751317c18430da11a3942ee8196931c21b7a22b85a6e08d88fff047b8b6e865f2199130ae868403680620c0ba8865a488a1038837121b910d080d0f06d781b780da411510c4705280291813f8d0e432f90bd806160557257b43324100133de840d040f820783402062246d7a1b610db2868403430343c0da00d77036a81b700d720aae454b017510c180cbe42f0a15a90cd204f80c690c2e030c067d40c4686d8436ca1a181a1e0d77035c82ab90ae015a233e6060c0ba90cbe43692343c0dc846f233d88d6f4cc806b98200213f833ba0aae420c810250d068d0e4344a1a101a1e068a06d781b900da665260aaa053d0ce6232f90c1c05600cea230b80c3066760800862246d7a1a100d060d7e0204a20bc573c10010c468daf436c21a100d0c068306bf01b401b5c06e2036e03738081285d4441781060185c05f0465f22b9d0aea8abf033a019910cd884f80c6b048611dd0401451f2173111ae87004380a1c091bac06ec037701ba80e9a0de6039201ca8102e8bb7429aa446c20b46620332413f409fc1e8a197c96d10b83819690c468622433401774c5f41b791b7e8684068781b400dc406d932930c2e0c45060c0b838623837121b910d080d0f06d781b48876c1005147c85cc465fa1874102e9770441f010700c1404cd425b21440199c8cf632e1061d32e1061d0cb7865a02e5411b50b98861d02e28122430d204b6309d0b6f0af909f60cb3099f426721074447410050b98861d040ba2edd09b206050cac81479095a13da09580421426605f98200a17310b1a858c42f40653409048413056b0a8f851f232fd19bc050e0c7b0622465f21860185c0664481c05d48236a64d408f287054384237580de20749076702e5d326e2e5a087011f2322432fe08c42e3e080286ed03810235911ae88be2061176d0cc9040142088116916de10fa08da8a3e438b238b91bac06ec038281c040e5204794b6388d6881108d78236a11f4090008d745cba4334381414f0321c8aae467f01ae521d864020b700b160667219e432e41528c80c11b1197c8aae46b7a1a100d280d8f0371023b90cc8845d06470b2e8c7f97808bb697808af70aae88c906e2860f861010c468bbf088b0daf8c5f0622865f218940c4c07fe432c233fc8c7433fc2e20188e0800846c44bba12e5086212d60f7087ba07bf03dfc0f808aee062f033fc31b2196a22ea5a6e096c071903ac184e83760dd7825aa46246d7c31f832e41b791b7e8684068781b400db20623431121830b23c1f810b5a3efa3194065a432ca18b8889c17f417ec175231161e0a096a25da0dd81da20e922e5e221a13ba147c851130d70684037101860332432f931680664437121b910d080d0f036f01b482e241966197c8616067381751314c19660b6819b20800846c4226011384dfc19692ee426fe23cc32fa09f81966221e1b4208008683069f835380da005d4424f01274081284b423ad069348a621a2817ae06e10cb30cbe4348a1a490d268684068781a280da006d90370861e032cc100108d8844c022688cf826c04ee82928233826f41710b19c32f90da006e230d9042a08130400423621130089c137a0c5c5dd221481c1609aa12ce19ce064008a80c3f865f219a018ac1712187f0cbf43b201da8c1f45a950b88469a2276175216ee19ca0c841966147c8cbf439501d98306014d61bac07280a6b0cce428e8535865f21a511a5e86840345036bc0dbc06e608a986228c160cbe865f2335c0cd4463e197c86750677019652228188a133e84cd42fb0c378289981586738622865f235380dc45d9a0dc41992183e61020dc491920c4505f2176f176a0dc5062348de84b9833e0cce83208664851f232fd0e00870246eb01bb81c2e07640395024590a6a85c502880cce8bb625ea0c0541354c14436bc0dbc06234334065a8577182583b3047b0865c12cd197c869c434f234f90d080d0f034401b880db206e003112188d0cb486594673913e865f235780dc404ed432106648236a28f9197e84810288848a02e5411b5147c8cbe465fa13f82f9807a64bc185f6811ac87004381237580ddc0705070b81d901d2c04794241828dc2dcc97e203d6a17100b94891642dc01100199c8ce6033221b890dcc86840345034581a5e11dc085e0896865f219142da686de4342035780dc4166c09db04014236a22d82f181756023ca1c151c1c8dd6037701c000dda08d74bc308178200a11b52f7c88b60bc605d5808f287054707237580ddc070003768402c46bc11b5147c8cbf446b21c010e048dd6037701c140ec8072a023ca120c146e05354286828780f468cce467305d682e86188e0b580b5f02d701eb51eac87ac427f05cb40cb48c57029e17808228811540f4c84fc2eeb0401465fa16b02d4a0817422a0235d2d6287004821a2ddc1bac05c324f1046204fb01eb5116c5d520a6a8a1e199d0451045785dd43d6418b02ed297720cb50cbe42a502ab91ade86b943420343c0dc406d9033221860311431780cb484e046df21a186abc1005107c041c09a1060e0c4707a442bd176583420d56827e018b00a1226fa2ec21992208886d9468781a78bb04186484b413f8259c100511ac88d7445f100b82451751851f228380a1a17360f47046003d6a5b4d0c8a110e13bd046d451f232fd121e051d046b21c010e048dd6037701d901d2c0cce42dc05ca8236232f9183c0664437121b990d08068a0351834bc11dc886f028504b88236236bd0db08684034301a500d4808ee44379008837021a201a7c12ce149e0520044b234590d18868d4b03a1a101a1e068a06a701b400dc40dbf06db0132120f68641030b0454032b41b652e208d0f032091f685eb85d482f28bb7865f236bd0db28684068781b881b7e11120cc916f2080316d01b5f06834344a1a100d140d6f06d781b4c155c862342ef05d48236246c1213e06224477247701b6c8436034501a3444b41d952ddc1d9a1b5e914d131f06ec037701c300dda0817445f0111848b457b02ea4100108d88492024a81e101e9c07a643d6213f018bc065a436f236f90d080686034a0355c11dc845209c109f603228659836f21a100d0641a218fc43221abe86860342968185a7160b83a621bc472b4243c29ac13f813ee1f460b988ab645f3055d8b53840187eba16903f6411b50dd486ed46eb01bb80e00074907070235d2c802e5e098084c345e78612846ba4418865c100516be08d7446b22e59082a0465459b8ab6820881050260411b5197e86ed48d321bb80b860e0e03b30432d23d811e6080088562c8b0659436f21a100d540d5e026c04ed82168fbe865f218940c4c07fe467f8180009fc05140253032b9221c591217fe445e08d88cbe428181f7919fe295a0800842402140409888a9622826d04e5838021c090e088dd6037701bc40e9a0764074b01d8cb17c100108d88683034a05830204c307c4bb4145833241cc10e64873346eb01bb81bbe074d03b203a580ec458be15ec3efa0dc848ba22a4188a0d068d0e4344a1a101a1e068a06d781b900da6122e21db0d164b03a1a100c184462181e18820b9886f04b1fa1bc40c06060203a80bb7849b04b9861705d4867384ee84270409865f21898189e13b60946139611fc11e60dd486ed48d3237580ddc0ebf03b3047f4865c180478f41aa81abc04d809d9047942e191ec8b128400837710c882e622d78172e8b9648fea18080c062ede0b6008ae11af12d3090d068308ea840983260bb782fe134882fe02ff80d1406d30ba9042e0f050cbe436821b490d080d0f06d781b90206c11c0217f0cbe46070303c310c1774311c57b00bfc0bf70ba9044111dd0f1f03bc8445c3e3418683e1434590d1a8684034501b881b6c4b0e0abc15ba26b68576026a810050b98957f429b02ed81ddc078d03d481f4c1f9c07e9040b01758175e15e72693122e48b30d6f8369a1a280d1241a2199c8b77281f046c451f232fd0c3a0455046ba1c010e0287024381a1c111bac06ec03770377c0de20710038981c800ec8076a06f701c281c5c0e3e03ab01da00e54075403b1814d52b4c89ae03e2225b8095c15aa0667232580cb8865d427a227b90bf406044271022d808c6109f057b81f8911dc91dc030901114145c05c0026221219086a144d0d350c6f05bb819c9097c13a2197e861d07bb2566d192c0cce463782ddc0ce48482456b8614865fa18740cb8865d4315031bc0bf40cce4673056380904887e457b8604865f216cc0b90067c460f818540c408daf436c21a100d0c06e206e7048b82182199208da8a3e42e6232fd0c3a140e0a9622dd809000b7702dc823f80b9015340a0f04b090ddc07140717838dc0e540739075701d981dae05354309033390cf895400aaba235d0e00870446eb01bc40e9a076305dba441432ec17310c3a09af461b013280af88bb743a6a1d391d3e8dd603760377c1d7e0dfe039081d000e78065d44f722bf80ab0059e08c90401451f21731135c096e09ef81311176e893f03a82205d0de21bc2080285cc44970126024ee924c423304ef838f41005147c85cc4a89a1244125c092f024c03b7c0f0a07a803d501ec80f6a05d8093ba119826d486ee071b81ca80a6a93cd030e84d944d7c1005147c85cc465fa53c11d7e876043b0a4f981bac06ec037701ba80df20713038c81d340ec8070a071f038dc0e540e96040ba2edd0a6a85ca422c81209082404e846378333919ec088e25ed04014a4ba539508aa1011446ba1bb80e008e1606eb04e5083ac1005197e861d0a6722bdc297c065c432ea31bc0c7414384377038580e720e9603b304e500b948cce440ba170c0dd4944b296d14c84a0f252f918de065e42ac14b5830e819710cba8c6f031d050e10ddc07390a5aa15602be417310c3a064c0a0f22edd18de074d432f23758a54c17310c3a149f4a5421930283c8bb7463781d350cbc8dd602ac81d4c302418740cb8865d4637818e80ab2143842be21bb839cc18742718939e49e801bb80cba87390301057c8200a1731197e94164637818e8283c065d42fd050e10ddc0e16039c83a580ecc05ca46672170c28960bb743a6a1d390ea08dd6037601bc40e000dfe039081bc0102e840c022c8120911ae04350232027b9094a146d0a312215c3cec100109240494079b21e8d09fa0c1f0259a12e90d3a86860d49145f442b879e842b87a18a2e0516d10ae1dba10ae1e0a10ae079c460f8514d0a5411dc4311a464834a410010848107f4204a11080d06889643420d168200a17310c040be70a1d0205d0dd48dd746eb01bb00e000dfe0390813d113dc84e3046b8464830e811649c7410050b988cbf4376837fc0e440e7703a083a7820220817457f02edd08b2060205f382f9813dc846442cf2170c199c876446eb01c240e704e3e0b988cbf464b01930199c8bb743b321bb874f443210cb886ee064b019340e900e9605c785ca82e621754175c06390a0301971192c129b27fb0401475fa1d811bac06ec0375038f8102e84592661040142e6232fd0cbc909902f284fb4102e8459027421c791c7e8dd6037701d900ed246ca197e86ea4376a37580ddc0ecf03b311b28200a3afd0ec08dd6037601ba80e144e560802846d465fa187416ec048005bb81720199c86120882813110cba893f083b0ebf864b0193025364e7a08028a3e42e621258125c092f024c04da90ddc072a029aa26b80f4a93ba475fa37580e40124f432684f4865fa38bc1d5c076609d7232580c9a0cce4927a31bc1bac071e09cd046d430e819710cba84f44637817e80e40911706eb03d5d0e3c0af709262184808fa1312080285cc49c622edd0ddc0750470b01bc40de00817422c821dc241416e40b900afe0b3d061d0241210f02be410050b988cbf430e81bb41bce0dff0391039dc0e820e9e03b084321102e8bb74637818e808b2064c057f0197517ce0602027a227b909c40464420b21679087805c302be2333923841ce21bfe072204f3a13d10c9a1192197e861d06fb038d81d2c075a04470172909a28cf6186f04014236a173126a2892e024c048f924ee8b1f023312548200a1731268c853a053b01758175e1347042b8f3e85ff05d4890492278200a11b5197e92ab433283258257e85b305bb012000b7208fe0997a18e40cb8924743b0237580dd806ea071f0205d094413a208028a3e42e6232fd0c3a12c24377037d80e280e2f071b038dc0e540e960757014d5172c861202690170c19ec088e097924c2511ae87004380a1c111bac06ec037881ba80e400de6039601d8c102e92690cb90401451f2173125ec89ae04b701311127e081743752375d1bac06ec075f837f80e42065d423202f9c4f741874096c09af44ab84d18200a28f90b988bb743a6a1d390ea08dd6037601bc40de40700075f837f80e22072103780235c0cb8865d440ba11900bf409ee427aa1388095c841644d7029dc10ae4b460d0c34da0d0644da0f3a07a003d081e710af40439060f815a91aec8d77434201a180dc406d80917062382e623a7824e42ede0b9890cb45cba1bb80e928dff039103a780ec2101106eb019710cba876a031c82edd17ce110544f72170c232432fd251c129b0865a2e5d250086ee03a4a1d290c72076106eb01bb02132076403b411b282e6232fd16ee0cce43b221d991bac06ee038f03afc1d3c0bb7431c92638236a1731197e85d5032604a0116ec048005bb816e411fc0cce493921bb83b3432fd21968b97437701d2521908dd6063781d9066743cdd08aa08d74926241dc380c10050b9886ed06f381c880e5a076108642205d0cba8be70301013d1151c04e2082d04014236a1731197e8b77047f013a1094405e5040ba32dd0dda8c96037701d986674493d1bac071e03a48408892641bf80e40046413cf040142e621258093013960bc8105a08da85cc438f01d241d7e0b97432f223f80bca13a20802846d42e621258125c049803d72193409e887204391237580ddc071e0865a23f8272c32f90cfc41ae0d081ba20cb884f2139d0cf6171f05c3199d046d42d8048542400861d038021c090e0687044821a37580ddc0ddf037881d902196875403b1920a830e81c150e108dd6037881d240ea60ebf076702e59172e860423fb046d45af82ad90e60873346eb0377c0e0a0703046ba235908aa47ae197e865e432ea19b80cf2333a0a782aba1a1e0dbf0cb306e244bba1a10351c10051bae0e3e040ba10480822139616ee333a117e11e60d8c8d0f0d7906d80c4711920c4705e1436a21b550d080686037101b6089ec25dd1a1e1a9608aa441e08d8848d024608ee8380237583904410c46b4473820041001197c8d4e03680175120d4060908c504c8865f23038181e30fe0c5a16161aee06ce05b7056a8317012748cf440a436f4171023cc37583b241a186a7c3078332425dd187e90280d49060e0cc90a3e438f238f91bac06ec038281d900e52104822fd0672199d060e0cd90400485104098200229bc0a70061a02218188920562b9e09b213d60dd486ed46eb01bb80e920766207b11660cc906860dbb065a42f0a36f90d0c1b560d0c35de197c86190835242d4332435380da0106a099106841b5f0bbe02ef019692228188e1bae86ec1bfd06840d23041a131d06841a7f0479429aa4338382c32f91a6e06e30332228580a1224fa0ddc1bb6200e14d6197c8683468721a101a1e06de08b921b908a0c1a10341c19910c8033be1b5e06de061fa2f5c32cc32f922ca0c3f45eb818580cb28664436f21a10371432f91b5e86d943420343c0dc40dbf03322190032cc32f90d068d0e43420343c1b5e06de0372030fd0cb28ce70cc9065a42ee85d48264236bd0d08353a197c8691434921a4d0d080d0f034501b880db206e1061fa19650cb4864003340664861fa18643324315833241731179c44720c0206001fbf040042118213c204c1fa80f0207fe03db01f780ffa079907efa44643e541005147c85cc42a20150c102e8bb7441f020fc0ab885f1026821345135c12da0bd019ca094404a10a250af6222f06d00ba9106520d105d4434206d088760dbf832185d4862b865a8587244306df41a1036f41b790d08357a0d0c1b16197e861d214706110ce506ee070704798377070282e6217c80be219f2203408d7426d0139822d428f9197e87054384237580de2072803a483b380a6a8b9745cb216e886bc1a101a1e06d0036c840d02ea4343c36cc11b5147c8cbf470701ca81d2c07660865a11e5172c848a02e2814d50ce2333a0e5414d6096813220a38333a219086ee21970cf70a6b0cf7199d046d451f232fd0b8a048a0667214d50ec88dd60e5106ee1d2d05c5199d0e9603b30401c5cbc17311d3c076105dba19710be4197a0af82e5e142c19b20a7a15a2197c9036083586238236232f90cc886e64345034bc087023ba0da48d0f0dc9050909bd046d451f232fd0e0a0e1703b21083851f2287c08ac05b902412172920f01c2a210228fa1bac1d260cda184e197c8683484e1065865f21a5120b6868406070303c80a417310bc405e60cbd0a2f131d10360311241bd0a4406e34372a1a180d100d4f03511027835b235b90d08068606d781b440dc6103620e904794667211800a3a245a0800900508d9051404fb04ec8200210141dfc41d20dd81d2a0dd838fa1bac06ea102f0cbe4837a303c20d490380cc90cbe431021889181c0cfe0cc90cbe4607904c8200210a4084a1026197c8683468721a250d080d0f0345036bc0dc806d320a30cbe434a21a591a5e8684068781a281b5e06d20373040d80cc88cfe081c01889185e175208d88fff03ec08ee8236a28f9123c091f08f3061a0c4507004381237580ddc0764074b0401c5cb418e05dbc11b1197c84750cc90cfe060b8623833f0186431141830311c235911ae846204578817830d0110c0c40857446d7a1a106bf41a106c7c1a1836c412d04c741751081286d343450689847f0b978306062086eb01bb80dd40702040ba118846b410050dda0702040ba118446b43758375436bc3104142409f0295a080286ed03810235911ae846104570817860f028584bbc135025c428f9200232fe081288ee46872343c34b41a000d02333a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 16398 20493 == neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 16398 20493 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [23, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [23, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))), (sz.lift (by decide) (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), (sz.lift (by decide) (m.upC 42 1 [40, 46, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 0 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 37 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 1 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 61 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 5 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 23 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 29 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 39 1 0 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 39 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), (sz.lift (by decide) (m.bitC 45 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103)) (b4 : f 4 = true) (b8 : f 8 = true) (b20 : f 20 = true) (b27 : f 27 = true) (b32 : f 32 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b49 : f 49 = true) (b56 : f 56 = true) (b72 : f 72 = false) (b84 : f 84 = false) (b103 : f 103 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [9, 17, 41, 55, 65, 77, 79, 90, 99, 113, 144, 168, 206] := by
    by_contra hno
    have : (neg 4 ||| neg 8 ||| neg 20 ||| neg 27 ||| neg 32 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 49 ||| neg 56 ||| pos 72 ||| pos 84 ||| pos 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 9/2=4 by decide, show 9%2=1 by decide] at ek; simp [b4] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 55/2=27 by decide, show 55%2=1 by decide] at ek; simp [b27] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 99/2=49 by decide, show 99%2=1 by decide] at ek; simp [b49] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have b4 : CertH5.Sinz.extAssign p w 4 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (4 : Nat) = CertH5.slot 3 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (3, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 3 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (26, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 26 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b49 : CertH5.Sinz.extAssign p w 49 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (49 : Nat) = CertH5.slot 48 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (48, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 48 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b4 b8 b20 b27 b32 b38 b39 b45 b49 b56 b72 b84 b103
