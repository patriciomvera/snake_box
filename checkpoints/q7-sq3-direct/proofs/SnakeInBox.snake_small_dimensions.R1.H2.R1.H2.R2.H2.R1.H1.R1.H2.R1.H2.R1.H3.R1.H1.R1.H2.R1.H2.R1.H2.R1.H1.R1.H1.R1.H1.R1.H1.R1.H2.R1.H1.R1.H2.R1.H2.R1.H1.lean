import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (leaf 4496334851))) (.fork (.fork (leaf 1275125763) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496449539) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 13087318147) (leaf 9329238147)))) (.fork (.fork (leaf 9866109059) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))))) (.fork (.fork (.fork (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (leaf 20342374440963))) (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 78582687194285503361908741) (.fork (leaf 77524764762243) (leaf 81922811273347))))) (.fork (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923)))) (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091))) (.fork (.fork (leaf 78624276406403) (leaf 91818415939715)) (.fork (leaf 109410601984131) (.fork (leaf 83022725570691) (leaf 91818818592899))))) (.fork (.fork (.fork (leaf 109411004637315) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 13745036271623)) (.fork (leaf 22541129293831) (.fork (leaf 40133315338247) (leaf 13745036271621)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 22541666230281) (leaf 40133852274697))) (.fork (.fork (leaf 110512261111943) (leaf 110512261111941)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 1138699) (leaf 14844279480323))))) (.fork (.fork (.fork (leaf 14844413698051) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028))) (.fork (.fork (leaf 1171471) (leaf 17043571204103)) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 81605370723245044522893318) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 44531361898509) (leaf 26939175854089)))))) (.fork (.fork (.fork (.fork (leaf 44533509398537) (leaf 82208726765350394861289480)) (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072136))) (.fork (.fork (leaf 82209907429036952849055752) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))))) (.fork (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 1220629)))) (.fork (.fork (leaf 15944596496389) (leaf 29139004497941)) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))))) (.fork (.fork (.fork (.fork (.fork (leaf 46732801155093) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504530632850) (leaf 122109330011296305306026116))) (.fork (.fork (leaf 1237015) (leaf 17044108140551)) (.fork (leaf 30238650343447) (.fork (leaf 47830836387863) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47832447000599)) (.fork (leaf 47832447049751) (.fork (leaf 84023517546408279781031942) (leaf 122713866609000723063652486)))) (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 6107127827))))) (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 6107389979) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 10537361547)) (.fork (leaf 12550643867) (.fork (leaf 14698127515) (leaf 10671579283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10671579275) (leaf 14698143899)) (.fork (leaf 10403078283) (leaf 12550627475))) (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410))))) (.fork (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)))) (.fork (.fork (leaf 86322065875085) (leaf 121506572230805)) (.fork (leaf 103914386186381) (.fork (leaf 121506572230797) (leaf 121508719730843)))))) (.fork (.fork (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (leaf 34636696870927))) (.fork (.fork (leaf 86441664369572614550765582) (leaf 122606352326811)) (.fork (leaf 122606218076311) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 123708011454623)) (.fork (leaf 123708011454621) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528894308389)) (.fork (leaf 55528088969221) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813))))) (.fork (.fork (.fork (leaf 95119098552453) (leaf 125905692598437)) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))) (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 126945623585576176900653188)))))) (.fork (.fork (.fork (.fork (leaf 1368103) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 30239321546759))) (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))))) (.fork (.fork (.fork (leaf 127005338443943) (leaf 100616656707719)) (.fork (leaf 127005875314855) (.fork (leaf 127004935774343) (leaf 127005875364007)))) (.fork (.fork (leaf 127005338427527) (leaf 127550160291364786691915910)) (.fork (leaf 1384489) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582280)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 89464347826477860678565896) (leaf 101716168335525)) (.fork (leaf 92919941079177) (leaf 128104447402149))) (.fork (.fork (leaf 101716168335497) (leaf 101716168319113)) (.fork (leaf 128105521160357) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))))) (.fork (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 1417261)) (.fork (leaf 33538124898317) (.fork (leaf 33538124849165) (leaf 90671650296583557193433100)))))) (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (leaf 103915460059301))) (.fork (.fork (leaf 95119232770189) (leaf 103915460059277)) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))))) (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049777679) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 96218744414351) (leaf 131403384938639)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726))))))) (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 106114751783081) (.fork (leaf 132504104607919) (leaf 132504104607917))))) (.fork (.fork (.fork (leaf 132504104607913) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (leaf 64325524299827)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)))))) (.fork (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702591025317)) (.fork (leaf 134702859460773) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220)))) (.fork (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)) (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195878797998850196) (leaf 1499191))))) (.fork (.fork (.fork (leaf 34638307680279) (leaf 65424633159703)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (leaf 135802102669463)) (.fork (leaf 135801968320663) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902))) (.fork (.fork (leaf 1515577) (leaf 35737953558569)) (.fork (leaf 35737953558553) (.fork (leaf 35737953542185) (leaf 35737953542169))))) (.fork (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719529)))) (.fork (.fork (leaf 136902151184567) (leaf 106115288703145)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184553) (leaf 132990990575935767857922200)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443))))) (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093)))) (.fork (.fork (leaf 68723839311917) (leaf 106115557138605)) (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (.fork (leaf 106115691372719) (leaf 140200686117047))))) (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 192) (leaf 4362592317)))) (.fork (.fork (leaf 4362592305) (leaf 8657575999)) (.fork (leaf 4362575921) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 792320313167227029817276104736)) (.fork (leaf 12953575613) (leaf 12953575609))) (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559201) (leaf 12953526449))))) (.fork (.fork (.fork (leaf 12953526433) (leaf 17248559289)) (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265)))) (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54431396159491)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (leaf 1613893))) (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 97926681079912863791333380) (.fork (leaf 125907840344261) (leaf 112713432342661))))) (.fork (.fork (.fork (leaf 125907840311429) (leaf 136617030286625992707948676)) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56630687948871) (.fork (leaf 98531217785703672605851654) (leaf 127007486189767)))))) (.fork (.fork (.fork (.fork (leaf 113812943986823) (leaf 127007083520135)) (.fork (leaf 127007486173319) (leaf 137221566992417901034094726))) (.fork (.fork (leaf 1646665) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 119310502125765)) (.fork (leaf 119310502125705) (.fork (leaf 128107668906181) (leaf 119310502109321)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138430640403998419151503498) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (leaf 121509793849485))) (.fork (.fork (leaf 121509793800333) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860))))) (.fork (.fork (.fork (leaf 139035177109791426989293708) (leaf 1695823)) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438)))) (.fork (.fork (leaf 100949364644900102929465358) (leaf 100949364644899552838074382)) (.fork (leaf 122609439695047) (.fork (leaf 131405532717255) (leaf 113813078204559)))))) (.fork (.fork (.fork (.fork (leaf 122609439694991) (leaf 139639713815582235803861190)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 1712209) (leaf 44535523123217)) (.fork (leaf 101553901350691461298487368) (.fork (leaf 123709085573325) (leaf 132505178595533))))) (.fork (.fork (.fork (leaf 132506252353743) (leaf 123709085556937)) (.fork (leaf 132505178579145) (.fork (leaf 132506252353741) (leaf 132506252353737)))) (.fork (.fork (leaf 102158438020456222074355730) (leaf 64327135043605)) (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)) (.fork (leaf 103367511432038939215052822) (.fork (leaf 1777753) (leaf 48934106603593))))) (.fork (.fork (.fork (leaf 66526426882133) (leaf 48934106603545)) (.fork (leaf 48934106505241) (.fork (leaf 66526426882073) (leaf 48933972287513)))) (.fork (.fork (leaf 66526426865689) (leaf 66526426767385)) (.fork (leaf 136904298930377) (.fork (leaf 142662397308512430458568856) (leaf 1794139)))))) (.fork (.fork (.fork (.fork (leaf 67626206978075) (leaf 67626341195803)) (.fork (leaf 67626072694811) (leaf 67626072629275))) (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556701))))) (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 139103322218701)) (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125)))) (.fork (.fork (leaf 143871470702081848601378972) (leaf 143871470688569400049107100)) (.fork (leaf 1826911) (.fork (leaf 69825364418639) (leaf 52232641437727))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664121374)) (.fork (leaf 140202833862863) (leaf 123710025097375))) (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538582686) (leaf 144476007394360208863641758))))) (.fork (.fork (.fork (leaf 123710025212121) (leaf 123710025179297)) (.fork (leaf 123709890961569) (.fork (leaf 145080544100153216969933008) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 7718346851)))))) (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 7718363235)) (.fork (leaf 6913024067) (leaf 7181459523))) (.fork (.fork (leaf 7718330435) (leaf 876496006111077417330701516834)) (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 15772475619))))) (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (leaf 16309313731)) (.fork (leaf 16309313699) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59930430972003) (leaf 64328477483107)) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 61029942616163) (leaf 65427989127267)))))) (.fork (.fork (.fork (.fork (leaf 57731273482311) (leaf 57731273482279)) (.fork (leaf 65427854876711) (leaf 56631493189671))) (.fork (.fork (leaf 131407277777123) (leaf 135805324288227)) (.fork (leaf 128108608643271) (.fork (leaf 128108608643239) (leaf 135805726941411))))) (.fork (.fork (.fork (leaf 131407143526599) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631)))) (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66527500755017) (.fork (leaf 66527500754985) (leaf 57731273269289))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66527500738633) (leaf 66527500738601)) (.fork (leaf 57731139051561) (leaf 66527500509225))) (.fork (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744)) (.fork (leaf 108807751488355205487591464) (.fork (leaf 136905372803303) (leaf 132506789404873))))) (.fork (.fork (.fork (leaf 132506789404841) (leaf 136904835915977)) (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136905372803301)))) (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 136904835899593) (.fork (leaf 128108474212521) (leaf 136905372803273)))))) (.fork (.fork (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627146567723)))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 110016824881924623630630988) (.fork (leaf 110016824881924623630434348) (leaf 69826438291535))))) (.fork (.fork (.fork (leaf 69826438094895) (leaf 110621361578709332567834670)) (.fork (leaf 110620845065368920025317422) (.fork (leaf 140203907735783) (leaf 132507192058063)))) (.fork (.fork (leaf 132507192058031) (leaf 140203907735759)) (.fork (leaf 140203907735727) (.fork (leaf 132507191861423) (leaf 131407143362735))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141303419363561) (leaf 149916247450678124873580752)) (.fork (leaf 149916247450678124873580720) (leaf 149915694034844014924660912))) (.fork (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)) (.fork (leaf 149916247450677025093320880) (.fork (leaf 1990771) (leaf 67627817787491))))) (.fork (.fork (.fork (leaf 67627952005219) (leaf 67627683438675)) (.fork (leaf 67627683438643) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599603) (leaf 2007157)) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (leaf 68727329300565))) (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493))))) (.fork (.fork (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456654004)) (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543)))) (.fork (.fork (leaf 69827109511271) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440279095))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66528440148023) (leaf 69826975162455)) (.fork (leaf 65427854778423) (leaf 113039213249465437307715638))) (.fork (.fork (leaf 140204444672231) (leaf 140204444672183)) (.fork (leaf 136905775440055) (.fork (leaf 140204310323383) (leaf 151729341059218685667492022))))) (.fork (.fork (.fork (leaf 151729562420147570182111414) (leaf 2039929)) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950812216) (leaf 113643491687329514818043960)))) (.fork (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)) (.fork (leaf 136905775554793) (.fork (leaf 136905775554745) (leaf 136905641238713)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (.fork (leaf 122) (leaf 250)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833435))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 8255135803)))) (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980599003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (leaf 17114816699))) (.fork (.fork (leaf 16846315755) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))))) (.fork (.fork (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 70926889607261) (leaf 68727732084845)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067049149)))))) (.fork (.fork (.fork (.fork (leaf 153543024963568506460930236) (leaf 2089087)) (.fork (leaf 69827243728991) (leaf 69827243728959))) (.fork (.fork (leaf 115457138711701987074490430) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578824415) (leaf 140204578824383))))) (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 141304358904001) (leaf 141304358772929)) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779))) (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))))) (.fork (.fork (.fork (leaf 4334095) (leaf 4342019)) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4260119) (leaf 4227353)))))) (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4292891) (leaf 4342043)) (.fork (leaf 4243741) (.fork (leaf 4292893) (leaf 4210975))))) (.fork (.fork (.fork (leaf 4260127) (leaf 4227365)) (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135)))) (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4210987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (leaf 4292911))) (.fork (.fork (leaf 4210995) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))))) (.fork (.fork (.fork (leaf 4260151) (leaf 4227393)) (.fork (leaf 4292929) (.fork (leaf 4227397) (leaf 4243781)))) (.fork (.fork (leaf 4211015) (leaf 4227401)) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4211019)))))) (.fork (.fork (.fork (.fork (leaf 4292939) (leaf 4211023)) (.fork (leaf 4260175) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (.fork (leaf 4309347) (leaf 4358499))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4227433)) (.fork (leaf 4309353) (leaf 4243821))) (.fork (.fork (leaf 4292973) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4211063) (leaf 4260215))))) (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521)))) (.fork (.fork (leaf 4211067) (leaf 4292987)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))))) (.fork (.fork (.fork (.fork (leaf 4211071) (leaf 4407683)) (.fork (leaf 4432411) (leaf 4440451))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))))) (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4440453) (.fork (leaf 4407687) (leaf 4424073)))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (.fork (leaf 4407695) (leaf 4456847)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424085) (leaf 4440469)) (.fork (leaf 4473237) (leaf 4456855))) (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))))) (.fork (.fork (.fork (leaf 4440477) (leaf 4407711)) (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253)))) (.fork (.fork (leaf 4407719) (leaf 4424105)) (.fork (leaf 4456873) (.fork (leaf 4473257) (leaf 4506025)))))) (.fork (.fork (.fork (.fork (leaf 4555177) (leaf 4407723)) (.fork (leaf 4506027) (leaf 4424109))) (.fork (.fork (leaf 4440493) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4555183) (leaf 4407731))))) (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (leaf 4456887)) (.fork (leaf 4473271) (.fork (leaf 4424121) (leaf 4473273))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424125) (leaf 4440509)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4473287))))) (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4538825)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))))) (.fork (.fork (.fork (.fork (leaf 4489677) (leaf 4407759)) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063)))) (.fork (.fork (leaf 4538831) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4407775))))) (.fork (.fork (.fork (leaf 4424161) (leaf 4456929)) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))) (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4506083) (leaf 4555235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424165) (leaf 4440549)) (.fork (leaf 4473317) (leaf 4407783))) (.fork (.fork (leaf 4456935) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097))))) (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (.fork (leaf 4407799) (leaf 4456951)))) (.fork (.fork (leaf 4473335) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4407803)))))) (.fork (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (leaf 4555259))) (.fork (.fork (leaf 4440573) (leaf 4407807)) (.fork (leaf 4456959) (.fork (leaf 4522495) (leaf 1204235))))) (.fork (.fork (.fork (leaf 1138707) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11274616843) (leaf 11275427880)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 12080021515))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (leaf 483339))) (.fork (.fork (leaf 1531915) (leaf 1138747)) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))))) (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 13825564750)))) (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779)))))) (.fork (.fork (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (leaf 876555))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))) (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))) (.fork (.fork (leaf 16644137080) (leaf 286739)) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11543928876) (leaf 12080799796))) (.fork (.fork (leaf 12214255635) (leaf 12215017526)) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))) (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13690830867) (leaf 13691412556)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 745491)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1204315)) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267))))) (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12214255651) (leaf 12215148598))) (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13690830883)) (.fork (leaf 13691543628) (.fork (leaf 14362001443) (leaf 14362632278)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003)))))) (.fork (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 94569274638376)) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 117659019165736))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11275034664) (leaf 14698217512)) (.fork (leaf 123156577386536) (leaf 11275165736))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))) (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 117659287601196)))) (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276)))))) (.fork (.fork (.fork (.fork (leaf 16308863020) (leaf 136350985551916)) (.fork (leaf 100067638165556) (leaf 12080078900))) (.fork (.fork (leaf 12550832180) (leaf 12080144436)) (.fork (leaf 13087703092) (.fork (leaf 112162266251316) (leaf 117659824472116))))) (.fork (.fork (.fork (leaf 12080341044) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652)))) (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (leaf 112162400469046))) (.fork (.fork (leaf 113261912113206) (leaf 117659958689846)) (.fork (leaf 12214558774) (.fork (leaf 123157516910646) (leaf 12214689846))))) (.fork (.fork (.fork (leaf 15772074038) (leaf 131953610063926)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (leaf 1597499)) (.fork (leaf 1531971) (.fork (leaf 1597627) (leaf 13690830907)))))) (.fork (.fork (.fork (.fork (leaf 13691740236) (leaf 14362001467)) (.fork (leaf 14362828886) (leaf 1794107))) (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179))))) (.fork (.fork (.fork (leaf 1532011) (leaf 1925307)) (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139)))) (.fork (.fork (leaf 1990715) (leaf 1532019)) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (.fork (leaf 745539) (leaf 1794115)) (.fork (leaf 1597531) (.fork (leaf 1794243) (leaf 15033172035))))) (.fork (.fork (.fork (leaf 15033983072) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931)))) (.fork (.fork (leaf 16107724912) (leaf 1990723)) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))))) (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263388508236)) (.fork (leaf 117661435084876) (leaf 13690953804))) (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 131955086458956))))) (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 123159127523406) (leaf 131955220676686)))) (.fork (.fork (leaf 16309141582) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 131955757547606)) (.fork (leaf 14362239062) (leaf 16309207126))) (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 15034179680) (.fork (leaf 876635) (leaf 1925211))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171)))) (.fork (.fork (leaf 1990747) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440)))))) (.fork (.fork (.fork (.fork (leaf 15033262176) (leaf 15772418144)) (.fork (leaf 131956428636256) (.fork (leaf 15033327712) (leaf 16309289056)))) (.fork (.fork (leaf 136354475212896) (leaf 16107044971)) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16107069552) (.fork (leaf 16309420144) (leaf 136355548954736)))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xffc0ffe07ff902588cb0b61703f801fc40fe48fe607f381cc40e64075303aa03b7c0ee007b503db03e3c0f9007e503f3463283ff03ff88c9c4646428803a380eca07ae03db318087bb41ff81ffc075003b681ecc0f8a07e663010fd683ff03ff81ffe4096231801fc00fe207f247f303f9c0e62073203a981d501dbe077003da83e3c0f9007e503eaac5943fa518208c46462a47ff81da58c4917d20ffc0fff21ae114e11f5e858e8be940968c3940960216117e48c1cc601630c9186d0b1c3bbe0ffc46188aff409681ed45fb204b102a872f48510039183db81efc9feb42f83f2987ff81f580e98076907af81f01cad41ff81d6c077503de01f341fecb97a86b945f44216117e48b06875003b681ecc0f8ae5ea0be4075603b883dbc0f92e56a0ffc45f043b890d703fb429590ffc409622ee224d81c6c0e7e03b283b3c0eda0ee74777b161015ec280419c690dd0314a06334537860683ff10d708a7087fa0737039bc0eb0075903ba01ee81eec0f9703e601fa81fac07f522c20d8340ffc280421ba1171509cb128614ac87fe1ed7911e40f0ac48a0318218cd2c368c370282014380a1806b603ce21ea51b9e06ea0386016b90ffc07e14234811800b12046d5ed60337d0ce0867143392198c0cca0cce03340198819ce0d0f034c034dc19ac0d2f069b01a2819fc459542e70e6f61e8c16b916bc8ffe05bf218a116fe1e7245470c3240ca205b542a50154d0968058642b4847dc27e418362abc1ff88afa0758077381ee81f2ee5ea15ec456122b21159c8ade457322b8214401d1c07ae72f50455074783a59cbd4a0122b6414f40e9407ad72f540961f66115640eba0f7e72f50718039281ca1cbd41cf80ecc076872f54096049b038d81cfc0765076783bbd500818a52022216a83ff03ff8812c454a449b038d81cfc0765076783b7d1dce8eef457b409987ff114e18a78c35c03f803f980e62073203a981d500ee007b503db03e3e29441ff80ff40f9703fac53383ff03ff8812c0ff761ae07f483ff03ff88a4c07f2439881cc80ea6075403b801ed40f6c07c803f2b16585af21ff886b80e6e073781d600eb2077403dd03dd80f9807ea2244b12b50bba062e02e40317c8a1084e5052f81e150bd40b7e54022ea0c1f6e87fe03f0a2c3e1b942d790ffc44fc03c2a17a816fca80442ba0ea0c1f6e992c0c9a87e1852b22d7989660b7e42e701750175c44e2429a014e809321f2c4362a14200d6806c3036b01b74080287fe03f0ad0440f528502446ba2138270c29590c6a87fe226521a713212066307dba337c75061664437c21ac81c3e07e1458786315141c050503ce21ea50c2c39844527864982d7216d50ffc43c607dbaea0c2cc886f843590387c0fc28b0f225ca33f90cd00672028418c5852b218d50ffc44ae03ce2185a1b341ff85008ba8307dbae6043f0c2839216c1ff8891444a55d4183edd894c84e5879107fe894307fe21ba0a010894043750f0b0a5643ff01394892e85040287014300f38b0fe0f53063543ff018c90fc2b98107dba59910df086b2070f90df016bc87fe8705447e14ad0a5643ff0d8347b5e437414020e73c0f0a84e5223c911f50a71110e2c3686b606e781baa23c4d8445af4142088ea43ff0c650a5643ff014380a18079c43d4a11800fc285ae45af23ff808d2058902362f6b019be86704338a19c90cc606650667019a00cc40ce7068781a601a6e0cd60697834d80d140cfe13a2816d50b9c04b4031102df912fe84fc4f3922e58619205d00292014940aa6858642b485a183ff10dd40f0a84e521e58d8340b1c437414020e73c0c668632430690ffd3e5886c443632363d0a1006b2035b01ae00fc28d77037401be00d6a07131b9122d790c6a87fe07ff811380b1218c5466fa19c10ce28672433181994199c066803310339c0d380cd6068b834bc1a6c068a067f10f4416fc8b7f061701854172c30c903ce21925086c8460032b0104816ac854687a5040145af21ff81ffe044e0b0da1ad80fc286b5035e01ba86e44850802c48631519be86704338a19c90cc606650667019a00cc40ce7034e033581a2e0d2f069b01a2819fc43d105bf22dfc185c0b96186481e71086c84600209020b80a8c05684597058182d721ff80b9c062602daa9d143d4c1ff8875043c50fc319090c8502c5dcbdc2d790c6a87fe21d830eb13e5886c443632363d0a103411035901ad80d7007a9438681bf80e26063243128189a1b8c1ff80c66c3745d41c3aa83ff10ea473023ede75070e36080087fe058701f850a1034110c62a337d0ce4a4420331819a00cc40cf6034e033f81a3c190a16a3b0e450a9804b5187f8aae82d7216d5096c85442a8b0b5e43ff10dd02cc8a804031921be10fc286b2070f90df816fc862603d4a1415a08c18d50ffc0c2e030a81e710c928a0e03128d0443d4c1639ed7c1c3542e01c3a86e0631661f02dfa19be86724331819a00cc40d1f034881a701a3c218186cb104b3725040042d7215d4152c05554557ac3dc0a8a42d10b6b0a56613e212f809d0360d0238a3ffc812c42e621a410cf110dc0485024301c601cac8735039b039d885f41cf208e28fff204b0115409060484071781d351d5c0eaf03ae10be83af43ffc812c4330218ea393c0e940f5e03e0a3e380f940f9e217d07d0852b22d790c6ac09605bb02dbc0c8407f95b0da28780be00705470721ac80d6c0e1603870e6f128f618ca14acc096217930c551d9c0f7f450f017c0d0fc295916bcc0962182a16f80ffa8a1e02f8057d50e1a8e1e4359035b80d620d9f06eb1a7ea18090bfd0e7c07507cd1071a072f3e68a04b10be51dbc077203bc217c11afd025885e885f0081123f7d4024f9a12becf9fa1ffe07d303ea01f580fb007d9039501d300ed40f5f03d801f00c41c3ffc812c0b0e216701f4c0fa807d607d701f600fb2072a072b01d300e9a076a07af81ec00f8007c103ed217c0c7a42e78101e888e15af4096207c9025881e040962163a16383fcd0374812c40e7204b103d8812c428d205782959812c428e02c701f400ffa07781fa7817c4560a9fba0ac90684c2022053302868a318853684cd05af218195f728705438321ac80d6806c906e701bb00df80e16038a8377c0ac20b7e42ff330985af302580f22a5070b03a1c150e0c86b2035a01bf00e0207091a9d8b7ea04b40f3a04b013900a60052c02970297c850a40f385094096815f40962140a16383bc502580b1c05f103e801ff55b5c3ffc812c40a72137213940e8007830787a1e100f020efe438e02bd80b1ce60216bc863547ff9025884848b7602de017c80be80c8e064781cd00e6c0756075781f2416dc0b6f063f019081f5c87f9457b109540b1d094a14ac853a08ad9f2c852b22f7c2be287054383238390d6406b4035b038580e12070e2122214320be42959139ca39e14ac8fff204b108d10e34073e076701da91dbc0772077701de115ec058e82070b5e431aa3ffc812c4210460703058182e0645032301ce41cec0eb603ae01ef00f9a0fee03eca1ff51e1c8af602c702f7c53ae86304386a1c390d6406b60362038383e5816071cc701e413cea1f721ffe420203ea01f580fb0072a072b01d300e9a0f5f03d801f000f8219331dfd4096057b103f083f08455038c03a380e940750204c875da04b107c10a7a0728074b01eb80f8a40991f3f41ec03c181e040e38e602812c41e507ef81f400e78075e07bfbe99852b307691c9e0729074b83d781f1c07ca05ef88f296c1e909e83aa886e071781c901cbd0742839c8735075701ee00fd0338d05ef96fc8238a18d58230890e0288014540a2c0a2e051781c980e9007bd023f019000c86050805ef905ed837285ce208cc1638200a29598340417845470e7890e0a8706470721ac80d6806b6035881b541bbe06ea055f2157161920411441702b3915bc0adf04e704e0852b229bc0a70050c20c2a1005151c06064382a1c191c1c8e0f435901ad00d6c0d6e035881bf01bbe06ea06fb0dc8961921e7242d6210450adcb70616bc8b7e437e21bf50d6406b4038401c341c2e0628474d411920b2104b052b4100516bc8b7e437e21ac80d8006ca036d01ba00e0a070803868581c0c668c36609522a3c157c8418041789e782e7016b9828c07b24c62a337d0ce0867143392b6990cc606650667019a009600662067381a7019ac0d2f069b01a2819fc05b5539789d140f40862603192e63c4ffc29590b5c850e028601e510f4084601ed60237d0b6a8cdf4338219c50ce48614033181994199c066803310339c19ac0d2f069b01a2819fc9d16139c41280c0d0461025709e78200a2d790e0a8e0e435901ad80d6206ec037e01ba80ac20b7e5b9125aa1151cf8720b121eca08e28b5e431ab04110b2805960398023f87cfc86f8437ca37d917be06b2035a035b80df806be06ef8383e08142f7d45b42f7d45ac581c314c844e02b2a2b3d0a90110e812c0b0e207c216387efd025881ea858e0ebb40962079216383fc5025881de858e0e7940962076216383e85025881d2058e1e1f40962073216383af50258816640af204b102b00a1040dd1fa7902a606e5025a058c2d79812c058e07bf81f91318a86714667019b82dfa1a130fdd0b1b444e216fc4382a1c191c1e86b2035a035b80d620d76036881b540dd80def037e0377c1bec056105bf2cbed2d508a8e1460017f808783fa80228a1330b83502588160858e1eff3f4f815d058e1cef0a5644e740a8a04b016387bf502580b1c3e7e7fbc18d61ffe4096058f8397c0ea2076e03da01f181f9e07ec03e9a3f7915ec058e14020ce34314a5bf208e08a56431a21ff81ffc0fff031490179163e059002c88164818ee072e072f83a7c0ea2076c03b701ed00f8807c603f2a3f381f9e07ea47eb81fb011cc0476063781f4d72f40661057b101b909c404e803c021631a25ca019161c40631622214104b624066140d8780852b2285c0a1a97ca80c084e502f8878082f88d12c3c04100114ac85ae43ff03ff81ffe402c449b024dc09380719071b01cf41cfc076403b283b3c0ed2876d076fa1dc41dce8775033082bd8807cfa6614ac853a0b0da1ad80d6a06ea6d390b0e201cb00e80be2d5ea0be2d7a20a144034075f2d7a009cad5da14ac84e8080884af42b242212450b81435ad4c29590b5c8634431aa1ff81ffc0fff1fd0216cc0be40be605f3831d80e66073503aa83ab80ee407b803e501fa00fea8fee03f821f5972f40661057b014287fd284e20272013940a58078e43c1a40440be216fc4fdd01c150e0c8e0f59c6a1ac80d680d6e05870fd3c1aec06c40376037bc0df80e16070f8377c1bec056118b62cbed49d00533050b818f40bfc0c4f7f4f058c1f4cafd3c14ac86355a0d219c5199c066e04e70ff4d20808ab6037e21bf90d6406b606ef01bb40e2205611ca7bf328200a11c514ac8b5e431aa7ee8342606064382a1c191c1e86b2035a035b80d620d7606bf01b100da206d50376037bc0df80e1f06ef837d80ac232fb431e817f80a523fa303c72fe9d0cac12440487afea1151e0a8e0208a2df90978caae5e502b3a16bca42f523b016a1a0941334683684cc66690a5642d7218d10ffc0ffe07ff8fdbd0b680c0e0607818200c140639039c01ce80eb40eb703bb01ef40f9c07ed07f781fe91fcc87d85cbd0198415ec050a052b22738500c8b0e03f12631519cc866a06ab831590a5a0a5e052b22c384bceb4544e25817740f3a8a1658890470452b218d10ffc0ffe07ff8fc9d0a20051102890144c0e46072503a303a3c0ecc07ac03d683d7d0f6607b547b781ee90f780661057b0fcac7e8a3f4e0b7e8909d161cfd26161ce64214ac850402848b25509d03bde14ac96fd164aafcc03d8c29590c6abf2c082021bf10dfca804435901ad873200ab606ef01c140dda071102b08e53c0c9289ce3125064942ff3a158e25899880f268a161e7f0b0e500b042c1f940e564ff5c17c4ff5c100114ac85ae43ff03ff81ffe3eca429e814f814fc0a7f072701ca00e920e9603b401eb80f8087c507c7a1f241f2e87cd0201810140b6005b2033082bd87d328b0e1f822715509d005f144490a5642aa01f090a141c3412fd2fbd40f428a161f7b217740be2077d4272bef28b7eabbb8ce8a11a40c4091b67dae8cce0337019d00d2806ad0ad60d8210d5086a946ab2355d0cc606650334019a819ec067a067f033980980897f446f26744129c88ce0b3804b68238219c40d5408df446f21178119c08f6433aa19a80d5ce5f208643daf0efb04004238229590ffc0ffe07ff8f9fd08aa04560457022bc0e30073e074701d280e98875003a9a1d580eb08eb6033082bd87d36842c1f578f6bdaf4c2959161c35e94285013a008dc8cdf4673217c40cc6066a0ac90404444248d0f034e01ab01aae0a170ad63e839f4b2b4dc5008338d082016fc852b21d0109d0050a02362337d19cc866303350343c0d3806ac06ab856b07d0c8b0e7b5f0a565f402285c0e88874e5c533b7682f8ab0582853e7a8238a18d50b28059516ad058c052b21ff81ffc0fff1f2b221b81c5e071a072781ca90e628734073721ce472f40661057b3e669402040890b541cb17cc4071c42f8be6082728d260e174295909d010110ac904af44424850d050b838fd75cc1c8614ac87fe07ff03ffc73c23c8b1f1a81fc40fe48fe7039901d500ee007b603e401f980faa857a1d070c704643ab9e342728387d0e228782435901ad80e0a06b5030324af40a72c8aa14ac863543ff03ffc7c36865a033081974197c0ff6073781d640ee80f7603e603f580fec0faf4324a1c450d6c06b5037f01ff86c1aef226192a8760ffc0fff1ed083fd81cde075903ba03dd80f980fd603fb03ebd1f6ebe0003c2a13944da008de446facdfd2b92869e469fa33380cd406740334b9ff852b21ff87b5e87e15ed98d834318a8cdf4338219c519ccb2b3433181994199c066a02ee8339c19fe0684068781a700d5806800687019b81aae3b190ad60dfb07968079c42748e2980f52bdd7424c87cb10b5239564a2b92bd852b21ff8089c3d52078fa13902d1e3d4944cb825b8149c12b11edfa1ac81afc06d1036a8133009bc84440a8ca4c750922083e089b0471452b21b340dc4098f429e212800a30051e04cfa243d113c594a7b6084e3029839ac8cb633ed9b068a01074a8e95e0d38869e469fa198c199c066a066f819d00cd208de5eca08df87ff8f5080fa80fae03ec839580e9a076a03d801f0431d285dd1d05bd908200211c108cc08cf6bfb0a5647ff8d8340fa4a6d10c62a3bf919be86704338a339909d006630332833380cd40ce7067f81a101a1e069c0356019d80d000d0e03518355c2b583cb40797213a40a1a38a603d1af5a13e5886c65cab21ad80d6a4af608e08a5647ff8f5481e2c84e41363025b8149c12b11eac21478209e8491047b211794894295916bcbd4f429e225582b541b8a14ac894f028e8295912dc0a4e04c7a14f172a0367a08e084544229a1120111c08f6421e9524852b22bd87a343d26425f013a0752a0a5645af2f4c90b7a05be073b01d700aa805f17a153c041e97a17c5e50417c47a5898e70f6524275e938f4a131ce1cb666e4cf0e31ce3b5e7a363a951e020f00c0efc071d075f81df00f023a0d59e6b3a99e018f0e85af218d50bba3d0142de816f80c880e7603ae0f4341e1c84e502f1a9d7852b213a0741629d75d63013900f2096075584214e00a1a29a90f3d0a565e4d212f809d03cf9439b03abc7550b11214acbca01e79a1c980e903aeb5a650a5651afaf3b90e520e9777e904014238a295979a4843a043b01cb5318a8cdf4338233990cc60665033501a101a1e069c0356034381aae15ac1e5a013a4714c07224303225b8149c88a608028471452b2f299103e045a045b03a79318a8cdf4338233990cc60665033501a101a1e069c0356034381aae15ac1e558f2d009d238a603a2a1819149c3c053d0d05ae5d730184808c004ea062b2277d187c05c30b6b0a5642868285c0e86bae60e8b0a5656222cf0d0a1a0a171def0ed78238a18d50b280595039801d499f8cea4c792ebc8c0f033c955e46077e9e49af2303be4f240791ebc8c0e3b3c8c1d7f3c8c1cc021d059d4ce828ae4c100508e28a5643ff03ff81ffe05691e3621038103c04850243039590e6487360737a39d809003a8303308f1c80e3a84e519bfa178dd764295909d0227002f8818d547fa89ca14ac87fe07ff03ffc788607d403eaa3eb81f5e87d903a681da80f6007c102bc01984310687d24c62a9b4431d28cdf477f217740cc604e80673811c117fc124f08b90181511ec8705424401ac80d8806ec0827a15800b46536208028471452b21ff81ffc3a831e012207c08200483024201d511d5e075943ae023fc0cc205541e0221774785807414272baec852b22d790ffc0ffe07ff813a046be8e9e52d88e7e0318a8cdf4338a33990cc60cce0335019880cd80ce7034c01ab00cdc069406ab856b00aec0453422a2ecc07626074245ff04aad742a059e02d40ee1c16fc85ce4bbd18e71d3d04e566ff0a5643ff03ff877dc87c843e623e780cc23bf703bf29b443e1c295909d005f1164aa1434142e07c343cb2eb983d1429590ffc0ffe1deda1dc10ee88eee033083b5d14acbbdc4274017c4592a850d050b81d8575cc1d8e4da23afe14ac863543ff0ea4576220ff607bb03f580fec3a7f5de1219680cba0cbe0324a1c450d6c06b5037f01f857496ba541b0284af46898ddd60b5c8b5e431a218d50ffc0ffe07ff8edcd09c404e30272013940a60052c078fa1e150aa807e14c62a337d0ce28ce65959a198c199c066a02ee819b00d30069c035281ab00d60066e034a0355c763205761d908ede90b3c05a202d40ee1c16fc85ce025c02ffc153e05b542fd0983d76e80c37031e217710c9407044a9986498200211c10b5c8b7f1d9aa16d508780c3e02e8011490b0c8492041f844a9d972113028e684dd2577062c430eb9af830e86548238a16b916bc87fe07ff03ffc0aa807e15368863150f0a8cdf4338219c50ce48ce65959a198c0cca0cce0334019a80bba0662067381a700d580cd70697834d80cdc068a034a01a881aae15ac1bf6015d808a68454545a0111008783b13078faec6476423b2e42d1816a0766a0b7e42e7012e00bca92b102e101704121e85814244022fc43fc2a384afe8568438121ad83784100162ac11c216bcbb1d1d9082df94afe87004380a1ac80d6806b1036701ba4257adde21bfeb173435c035bc95ec2a7c17fe39d248c78ae7852b21ff80a1a0a1703ce2eb983d4c1001747811c208e28a56431aa198475dc859402ca816580c9007e903f70155075e23af903c62ebf80f0284e802f8abdd852b2e925739a85dd04e72bdd95e5241010df886b206ef01be00aca8ab616ad04e202728cfd43c0ceb410f7ceb9673f057260a1a0a1703ca21e810f64a2ed33a30a5642d721ec9318aa6d1066fa33996566877c4331819a80bba04e803420343c1aae2d3242868285c4c8aba970f4106355d5721910758884e2027283c3917fc06045d18a15500be2eafe0aa829d742f883c394da21f8e0fc6a9d753688a65809c404e4078721e412c0e8705470721ac80d6c06b106cf04af43424132a74feb6094b7e8ea50592aba95452b216b90fc0a6d10c62a1e1119be8ce642868285c0cc6066a1322a1ea10d080d0f06ab830f80ba2deb231ce1f820be207e053688784852b21ff81ffc07f103f923f9c0f6c07e61d42aea1914eccbaa74c8cbaa63820bfe743307fe07ff02bb815de1fca14ac863543ff0e8e074c68a761d34219840cba0cbe03f0a19250e2286b6037f0e9350ffc05dd1d2a01e15318ab5fc461f1bf183ff03ff80fe4ba5f43002f6483ff03ff874b832ea0fe5327158e081395d0fc1ff8746228041cf10e94c3f0ce7ed0d6c06c642db362f16bd3a4a1d27a7cb1749c1b1a2c3686b603ff0e7ec4da21e160bba639e0800847043ff03ff81ffe16a54b4e033380cdc069402bb0114d08a8843e043f0203d088a23da14ac87fe07ff01fd90fe286611cf1211c50e0a8e0f5d1321ac81adc05a30362037d8121e9f2c2bad07054707a1ac81adc06c406fb07cb02d643ff8741a078245ff0e854204406034382a1ac81c3ee78e0df886fe435901ad80e0a0711174606049cf31040852b219859c8456bd0d38869e469fa198c199c066a066f819d00cd208df446f2100108e0845e045fabdf835a81ba8257adc8a08e087fe07ff03ffc0d38869e4331833380cda0cdf0349819d00aec0453422a2237d11bc848961eb06fe435b01c445d18cbaa62ae295a0ffc0ffe07ff810b072b407f103f923f9c0e64075403b801ed80f9007e6195507d5825c02ffc231052ea1bbc95ab671705ae4331219990cd286630667019a80cf806a80356834fc12fe95ac0316218b50ba4272f0b6b0a5643d42293816bc863542fa017d46c3687a84382a25b80d6406d5137d062d4316230f9a02410010ffc0575054b0cf6d2b5e85de034e21a750d3c8d3f433181994199c066a034681a480d4c0690033481555430205450407a223815ac8ad7459f05f982b4b6098e98870d8238a1c350e1c86b2035b01b100df405ac42d6a168caf3c18d50c9285a22a650b0f486f0741078701df00e3ace422b58d8223c46714614ac87fe07ff810b072b485f2039a83ab80ee407b803e501fa00fea8fee03eb2198415ec0a56421901e0d09d005f10ac9040443f741b6d510922c380b1c050402868285dae0c10c9ca74295909d00af6440506c4436321ac80d6c06cd035a9584835b06e382cc85658238a29590ffc0fff02aa0d8346eac8b0e02c70e4e509060484071781d351d5e075943ae087b90cc23873027422028200229590ffc0fff1c7f01f4c1f5c0faf43ec01f640e540e5603b501f041dfc87da43e92198470e604e8042f810b40a14080f506c019890cc886664667a19a566f68f2e433181994199c06680335014340d500688035681a141a7e15ac02748e2980f46b9080ac9158485af21ac51ade86b2035c01b341bfe04c94265212e8ab842959704486611c398e1dd09d038f11c772393c1ebc0f8e07cb03e79101411c5090a04866d57040045af218d57138386842df03038182c0c17030601ce40fd807fd43f1a217c085a050a1b700203d41b00662433221999199e866959bda1e790cc606650667019a00cd40cdf035401a200d5a0685069f856b009d238a607ab2e3010d6286b20366a4618200a2959714086cd436721ac80d6806dc06db0e2b5097204114255013d109ec8532045b8140108c811ba14ac850144ffa11900a64046e445b84f582d72188008d2260f04fba17442dac13252b0804b01c3c0f5682002295916bc85bc039a03f3c1fde361b43fca1f810e0a8e0e442f810b40a1406b2035b0203d41b006b106cf019890cc88ccf479ba198c0cca0668028681aa00d1006850264a5610096007a8431037ac878701e100efc071d70d1040042ee817c40f000786038e03c3d10be042d02850cdec407c295970c4078103be01c70139c880a14ac84e81c2e21c681d9c0ede44050471452b22d790c6ab83b1c15a2c7c0b280596072f01fb411fc0c7f07efaa7600a1420d803cca14343c248a6e169802df957ec86fc46ff237fd0d640d6e035c01b340db20d6f635f0471452b218d50a2a0a2e039201ed00f7a047e032003dfd0a1420d803ca214345a62afda14aca1844ac9040441cee850a110921434142ed6de08008a5643ff01fe81fec0e6e073781dd01eec07cc03f503f580fec078543f0a3fdd10be042d02850203d0cc4866443332333d0cd2b37b433181994199c06680335017740d500d5e034401ab40d0a0d3f0ad60ddd46fd820d803ce214346fd684990f96216a40d88955a0a2b851180d6406e86ef104e614ad05ae45af21ff86fb437c2437421ba91bae86b2035b01ae00d8806fc070f81b8c0df406d06f9705ae45af21ff80d6286b546b7a1ac80d6c06b8036681b880df006c60388837fc0994b79102daa1738187c0b7e462b225580c241e720b5c87fe1bd5a1bf10dfc86b2035b01b340dc406f8036301c4420f4b7910258016d5187c0c56430901e712b0807a94234954e82d722d790ffc37784366a1b391b3c86b2035a01ad80d880e1f038081b8c0df4379102daa1738187c0b7e462b22a380c1a061203ce225582e6c11c514ac85ae431a218d50ffc06101307a170041ae0620030e81e710f52863c432501925149e053c428c014780c9a890f4597016905abc16b916bc87fe6ec70a5642d722d790c6a87fe029c829d8197c065d0324a387d0e2286b2035b01b340dd006b5037f041e90994b75a05bf21738097405b543d4a1881307c1005151c09570f43855d852b22d790c6a87fe07ff8da186e6c8539053b01984197c065d07fb039bc0eb2077407bb01f301fac07f607d7a1e150c928e1f4388a1ac80d6c06cd037401ad40dfc362f34fd0b5e43ff03ffc6d34372107fb039bc0ee80f7603e603f580fec0faf43c2aa0102c3686b6035a81ba86c5e361316bd0a5647ff8dbd86e0a07d307d701f600fb2072a072b01da80f6007c1077f213a00be21a130ac9078c1202215904bcc014100a660536035b0373c0dfc5dda14acb6f2439303b381ebc07b903df01df109d005f10ace21ac80d6206fc0d09b69c852b21e0509d005f13c2536ab1b7623e581f3c21775402104a852b22d796db036b642df030380e7207ec0787213a00be21a1e452b21410143c050d03fea1e790c24058c41af0a5645af218d50b7805f505b701e1109d005f11b0da56482b38870647072383d561086b2035a01ad81adc0536028681ac41b2c06d40375037d834300abe42d6a1321151e056404d7895f852b2da9d5008161b453781ad80d6a06ea1b4e21c682094880a14ac886e038ea13a1b154100516bca8040b0da1ad80d6a0d9e03750da71093c104a2ad30b5e482036138200a11c514ac87fe07ff8207c082004830242038bc0e9a8751075781d651d6e075c03a0a13a00be21592436b0471452b21ff81ffe0a77029c014e86cea84830242038bc0e9a8eaf03aca1d700e8285f144050b5e43ff03ffc6cba07d407d703ebd0fb20e5603b501ec00f820efe4c20262880d8c92b14d09856480d6c21ba055f213290dfcaefa0ffc365447af03e381f2c07cc47cf01df90be285de0ffc36401b27839b81facd8ea08e2b64b443701219b15411c50c6ab64242ca016541dbc078145ab217c54774d8b90e34d89a0ffc0726076703dd90ef885f1343f0b5e43ff0d8b81fec0e6f03ba01fd80f0a9f2c54020a3d517bc4c366c543626475fa17c4acb41cd81cec071d42f8a1848f9621b110d8c86b2035b01c140dfc361b1b0c23c390be2a3d616bc863542fa060488201fba852b21ff80cc006611fef0abe4d4c28b782f4817b85bf41ba90a7458720ffc0fff057b815e47d7c5bf5af8c18d10c58b5770c5b069c434f2198c199c0cdf033a023796570237e61ec203e0b5c8cdf4673263810cc6066a065b81a700d580d571a0805b585ff0d6696bce2d39169c0d7a06bd218ab444904320e8104321d7d04004238229590aa8058e02f8818152b2410110382a1ac80df8357c428201434142e35a91ae0a203808ac08ae022c023b811de075503ad010100e9c875d43a22188008dc8cdf5959a198c0d1806981a7205858200216b96b6e85b3039983efd1e6c8f4f442f810b5070c11c144488478023c81ce01cee872c4390a38fd0c40046903090118044a211ba080085ae449b81270093a0ed64777a1d810ec4861202300188008d209df4ad889f78200229590b5cb575449b81270093a0719039e81d900ed8357a42c7017c41dac8eef4302a56482022050a0382a1ac80df8357c42868285c0ec087624e25a295d33142d7959a47e6a08e08ebe42729c1c830e931e8e0e04709a9d2139009ca053002960297c6ada34490ef311721aa8816380be2040042382d5744b62880e022b022b808b008ee047781d680808d3ca14ac8e77439621c7962d8850d050b838fd0e42861203100920cce8c295916bc873303aa81e390c088705438321ac80d6806c4037e01c040e121f2c08110163849d0316c528382df90a1a0619415b05ae431a2d2646a0085b305f302f9c0c740c76039981d540f0684004200a11c108e287fe07ff03ffc0aa8058e02f883efd0ff086054fdd056482022050a0382a4af4318a86b2066fa19c50d88066306670198819ce066e034a015d808a89172047b2d06c0910043d03c72243d101e85a3041f0104523b6a2124254150b8200211c169c434ce440701158115c04580477023bc0eb404040473816380eba863447ff015500e9c850a046fa337d65668663034601a601a6e102f42d72174054f429590e3885f1080884af40b1c15920396239dd0a1415824337233380ce219d1046fa1c8508c00a170ac20e3f82c70d3080f000ef71a63ad3080a143c3e694634c203c303c3d692ecd6a14ac8b5e431aa49340be22b054302a7ee8342615920808814cc142e070543832a318257a06b2035a089c40dd806fc070b0377c16fc8c4f0547015753ed08599122206498200229590b5c853e053f81df51f3e85f11582a1435237412f9a3ec2ef9a06417740c0a9fba0d0981c150e0c8e0f435901ad01adc06b1036201b440daa06fc070f81b201bbe0df60200a11c514ac8b5e431aad124685ad18e689204014238a295916bc863548ac841000c0a9fba0d09860740e0a87064707a1ac80d680d6e035881b440daa0e1f1a1681b201bbe0df6026602d5d2c9a05a30324a243d0a422cd116ab2104509780550021282df9151c15760b5c86344607818200c7207fc43f12315d248c63160c688c77682906044382a1c190d6406b403620387c0d900d96036a01c503e58342d0238a295916bc863559ffa168c0b44090f4324ab93d147e0442032822e5c25a4b36e14ac859902d40cfe5089805280200a2d790d9206cc036a81bc42a64849848c422b9d08540bb65e53341908e118c51f7f06740c8f811c10ce806812c9d0fde4284a84194ec0b7e987e99d2831a218b10c5a861d679d0c3e0ac1219b50cdc8663066701ab00d5463060b5c8634460f018402b6418f20e0a8e0f4359035b80d880df667ed047142cd0456c487c7cb05abc11c51dbc048105ff14ba852b2aeed0c0c853822eb040042382142866f632b3046f2237d117e045e0407a108808ca08f64673a91ad0cc6057d03468aae82d7218d1152c0aaf522601a350c58862d4331830f80c3a069c035632738307063c99e503bfd0a14639e14ac84e8081121bf90d6c071102853384852b2cea509d010110ac90684c3f742bbb4282014cc257a25b114630607008e286c40364837380dd806fc02b08cc3553b08a8e02cd016a128cc3bfd0a1418c5466fa198c0d5815ac19d0213892d8c18d52dfa15920fdd018190e0aa271035901bb00df805611986aa76116fe05990abf25189402029592094a2d60e0a9fe320410dde46efa1ac80d6806c4037c87cb080cccda566e4077e427281630656632bf04bfacc6d0cc486664334a198c199c066a035401ab41a7ecab214ac85f115dda909d142e0b0e03d12cacc33a21f0e66bc84e40272814c00a58052e140322c3856d685f11959b335999b21630500cb351052b2cacc666a85f11582a1434318a08df42300f2f852b2cd085776b2b3195f8631411be88de44bfa118066368f2f4a9c2285809f21e960c6a9040455b01bf10dfc86b2035b037780dda056102b2a1664b3341631999c631477fc1244b89c18110e0a870647072383d0d6406b4035b035b80d6206c40364837380dd806fc070b01c541bbe0d9e0375037d83e580561198b101982002237d11bc88bf0210880f852b218d520802bbb42998cc35151c33090fd5864985af22df9517485ce4ced040145af216d8151c16a85461890d10cb29ec04627a20b809fa0411421204988200a11c516bc86354324a16643f568b5754ec01564151e0ab705a7a2df908228496049724aa87ff01fc01fcc073103a983b7c0f6a0f8f03e401f9462ca07f45955014280b1832d81938a177595ac3ff809ca053003c1217c463568a5642d723ff80a1a0a1703cd23d390c242d46466fa339965668663033501a540d380d57062b2c784a3bc19f119fc8663033401a700d580d56655904704e88a233987b43ff85b4e8cdf46732198c0cd4069c03560355c2b5891c6112c13860858050a0200229590b5c8b5e47ff0c9d4638232714272013940f1a87825940a56a00af4322a429c814340c0c879a4382a1c1910be042d02c601ac80d68080f437e01c040cd2866a069f8835d0c1a06111056816d50b9c2dfa64ec31ab58b98ba311c3e857a035901b340e0a04c958d704ca8219b26787ff017c58aec18f10c1c16d66382321d42160c94408660ffe19348c8a98aec3ff862ba8400452b218d11ffc04be02868285c0f348f4e42c60217c085a080f4331219990cc60cce035401ab45a9e063c460fa0d78200229590b5c863443ff03ff82b50322103c12c8a90a1a0a1703cd23d390b18085f02168203d0cc4866443332198c0cca0cce034481a840d1006ad0ad60835d0c220c1f0315017950c7885d10292813e909da14c66356ae8c470fa1c450d6406b6036681ad40dfcc87e2b9295a02c8d040158e40b5e98ee215e8640a055402c60c71514ac863447ff01434142e079a47a72c6f95a8c852d02928337d19cc8663033501ab01aae18fd0c790a5647ff0c7dd0bc615af43c121a710a1a0a17033181e691e9c8cdf02c6ad46852b216b91ffc058c18e2a1434142e079a47a72b51919be8ce64331819a80d2a069c03560355c2b5831e102daa2e7caa5416b94c1e85c20310015f0e1a4c6ad5d188e1f4388a1ac80d6c06cd038281ad40dfc058c02bd0c7311ffc318b45ff06038200a2d79638a92bd083d225bc290c132a1ffc078257260c3d1801c295914ec0a6f6357063456a32337d0ce28ce64331833380cd406ac03450355c2b582d4f0298a28d831e456104ebc2d790952159e0c070a5644e70c5e01ffc319003c12142416bc855402bd05648633485b618ce010c9884c3ff8162c3efa16bc86064382a1ac80df80b7e42e70b52c0bf81d935c13318e58c692bd98c6215e8808cc61d8c54c5e47db42d790af415923f6d040145af216d862fa0602470721ad81b3c04c958b104ca82ff02ff862d8057a5f73043333cb0ffe0272013940f1ab16c0f050401437e237fd0d6406b80366835bd881410050af419cd480885648095012bd340f0a56465f8c5858ac4255d88043ff80af40bdf18ae010c83c14295916bc84e8050f310585efb15484e71891844781118ac3429596288850418a3213a01ffc057a080885648257a0506050783d392b081e6a1ffc05080f050401452b22d790c6a8ffe02aa015e862208a6f0299814d8143c159203c1213940c0c87054383238390d6406b4035b01ac40dd806fc070f8377c0e0206ea188a216d8151c31094587079c961920abe4208a1060105c05cd4567231780c2a056142b7019250bfa54ca16bc8b7e42e7017f1704c3ff86210078242728b9301ffc2d70187a3006852b22d7909d010110ac90b348fdb413293f82132612de10460a8a203e2e7c867256a0219a0177e04b4318506150c931baf0b5d045c11ed049211ed04004200a295916bc8ffe02aa0c1d00f1a89cf184c889c40c0c8705438321ac80d6806b106d781b700df806d406ef837b80e020b7e45470c2b40fe8b0c70208a20f85b50b0c1066fa19c90cc606680331033f8101e897e425001291807410055cda79ca095a044102e6ab93c0ad086150b390a5642d723ff8096004b402e883d39149c050c18598173509402da853fb04c0831aa30b80c2a09d60324a18944ffc16b9177c30a504bfa13010ba404b50df8b0a3833e2978184241001094005cd43068315d0d50866303310203d0826237e14ac8b5e47ff01968197e2e8c43fa2387d0e22af6345df01ac80d6c0700037f02df9151c308402602128017fcbb7e0c688ffe033e233f90cc606680356035580c58862d430e018340c7885cd460f812b03cd411c514ac8b5e47ff0133409b209ce1826a32fc0a6a065e174621fd11c3e87104388a1c492d4a86b2035a01ad81adc0cce06ef01bd80dac06fe036901bb80cdc069405bf21330151c292e02b082b390aca891e0b390b5e431a23ff844e206064382a1c190d6406b4036881b540dd806fc06ef837b80e0204cc05bf22a38602e301d18062198c19fe069c03560265c603c07f44b52a57242b580cce04bfa1a0419fc866806ab018b10c5a861c0306818f10b9a851c064b812802684c04580ac29591ffc04b0025a026f9149c3d3a0bfc0bfe5f73097e467f219a00ce4b6a21ffc04a0025081735185c1e6a0cda067c03498bddc12fc84a00b9b0a5642aa027380c68863547ff0bd980f1aafa045ff017f81f6cafe017dca177420808bdf0c6001bf90fe886b60b52a1c44199c06494356819282b58063c4316a18b14da028aa5096a18741a7c857c433406968200211c514ac85ae45af23ff8089c0cbf174621fd11c3e8711438925a950d6406b606b7033380d7a0dde037f01bb80cdc0b7e42b082dfc151c0ace42b2a16d50878091e069fa11450886866a0447010480cd2203e0802847145af218d5089c22710303219250e0a8706435901ad00dd806fc035f01c040ac20b7e4b542a761151c091e03270110d083417360b5c8b5e57b18ba300c088705438321ac80d6806d1036a81bb00df80ddf06f701c0409980b7e482002dfc151c05b5434e2198c0cda067c034981a8414ac87fe17bb81735094004c044bf217910960062904df214c80a68b35208e2863557b7815842d50a9d8448f019382ce429590c6a85691497258890a52043c0324a19382b44bc485eb8ae8c470fa1c450d6406b6038281bf82080180e08e28a5642d722d790c6a86044382a1c191c1c86b2035a01ad80d6206c4036481b300daa06ec037881bf01c3e0715036a0377c0dd40b7e482002dfc151c05b5434e2198c0cda067c178f8b93c121e8528179401361159c8a6e0290015850c9285a50226046210cb29414024c213f825ec1005087804410228a1045088804e1442b010942aec1005094004ad04bf2104509602e5b02b085aa1087804d40228a11104dfcbb6d09400401452b218d10c6a8ffe026c82ff80bfc2edf17362177420808bdf037e21bf91bfe87f4435901ad80d7006d30388835bc5c90064944bfa19280a4004d8422081045107c1544466701ab42b58063c577321aa14e5a0663067b04b68316a18b15a9e212d425b21a750cca33de14ac8b5e432f0b9f5746429590b5c8b5e43ff03ff85d320b7e482002dfc151c05b5434e21a750d3c86630332833380cda067c035081aa019ee06ad0260225f90bc884b01745212b0095a079a5755214d45d188e1f438821c490d6406b406b7037780dac06ee05ff01584159c843c026a05994228c100544e216074382a1ac80d620411441f018d10c6a84d902ff012d90c92864a031e2187940e43ff80df886fe435901ad80e0a071117460581d0bba0bdf02602b9203fa429595c2218d614ac8b5e431aa1a710cc6067c02602177417fc05fe1736219780c928e1f4388a1c490d6406b606b701b4c1bbc06f6037f01bb85c9e0b7e42b082a380b381596084c2afa16bc863551388581d0c928705438321ac80d6806ec037e01c040ac20b7e54ec22a380c9c173608e28a56431aa225c231004e144dfa243d0a5204d40324a2cdc2b442959147e044209b10b5e42e7016d8179eb8fe0cf88cfe4c5c2198c0cd00cb6034e01ab01aac91c614ac863547ff017f00aa82e3603c6a273c5c1eb84e08e08a56431aa3ff8089c04cd04e70b84d197e0535032f019700fe886494b3e85a950e208712466701ad01adc066e034a035fc0dac06d20d6d21330146e09be42702a4b811ec84bc0248844d8ac90b52d704c19780cb819260cbc065c0324a387d0d6407050c0705ae47ff018150e0a870647072383d0d6406b4035b035b80d6206d5037601bc41bde0703070f8377c0dd406f503720b7001f6c856116b88b7485ba807f456d42337d0ce0867143392b6990cc606650667019a009600662067381a7019ac0d2f069b01a2819fc05dc42daa9cbc0c4c27451e9d0ffe13682da78200a15440822841205478b6a108008cdf4338a198c199c066203370203d111c0451421e0ace84170ace831aa3ff80ad20a9f16ce019251f7cad7107ff0b6ac0fe8840147ff0afdc163c0f4e4d4e21571189c0a8f0a8605dc9686212c05b4c0ffe0c628fbe82d72337d0ce48663033401a7019fc05b544bfa170c4bf411c514ac85ae431aa1ff81ffc0fff031e8b5bc0fe8ad7107df2631519be86704338a19c90cc606650667019a00cc40ce7034e033581a5e0d36033701a280d280cfe02daa15d84e5e045353a2811101e9c8ae7428602d39125e04950a790ffe02c48fbe8314816305ac02d4d452b23ff84da008df446f21180117e045e03cd2b508142c3d3a14ac8534058f010053538855c420c810450848042509c304014238a4620137e890f444b8b344208c32d80c3c18b214acad050a790a56428c014d814dc8896321425fe11be88de422e822f808cc08cf206d0cdf43392198c0cd0069c067f06429410410c838e410c83c1c2c380b1c075d428409b40236cb1107bfc10b05a5489760264a36790d6c0e0e2dd1040145af2b464099286cd46cf21b410d6406b6035c01ac41c1c0dd70208a1815151e05d80abb040145af21764176e06054382a38390d6406b6035881ba808228a8f0abb06354302a1c150d640703070f864802ee418190e0a8706435901ad00d6206c4036881b541b5e06ec070f81b201b2c06d406db0377c0e1207140238a29590c6a9bbc0c5c8192557f08401459b8b3440ca0841142fe09b18097809d7166d21585112e09bf42662110809b09fc309210471523802b3d095c048c04f3861a91388913566844af4f8dc2cdd216429590a500471452b22d79595606054382a1c191c1c86b2035a01ad80d6206c4037601bc41bde06fc03640377c0dd4090f45bf22a380a520401431aa1925169c0b3702b2a90b00ac284114961815402aec11c516bc86354657819250c0c8705470721ac80d6c06c4037601bf00dd4090f45bf22cdc151c29d842b0a2b78163c157208e08b5e431a218d55888847a0288014440a240513028a01d980f5807ad03d983dbc1eee0c6e0fdd0909d560a0b0e077ba1ec54b62050a13310712c1e7e87935636889c458d8a8c00d438192516fc8606545ea6210383417393b6c29590c6a95da1138814f14d181bd403c4219252d4a8cce034081a900bfc0b5e43ff03ffc0c0a870543832383d0d6406b406b701b100da206d5037601bf01bbe0df6026602df916fe0a8e02fb0134508780ace4b2685618200211c10b5c863443ff03ff81ffe2bbb42da0303c0c1006090305018e00eec07bd03e701fb41fde0b5f02d8818d8484e8554158282c380f0c87e252d881428318a8cdf4338219c50ce48ce6433181994199c066803350198819ce0cf6067f81a080d000d170697834d80d46066e034a033f81aae2709057fa17d818ac858042cc214b414bc0546424509988080404150228a115109a4097e42bb22658096c84da37430528121f06204861040155f4a25580c0c8706470721ad00d6c06c11500a367808c2882f09950b5e45bf21bf10d6406c0036d01c200c301476425504f48407a119447b4295916bc8bfe0302a1c151c1e86b206b701b440daa06f106fb01330577a057145aba496d0a680bb7137d04014b03a1c150e0c86b2035a01ac40de20ddf0567a1104577a10460b982dfa17fc089715cd0470431a2ae99163e059002c8816480edc07b403e201f181f9e08e6023b031bc484eab05058701e014b6205085037040145af2ada509c804e50298014b00a5c0a5f15c722ddc0b7815f143c223c790e0a8e0e435901ad80d620d9e095e841e93f82132a57128f5e07c70909d161c95ae08e2863555bc21454145e0ece03d701e250ef8960743832ac210d680b0e036a0a7a50952135a08e28635521c0adad0b28059603e281e050f18a9d80b03aac21161ca7a6484e8b0e4ad9050a15af23b380ed00ede07730909d161c0ed74c62a9b40acb4100516bcab1e429e815000a840f5e07c703e58102c242b1213a2c380f8698c5466fa19c119cc86630332819a80d08069c0356034381abe0d570ad60181914ac85ae431a218d5089c0705438321ac80d6806c4070f81af81bbe1f2c0324a19440c788c1e0316a3159173e062002daa13a80f4485c302e007ea13fea051803cb219350a3a051e05971597955b2ac6d0f92ac160802ab0643dc8687d161c06064382a383953d286b2035b02a380d620d9e037504af420f4855d4f4404ca8382aa3b07074ac002b2419cd4808841e90984884a14ac8b5e431aa17d00bea0c8e0af8aa7ec0e0a870647072383d51ce86b2035a01ad81adc0b0e035881b100daa06d406cf01b900fc092bd083d2631509948cdf4338219c50940066303328333819ce06840356034380d1415ac1561a148c0a640531556603c790a3204e904b7099883d4411c108e2894f04d7a11081e6e890f428d0124447b429590a7885180298aaaec1e3c894f10e78f378270225b8088807a842921519951c8a9b02bb61e121556a57c50f08a8e7458729f4831aa909d161c2a8e077fa631519be8ce64331819a80d580d570ad6018190e0a8706435901ad00df80e1f038a0a2e916fe25184328818740c928c564dea016640c1a19420c0c870543832383d0d6406b406b701bb00df80e1f06ef81c500dc80df6145d22a3814ac863553680631411be84600797aa2f40c92a8c01461814f116aea434428e82cb80922188d1e2f0401452b22d790c6a87ae03e281f24484e8b0e12fd218190e0a870647072383d0d6406b4035b035b80d6206c4036481b440daa0dce037601bf01c3e0ddf038a01ba80dc80df6145d216d8151c28bd0324aa3005186053c521a21474099805fe122b85934082285610f60220b8b54429590a680a6e14fa8a7ec53d6a9f10238a2d790c6aaa2342ca016540b2c0b5654ec01be11bec86b206b701bf01c1e629a08e286355213a28b80c80058c5439082e08230400423829b4011be88de445b822fc08bc0460023201e51540286b4036e81c182c0e07894b4e05bd411ec95c90233011940f40880f4280230dca9c42d791b6c070904f3a13d5172e18620c6a8c8e0647857c53e5898900e0b0b0e53e726d10fc129eb54f7a1eb80f8a7eea53d81fba536887b2936887de83be01e04fdd4100516bc8705470721ac80d6c06b1037e03678257a0b7e483d213290b9c04ba04bb055b1322c2a38ac7c2d790c6a87fe02de816f8182c0c170306019140c8c0e7603ae01ef00fd8064107fb25bf43f74298542820a6fc0ffa858e0cf306308200211c114aca99602c60a6b41e1ca6d0046fa2379117e045e023001e79142c0f5642330233c813429590a1a079e430321c151c1c8e0f435901ad81adc06b10375037d8257a05ad455f22cb80a86058c02300184811be9c300b030a56458701f8d318a8cdf467329b400cc6066a078721ab01aae050d050b856b00f3ca0861ead040142d72a419161c058e03f1a1ff50a1418c5466fa19c10ce28ce653680198c0cca0cce033503c3919ce0cef067f81a100d5806760340034380d46066e034501a501aae15ac14a3a148c0a62a94c03c82581d0e0a8e0e435901ad80d620d9e095e841e90994894f025401e7908228612025c831590c5a8b9f4c510a56428c813a4149c26621ead181c0238211c50d6206c4036881b541bde12bd1491823d9092208ce0487aa49c0998292e03ee22d3c167e0448095da125112dc05241ead07fe07ff03ffc0ad20bfe02bb05af4270429592c0e8a3f133c0e0f852b21178522407904b03a38391c1e86b606b7036780dc804ca429e21280129e051809bc079e82d721ff81ffe168f043f028dc132e099f448ba1345165e05c40bed04714f122142851ce1607146e83c3951dc05ac42d6a166851ea090f44978a36d0dc4a8ec0dc706c4436321ac80d6c06cd037401ad4d3f41be10df486b2035b01ac41b3c06ea34fd04714382a383d0d640d6e036201b901bec28db546485ac83c82a368cbe4a31c52b411c514ac8b2e02cd01630311aa6d0024882379121e8464023301b151eac86b4052701b74280416b5125e579e3ce214f216bc85ce02db267682d4016880ac2159614ac8635432c2445852b228f80b32558a16bc8b7e42e7271c85470b7e852b22739213c11c10c688ffe07ff8114d08a8848a047b2166109269cc608e085ae431a23ff81ffe2870544921840183c05b5434e21a790cc60cce034481a680d5006ad02cc256b00c78891603162194c298ca23119fc98b84334032d81aac18b60800897f42602a2010cc60662067b01a70504018fa025b2108446f4100108e08ffe07ff819b40d3406a80316a56b1196e06ad42cc23338091415444210045182d72a188506c95ac465b01ab10d5a98b803318333809808d2e034f063ec2bf410010b5c8634430801848183c05b5434e21a791a7e86630667019a80cda0679033e01a241a5c06a80356819a412fe84c04ad6018f15050862c4329810080840053144a722678228c11c10c68859002c8816480e5c0fce07eb8239808ec0c6f503705ae4316a1aa10d528d564331819940cd0069c0697833f80b6a857e45c704c082002a090101e841315fd040042d721054171c568a0b5c8662034e09cc02dac184938fc16b94fba8610030909f8c0b6a95c91405212d012fe867c467f2198c0cd0152f4339022fc46fc9fd10cc60698140007dd9213a41010dfc903d435b01b18f96416b9187c0584423401609200c85d3045f825fd11be8cfe433406728200216b919be067c046f2237d12fe88bf02e90174c096a080f43322199419bc069902c108d6834e2198c19be08df445f874443eec3ffc4fa085e10ae4a178c0d388663066f834581a5c08df42bf222fc2a349ecc0f4ca7ca461f812d0489c9c7e4e5a271f53e12198c19be067c046f213e44bfc16b90cc4069c02daa9cc10cfa8cfe4332819a01a5e0672057fa2379117e08cf200d09ef13d009e480980867c433ea33f90cc606650334035381a5e067206ab02bfd11bca71f445f87448311c16b94f2e8663034c01f75187c0582538fa174d227416b90cf806a804bfa174938fc16b94efe278602daa2e380afc8d2e4697a198c0cca0d4e0354a780834e21a750cc6066503540353c0c469c7e0b5ca77802daa1a713a228663045f937782d722e38094c057e4697234bd0cc606650803219c008d0237a14ac85ae534509c701f3e0f0f43f221ff0318a8cdf4338219c50ce486630332833380cd00662067381a100d380cd60687034bc1a6c068a067f016d54e5e274507aba13a84e9404c04252a746852b216b90b861ff513690f3e8200211c10b5c863447ff03ffc4e6085c302e1025f90966080f445f810590b02848a047b216610a480c96032605319391040082d721704e2a410010b5c86a846ab2198c0cd00662034e033f80b6a95c904bfa1301096663d618ac8c574ae315c9852b216b90c68a70542da0303c0c10060a03f12631519cc866a06ab831590a5a0a5e12f3a712c4da41e761ffc0fff022f022fce07c10010b5ca6f2453f029fc0f84a5fa537aa337d0cc60698137b01e8508d206200b0b26d214ad0a564ce889b483d0c100108e0a6d6137281e951dfea6d0046f2237d119e0466022f022fc813416b9318a8cdf46732198c0cd4069c03560355c0b6a95ac1307a18801dec95c9425d0a5644f789aa14d808a164d8d18c5466fa339937e28663033501a700d580d570ae4856b1097429592dd08a4e133ea383d0a3099e2318a85ae431a2337d0ce08ce64331819940cd40684034e01ab01a1c0d570275016d52b58260f430e818f10c1c062d42f08170cffb429591dfe85fc0b742293812ee07054707a1ac81adc06d1036a81b90137c84cc534603cbd08c00612046fa337d19cc8663033501a700d580d570ae497c4852b22858c53c11c114ac86344288814480a2607b147bf299881e7e9c4b03c9a285814ac96e845270383d3c100d6e0372053c8238229590c689011095e86ef10a080533029b01434142e25f212fd098304cbe8512028981ec51e7e8f7e4ce8a11a40c4091660c6aa6321322881750ce28cce0337017f02dd084b808c281c150e0c84e1435901ad0088806c403760387c1bbe045142b0810f02af024870c9305ae531403cbd0c240460046fa337d19cc8663033501a540d3806ac06ab815f00b6a95ac0316a1708e1a416b90c688c0f030501f890f3aa5e74c62a118014ae71220b5c86344c62a337d0ce08ce64331819940cd40684034e01ab01a1c0d5702daa56b04c1e8620030e813a80f24863c430901180146c277a0b5c862c42e08c56831aa2fdc0c0a924d0382a1c191c1c86b2035a01ad81c3e0709038a01ba80c3425f60324a1664328410010b5c853e053fa46f82d102a7c48c093d216af0470431a216400b2407dd47ef21e990f3099d1423001848e89c16b90c688608030501f890f54a45a318b15ac433186ac8200a11c514ac85ae431a218d508b408b6074783a580ea20eb7074f21d790a1418c5466fa33990cc6066a034e01ab01aae05b54ad60184018ac862d461b818800c3a05e103a2a18f10e828a17025d019280a0286dc436ea1ac80d6807050388156b8200a11c514ac85ae45af2139009ca05300296014b814be256b12bc895b108b408b6074783a580ea20eb7074f21d050e84875e4c62a581d19be8ce64382a1c190cc6066a035901ad00d380d57036e01bf00e02257f05bf21738439c05b54308031590c40074545270285c4ff416b916fe20ad42daa1834187c315a08028471452b22d7908720877071f258092d501607429b014c83aec7f0a49d0951208028a5645af218d10c6a853d02a0015080f5a07c603e7090ac0fa0878a43e1a581d318a870543832337d19cc86b2035a0198c0cd40e1f06ef81ab01aae064942b2a19440bfc052902d4018f1485e8c1e061b8c568238a295916bc86354ac907ee844e225070324a19440c0c87054383238391c1e86b2035a01ad81adc06b1036201b241b9c06ec037e038581bbe06ea06fb02df916fe0a8e128c24af43fc2855d42998285c3ed08c4f02cd016a048881ec0121f05ae431a21e000f0c0eff4787a1df41dee18c5466fa33990cc6066a034e01ab01aae1e8e0b6b047145af216640c0c87054383238391c1e86b2035a01ad81adc06b1036201bb00df80ddf0375037d816fc8b574547015a10aca9f6802b0a15750b4612bd0487a11083bcc11c514ac8b5e431aa16e40b6c16e84ac907ee80e0a870647072383d0d6406b4035b035b80d620d76036201b540dd806f106f78387c0e2a06c806cb01b501bbe0709038a036fc0dc80df61254819250b321bd405aba19410c34a4b542d18243d4972850d377907794feaa110809e213620802847142b082d3d3f56892e024b02adc151e05590208a12f042bc18d50c7a0bf6125001584490e078003be83bdd24dc11c50b440a9f09220591c573c2959490e078603bca3bfd0a5224764c62a6fe4186e0c4e066fa14f11dec8663050fa11a40d080d0f0276130b852b26ef1257a053349030ce649228c568200a18d5388e84b8123b21385099086560254045f9112c104608e28a5642948711d48a490be425c18b208842b3e1f3e9c340f2b0cdf4b9b85858673a19d10cea86630667019a80d50069e0357056bcbe2425b8264c17f40b44060542b8a1c150d641bc608d20cdf483a89f68200a90d1112c0498421484e182d401690159e8442121f18c31aad15910deb06a846ab2198c0cd0069c068f056bc557c14a921a417f40b4490be19be86724331819a00cc4069c067f06428098098fa12ff04e52b2d19090e29a6428f11c11c5303a090f4afb12448df899d18302a5750a994129426044bc0200c100516bc854002a11fab8200a11c514ac8635422708d7c47ea863d02cc865f50c0c8499024d029b80e0a870647072383d0d6406b4035b035b80d8806ec06f781bf01bbe0714035e01ba81bec065045ab28ff4121e8410020501030086c23fb42af22a7c5a7c10053fae11c60802847145af2243d44f0081f16fd0a5651d1a14100a7005330ac821ad80d7806de037501bf80e14070e11e508f5147b023cd45af216e836aa23da11eea397c0e748f5a36da8751075ba3c6839403a58db6c1c941d1e7992479a9b5547a50741038e9b6d85af28f350b74223f11e31b6d91b8238dc1cfe6db608028b5e42a0015042ae4100508e28b5e420801168116c040a020608dbd0b6c0e9e4e23a18d52c0e87054707a1ac81adc0e1f06fb019250b58865611d301d790b10044e021b0631543741bf14281a371852b21438186c18c208028b5e512308e751c6e0e7f42d5222611b828b34471822434200a11c514ac844e029a07ee90874087602048205c086c21ba445504014238a1168116c0e8f074b01d441d6e040a020601d050ebc850905af211382b2086b6036f01ba8086c0e9e42c601579437418c542ed08b3cdf8c18803a2c564408028b5e42270373c0dd406fe0c0e82df9151c1e72455f2109846188436420481028f964100508e284be11362207c08200459022d022d809040e8f074b01d441d6e040a0206011f011fe159205af218d50aa822be117e08c2c465aa33305bf218190e0a8e0e435901ad81b9c0e1f037501c380c929e724319219580caa055342b492ab831aa1bf10dfc86b2035b08540d55c2d790c6a9ede452b218d5089c06064382a1c191c1c86b2035a01ad81b9c06ec070f81af81b6c0701038481ba80c929e725186229b8461e04430b54215850ad289c2415a84a904f3861991370553852b22d79143c050d0ac821ad80dd406fe038101c2816fc8619054701735098a2afa14ac8b5e42e7016d845d88504050f0285c0a1a075e43a2a1d0d1d3c858c0c62a184912942959459a075e428508b250a641590435b036dc0dbc070a030c03a790b1818c5427a8337d19cc87434331819a80c24069c03560355c2b5821ce062b230dc0c4005010e8b0635513922fd80c4889d20c6aa2c10324a2fd80c0a8705435901b70dabc1c410d6806dd36af0a5645af218d50c7a064a02cc865f50c0c85340537014e00e0a870647072383d0d6406b4035b035b80db806ec06f781bf01b2c0ddf038a01ba80e1c0df6032822d590c1a227805bf21738169e85ae45af21ff81ffe0a9f074f215710b121a4102a181d790c2c063243a1a2ed8141e098f4c62a128012be8cdf4338219c9099a06630332819a00d3806a0035181a880b6a8bee02f30b8f85af22e583ce49f660acb06054b6b06328324a607070fc17f40b444aae0c6a9b520c0d04014238a295944948504029c02878142e050d0db6a10e410ee072503940397c0e74073c439121c812b9e8b2e02c60184808c01334446fa188019be8ce64331819a80d580d570ad60c568200a2d792b2c224442a001504f2c488e42b2086b6037f06db508028471421c810e810ec08772d7704014238a295916bc8635429a07ee90872043a043b021dc2af016a80f6f212e02dd08705435901b5426f4564435e414c8f04410010b5c842c1101214f40a7c0a7e053f81ca01d2c07680ac907ee836da8b0e0e2aa404444221fb716bd0a56450f0285c0a1a0f9f43d0a1e550f84861202300188008d2058042c2a5cdc6974100514aca184440f810401d1e0751075b85648438e8b0e10f7212f843da8504050f014340ebc87434219a0d8821907418265213250940040045af2217c085a080f42c7019890ccc866943af23a790cc60cce0335014280d0c06a80356834fc2b5821ce0d44225580952074343a1214640c2469a20b5c85ce025d016d50e8a861003100c56852b286d50a70043203a0a13290c0c8705470721ac80d6c06fc03751a2985af22edc0bb2055e4f8c06058200229590b5c8b5e431a218d532fa1590435b01ba80dfc043202198217c085a07414407a56710abc8abe4331219990cd286b205470198c199c066a070f82df919be06ad069f819250b9c0bb70328816d509928e9e431e21410143c0a170286816240c26205d506b87439094085f142fa85aa08e0863447ff8164c55fc1624396c85dc42d48725072f810c90b64100516bc8540039482af90dd086ea435901ad80d881f2c2c372169038e87ee8db6c295942968499024d014e02b2c04714ac90132542bc181d121f04014238a2d790c6a8439043b81ce82af016a80ced019254298073c4a3d018d50e0a070d0ce7860583149f0b8200a11c514ac8b5e4ac8256480d6c0d97037501bf842641b6d421c821dc081216a802af22df9176e04c94264214d80a1a16024266895f8200a2d79093c093e0991062d42d7218d1183c06100c9505b5852b22c383fe885040299880ed097c050d050f0285c421c043302382844908e4047503c9a3cfd10be042d0803282bc3d8c840d0f9c0796506c07d082382239808ec07a643cc2217c085a1006433181f7519be816a08008634505b8839c0f3a076103c923cf910be042d1055a3cbd101e864a0310011a40cc886664667a1994199c0668034401ab40d0a063c4274814944fb4100141c087aa442f810b40fc4a0b0101f0400442f810b4101e866243318337c40ba86120200211c10b5c863443ff03ff81ffe085f021681180101e866243332198c199c0686069701a680d4206a80356856b018ac862d45cf817950b8405c302c0a13c10c9809160b310400439021c8910be042d0407a1cb50cc48460023490d98547012a42e6c10010b5c863443ff03ffc10be042d0407a19890cc886664667a198c0cca0cce03340337c0d0c0689035081aa01abc0678034901a980ce80690035681a14157e205d5043a303c0c100b5f02d89ec28c0e20858310154a831a218d50d8806fc070f819250ca2063c502ea56b040b084e30296014b808a0089f0238216b916bc87fe060f031590c5a8c3705cf817950bf20b7f02e002df90c9a8bf60597854c911ec859e02d1012510ad804660f4907e447aba3cf908d2046008dd15ac060f011c108e285ae45af21ff818ac862d461b82e7c0bca8b7f02e182df917ec153242d20243d091008f6501fa28d80f2486201e5f05314292013a809dc1e4a08008a5642d727fac0864078003c3010cc4026858e0787a3bfd10be042d030e832d8101e9538433121991199e86694331819940cd0066a035401a200d0a0d3f062b218480c20077a4274816d5142c05d1077b2149427d4100114ac85ae42c703c3d1dfe885f021687a81101e8610033121999199e95614331833380cd005c3034301aa00d5a06850ad6031590c4004ea077b228580ef4846013bf0470431a27f610a22072503b301eb42b241fea02190ef788088132909929644030321c153fc286b203621f2c852b22d790e0a87064fcca1ac80d6805320f041fa68fe01fb5821c821dcabc4100508e28a5645af21c740ef28ebf0dea014f10ca085280487a1108092084d842b421070172e09e612bd15aa0e0b096f2a930e5f03b701f182b2404320fdc87808c0e9f2c85af240443e361bbc3511040145af27ebc3f54849e021915938200a2d790a8005413e3305992b1f159202199fa3852b27cc831ac1bf01bbe1eae16fd0b5e4f7687e310e741a87021901e1920221f1b0dde0b7e852b218d50e0a8e0f4359035b81c3e06e40324a14f10a540caf032c117e82c707ca03f1084320e3b0471452b22d790c6a9a870c0e87cb03eca0b7e4547018190e0a870647072383d0d6406b4035b035b80dd80e1f06ef81ba80dc80df602aea14f13ed0859902cd019250a54243e0aca8b5742b705618200218d10ffc05ce021903bfd1e1e9f4b442f810b40a14064a0407a55850cc486664331833380d4206a80356817952b58063c43080187462b4100114ac863543ff03bfd1e1e885f021681428101e95614331219990cc60cce035081aa00d5a05e54ad60184018ac8620077b25ba10e0a8e0f4359035b81c3e06e42b070471452b212640934243e14ac8b5e48088132509949f0b0b2206ef03e360b7e4f8ba12640b52511a3d160a8e0dd886068ae50e0e852b22d790c6a99da05bf219250df886b2037101c140a788caf0c0b04004200a11c50c688635421c821dc0e78872d4abc05aa010be042d028506768101e86494331219990ca20663066701aa00d5a15ac031e2307818ac862004b707228200a11c514ac8b5e431aa146014dc05320f0407b543dac8439043b855e02d500b7e437e21bf90d6406b6038281c442ccc181637a87b06080085ae431a21ff8181e060805af816c40864058e042f810b40ff8880f4285019890cc606a103540179462bc7af0303410050aba85534215166385af218d50e0a8e0e435901ad80d6206fc070f81ba816fc864945bf81944f53c11c516bc84ca4d1721730123e048e0ad1058e0547015753d161ea102190f0f8219010010c6887fe077fa217c085a050a0407a55850cc486664331833380d4206a80356817952b58063c461f0307862b4100520f499cd44ab82158208c2d790e0a8706435901ad00db806fc03808690516fc8c3e0547031590c1a061202e6a25583a1c15d43212190a356f0a8e0ab91e640f34879b415ee79ae181c07ec3cc10fff0f339e2c83e301f38f3046db51f9e0fef3cab0fff07afa3dbc0f786dba08028b5e47ff879550a80054103e0a2bd82b2086b60375055c857b82d790c6a8fff0f17878d5182e060c032201f653c269e2442848181908e287054707a1ac81adc06c4036e037d80b5a85ac448f8243d092c07e34280063151eac862037e3047145af218d53c609e2236db0fff3c590fff0f14878ac1f5c5c1636da85890fc1063547ff819100fb2858c0b03060682ba992e82fa017d42be287054707a1ac81adc06c4036a837d80b5a85ac448f8243d125c138234463c3a08e2863547ff03ffc0b28059503f321f5115ec15f616af047145af218d51ffc0fff05b7816e00b7205ba02e7016d83be6859402ca81f990fa88af605aba37d91adc0e0f2dd10ffe07ff86e39161c1d8f03f803f980e62073203a981d501dbe07b507c781f940faa9de0427286a2c3c1416b91ffc1d950ed8876dd0af415920e3683ef93778078242840631519be86724331819a00d380cfe02daa6ac812fc84b00ee321ac80e0a5ba208e28635436a837bc0e060e1f038a8192517ec0624032ca1771153e05a6449704e182bd017f00c0a8e0e435b01bd458f429590c6a8ffe029003278147c079a42bd067982b2406064382a1ac80d6206c4036881b54377804cc03c1228383b3207f442fe1acb85af218c5176c0baf137d057a0ac903ff80864078248089bbc8200a11c51ffe1d494437010e410ee0718071b01c940e500e56472f81cd40e740af60ac9055e03aa20e574ebb075d1085804320d24071d8272869e038ec16b93aa4058e039e21cb50a1418c5466fa19c119cc86630332819a819fe0684034e01ab00d000d0e06ab816d52b580610062b218b50c4005c302e0013a834ec04ee04cb81c8109a0594638a61cb60c6a8bf70302a1c150d6406f1070f8456882ec100508e28fff0e972115408b408b60717839f81d1e0e9603a6a1d441d5c0eb7057b056483a60058e03af23a792dd09a414382a1ac836e410c837501d0608e0863447ff873dd0b20059102c901f4d15ec15920dea071b414ac858e0dde03f790fba87804219014283a101c47428e81e610c240460046fa70c057fc11a0803410010d388d3f4331819a819be0669046f211a0407c18d517ee06054382a1ac81c3e07150324a16880cb29574061b81e9933a28469066fa5cdc2c242d790c6a8fff0e3801f580fb0072a03a601da41ebe07c00e6c01f4517ee05780302a1c151c1e86b206b701b100dd806f1070f81c541bec05600dcc819250b4411890cb31cd44272810c80a10640208e08a5642d7218d11ffe0efe4e39871d80b1c07da43e921428394418e94c62a337d0ce0867146732198c0cca0cce03350339c0d08069c0356034381abe068a06ab816d52b58061002e1817000a628c564329818800c7887a3427501935097404ee059784ac41e5c9c7811ed0400452b216b90c6887fe07ff8217c085a080f433121999199e95614331833380cd00686034481a840d500d5e035681a140bca95ac03080170c0b800531462b2194c0c40063c43d1a13a80c9a84ba027702cbc25620f2e4816214780922413e1ffe04330e2987d287ff8139032923c5a15ec1bd40e33218d50d6286b5435901ad80e0a07112ad70471431aa703517ee06054382a383d0d640d6e036201b541c3e0df60324a168824881abf121f04320efb05c6098105ae42ba9bae82d7215d43212192c02daa6428ce84184808c008df4a3a89de8238a2d790c6a96e842fe01c150d640d7e036881b541c3e071502660192509c0971344df224b8176c19660c24046002c02237d1a5e86650ce1040042d7210180e700e774284056090cda866e4331833380d3806ac0355016d52b9215ac0308062d876b2142012fc867c467f2198c0cd00ce703390237911be88ce022f08f682a3016602bf45ba10c6a8705438321ac80d680d7e036201b440daa06ec070f81c540dc20ddf02b08192517ec1bf90def1be28238a295916bc8a3f0487a16900cb28bb637d30cdf46732198c0cd4069c03560355c2b926306080289be4270a225809aa041145478ace8238a13300a4488f72e270471452b22d790a3c051d0487a13300b48065945db09be8200a29590c6a844e02900327c0a4206064382a1c191c1e86b2035a035b80d8806ec035f0377c1bec1b9902b0855e10aca88360887040145af2673520f492bd04bb01764176e04114302a10741c1c95ca0abb1ba90aab19090c960669d152c05b542e10aaf8b74217f00970070548c2841490d641b46080084704224826d908a289b7425881498ac3411c514ac8635464f8148416ae85a3121f06354324a16880c4854ca1ffe1b384dc386e0d0e6a0eae0da487d687ff8397c0ea21b490fa704014238a3ffc36f48439021d021d810ee1a7c1cad1b6a0dbaa39f81d1e0eb736cf0fff0db926d243b4c3ffc36d81b6743ec22bd82040181a1ffe1b491ebf0fff074b06d243e04100508e28fff0da406d2908aa045a045b038bc0e9a8af60d43056410ebc86b6036f03a790b1069060c6a8bf70302a1c151c1e86b206b70387c1bec064942d105ac8cb1217f0d9d410b0367c043207ff86ced15ec161b435b01ad40dd46a72086407414d339a038d118efe857b04080302c3ff81ffe07f007f301cc40e64075303aa03b7c0f6a0f8f03f281f5535541a0307ff01e0909ca1aac4382a38390d6406b6035881b100da206d5070f81ba80e1c1abb03fa21424362a842c353904704238a29590c68863547ff015e8353885fc0d65819250ca21ada428e828fc0f34890f424886bb12b92869c434f234f90cc60cce03340337c0d0c0689033a01ab40d0a08f64ad6018f108ba0531460f811b113bc84f809d5040145af26b882a6485da05db0157109c28a8f021204118238a3ff8125c04e147df212c0162c18b812ff0ffe03c6a13302d4a8cce034501ab409c089be4ad60111012ee05314a8ca14907a7411c514ac8ffe0290014840f1a84cc0487a5a9509220cce0b83151985af216942a648bb6231106354319a18c9193c64820a10191b4667019b80ce85bea14ac8ffe0251812940f1a851d0f35057a2dd107110c931a940cb6a10050e0a8706470721ac80d6806b60358836580dd41a9b420c015e8d4c4295912bc851d095d0401455f21579151e5e1616bc857a08088564834fc92bd0264a1ba90bb2572e1ffc04e40ca4878d85bf2607037e42d790c6a99e60319a18c9193c0baf03121a30895e8686083d42bd82b2086b6037f16bb82720652471f416b919be86704338a198c0cca0cce034e034382d1e05b54b28818400e40846009e104014238a2d791ffe0455022d022d81c5e0e7e074783a580e9a8751075703adc0eb8047c057b0564832fa1590435b01b780dd406fe038501c3834521a2e05bf21738d23c12e0264c3a790b121a4103af218cd09e430da0b5c850a0c62a337d19cc8663033501a700d580d5702daa56b00c200c56461b818800a001d160c9295d50c0b04a904ab014890c0c95d00dc30b5e421601325157c855e42e616bc87ff868800fb2658a15ec1a050ace21ac80d6215920264a684c0802855e455f22158151e10462b221baa080284e403c82581d09500705470721ac80d6c06b106cf0104512de1326257a981c0d63047145af218d51ffc0fff0cf0a30580c180e7603ae018f81fce87d9457b06789257a84350358a1ac80d8006da037001be00e0a05ad4b038247c0a44846109ed15910e1d05750c9606424ce74564826543ff81ffe197b0ce501cc80ea819cd0fab0b5e470fa1c450d6406b6038281bf82b3c18160b140506261505440ab106550c6515af327b057a080885648a3a4100508e28b5e47ff86691081a0439043b839590812047d057b056482b20997d04c7a1ad80d8406d806db81bf80e1406064383258650d6806290370814892d50046105bf2186009ec84ba13af192c02ba82a582aac100508e29962457b056410d6c104346db81c280e1c0459045b0102808f8197d0303218d5089c070543832383d0d6406b406b701bb01c3e06be0370837d80c9284430291216b10b440656027b215840c6416a80c3105990afb05ad852b2148032920ffe07ff865ac0e64075403eaa65c02902180a0c6a96680382815e830346424ad7c100508e28fff0cb1a10e410ec0e56457b15d38cb082bdcb82c100516bc8635457b0581d2b2090434382a383d0d6c040c0359035b81b9e06ea037f0387c1bec0b7e4324a16b1151c05a202a9855c825c017f03284098f46cf21ad81c1c180a09a6060244df21c150d641b560b5c850a02c6864c931d6192902ac21714be242a58161e2abe0a10647a0b5c858d0c84816d5152e0aaf4346a5cf03474187031e41ab10d5a86ae4331833380cd4066d0333019d4ac6c1890324c28dc47b46401161c0af73107040042d7219980cfc068e04bfa1301321e05b54aa222e380846155a08008a97025a81559082a203e2dfe16ba0d38869e469fa198c199c066a0336819d00cd256361ffe18fc0c7907da860f862d85ef98f485c705b58200216b9096404b102daa1298407c2bdc0b1c60f61ffe18d84ae4a1a710cc607d2466f98c5835425cf035543ffc0fa498c54673263810cd40cb7060f0355c316c18d119be8ce64331819a80d580d570ad6188f82d723ffc0fa498c5466fa19c919cc86630334019a80d3806ac067f0355c2b58097f4316218b50ba454e62a2688ce11bd0668067f097f8ad6062c82d721aa11aac8663033401a7019fc59fa0a52295a0b5c8634433e233f90cc60668034e01ab01aac05b54ad6018f10c1c18b60c088705435901bf08204147429e45ba05bf42d7917ae0bce16fd0a564811213a00df886fe435901ad80dc406f8036301c44308005ac42d6a5784308414f20bfc181217fc18120d641b120c78861d0c5904704b4e05a9511ec8cce022f028dc10fc0cee122f06b40e290471452b218d51ffe183d42ee817c40bd8104045ef83bf90df886fe46ff21f6909ca06b2035b035b80a1206da06df01b880df00708036301c440db216fd0c20016b10b5a859e0af082cb83084053c4c26819250b4805a20827a1f450fa484880246818600b1017a8450b03cb90c2404600be508df87ff81928166c104f42488168c0fa287d242c405d792f96544e08e295e50c6b0a56424c81268827c29591ffe1823428205c150932049a029d0413d0d8886c64284014280a0c0a0f035901ad81dfc87da43d1a3cb90d9a06e8038681ad42f305b1230368a56424c812680a74104f436221ac8ace4295916bc8fff0b82a29bc0a6605360ac8256480d6c06b5036c036dc1b7e06e606e781ba80dfc070a038705dd90b9c05b60bc201f452f1e1798077f25fa00fb4850e03032100516bc86354382a383d0d640d6e070f837d80b5885ad4bf6219380c6085da2d9106354324a30d80cac18c20c52040145af25f8c2d9218161ffe070543832383d0d6406b406b701b101bdc0df602d6216b50b3c0b2e0be1a1928166c104f42c6012440fa4975e4a89a17840c200cdf46732198c0cd406ac06ab856b0316c11c514ac85ae47ff818600b3a858c0244012340fa497a844f7828581e5c846003090237d19be86704331819940d08069c0687013a80b6a84a513bf047047ff81e8d13ae0a1f4234827b911bc84a0066fa59dc0cc608f64677811200a48125208028b5e495e82af90abc8bb702a881321083a104608028fff027283bf9097012bd055f213210abc841d02a88411831aa2fdc0c0a87054707a1ac81adc06c4070f837d80b5885ad42d181688af1c2d791ffe0b7e45bf85cfd0c9406064382a383d0d640d6e0362037d80b5885ad42cf02cb8166c104f42488168c0fa287d24b8f811c10b5c863447ff816242a268cdf43382198c0cca0ce7068f81a440d3806ac0358019d811ec8abf02daa18f108bc0bef0310815380ad4856d444f0245d14bc0a570ca917360c0d0b17023008df8331833380cc40ce70337158d833186988238a18d50e0a87064707a1ac80d680d6e06bf01b100da206d5070f81b501bec064942d6216b5195c05a202d20413d123c5c762e1c04321dfd171b026617138200a2d7909b085cc025682af90ab8842608230401422701381137c884f089b040145af24af40abc8abe42a9a173010ac13220888138214ac86354b7e21c151c1e96e62dab0bbf02f105b584e70a56852b22738303411c10aea0453422a21120a8b410010d38869e469fa198c199c066a066f819a411bc880f441f81194a8cc29590bf85b1608e28a564382a383d0d640d6e03620387c0dc80df602d6216b52bc20b360827a24bcb654546870741ac81adc06c4070f81b901bec064942d6216b50cb015e104e7053c82ec015710abc84190a9309ce0c0b0b5e431aa18c90c668625030b030b8acdc1110229c2edc5bf4295916bc863544e7055e02d500b7e42fe018150e0a8e0f4359035b80daa0e1f06fb013810c9286580b590a8e0303255d4567410010ccc067e034f05a092b9204c044bfa1288b484100119ce86744b3ea59dd0cc60cce05df012880cf8066604bfa12d4407c19b80ce806940b382223c0cdc0683034501a500d5a15194ad601498b31416b90cfc069e0ae48554c2dac16b90ce8967746670128c0d3c16d619ce86744331833380cf8069e0ae484c0823821ff81ffc0fff0a8ca23d90892087e2c3b06b2070f817f8324c111026f458a031ac10a024c411c10c6887fe07ff03ffc0a62851c051b818f111ec888f0228a114d099c057642fc09b782489519852b238f90a3a580a2a2c134608e28a5642d1014a4248804e04226090f8200210c0af34100516bc8599030321c150e0c86b2035a01bf00d7c0ddf038a058c816fc89760208a1068083a15a214ac8b5e42270255c172e05cc0254819410ad08521088705ac42d6a168c0b4405990af7064983ff03ff81ffe066d0349815d822a41ad80d8c06fa206f06354382a38391c1e9020435901ad81adc073c470f81c381bec06334319216b10b5a8656032706498afb8a568707240810d6c070e2beb04014238a29590ffc0439043b039bd1c7c89cf0303257444d7c273c303457646fb42d790c6a8c16031987fd85af218d50be8180608e28e1f4389a1ac80d7006f806c795d782cd090f8217080f849781960209e8b360c930471431aa327c123e064942d2104f8abea1b911adc0e0f0c0d090f42cd05ad870fa1ac8382c26b90c0c86d4435a070682d6a1be50d680ddf159f06b62b3b06b60dd505ae45df017842dac100108e0863447ff81a710d3c86630667034581a5c06ad0ad6216400b24078042bf22bfd0bc605e1020a05468a9d86ad8687a198c343416b90bbc05e00b6b15480c6906b21c3f06b2037e0b7e8200216b90bbc05e0042f010c40b6a880f469fa19a8334c17645bf43838302c1c143034192516fc8711435b06fe822185668200a2d79093c156946cf21ad81c1c181a0c0c95750acb04004238215d42a8e0453422a21120101e843d11ed156f080311f50c9304004238221bc087011460ca2192608e28a56431aa14540a2c14f20b3206064567a516038342959149e0c4e05fb065984ab0b7e8265213250954558e095410460c0a8bf60c930401452b22d79127c0ebf4274098f825c841186178650831a219890ccc95384331833380c3a554a08e286cd46cf21ac80d6c06c4037d12f6825184c0835401ab40c788cb72a7904fc44fba14b409d2861218ad04a808230cb6210d05750447045382a68aae8200216b90ccc067e034f0203d098084a60b6b0c1e0c5b05b54667069e830805b5833124c990cc60cb60354062c835a0710831aa387c0e2a5372080085ae433101a101a1e069c0407a13a40b6a88cf061f89f782002203d0cc4866443318199419be0cde046f2544c46b41ad8387411c10cdc06742a2b087e11ed08f6443f04518200211c111be88de422f022fc08d0409a084a104614ac8b5e431aa285c0a1a0a1e0299814d8098814f14378a1bc91bcc8de7435901ad00d6c0d6e037c01c400e180e2e05aba16640c9294bb0cb30401431aa505029ae86b2035c81b000df00b5742cc8118829b604114359a1ad50d6806b6070b81c580e2214bc032c86498a6c2158c0ac4107a08982b9a08028635435881b440daa0e16070f81c54082294bc032c819250b320b57437ca1ad00d7406c1038481c5008c4136042a40107908980441026604e085af22ed8627c100514ac8b5e431aa1ff828e6872603a403dd90c8011850927852450a1a0a1e0a49017c40c0a949a4382a1c19282806b2035a01ac40df8070103848104509700b7e430c94058302a1c151c1c86b2035b01ac41b3c12bd099104c122311483488c2100516bc94140261818150e0a86b2035881bf0082284b804ab8b7e88ae018150e0a8e0e435901ad80d620d9e28e909ef0c5106b2037e012e05bf430fc2dac18609864488833844af42654100508e28a5645af21ff825560e6f03ac83f5825fa14044a0a050c0288c14570208a12e016fc895702a4051650a700b57437c21ac80d88515217bc514e0d68377e08e286b14a2186b58a1a890f8200a11c52896090f492221be10d6406b1288f0401436321ad80d6a143f08230471437e21bf90d6406b6037c01b1897b4100508e285480a1a8243d0d8886b203668377825fc132a24888440037ca1ad01bbe15a20802847145af218d50b3405990487a1b110d8a86c646c7a1ac80d6806b6035c01b340e000708038b01ad40dfc0713025c010450c928b7e44ab82f78a08c100510ac084f15cf043502652295916bc850d050f014cc09820619032ca2ed816fc85480b9b04014238a295916bc863549d284f450b3405990487a1b110d8a86c646c7a1ac80d6806b6035c01b340dd0070003840385c0e2c06b5037f01c4c0c9293dc0208a4f7416fc84350264a13210a66041d032ca17682aec15208c6c2959258604c9450b828780a6606594627a15480ae285620abb04014238a29592786090f436221b190d6406b6036681be00d6a0b57429c12de8200a295909341244437c21be50df492e6435901ad00d6c0a170286828780a6605360358838581c3e0715036081b201b2c071406cf04b6908028b5e431aa16d89654100514ac8b5e49aea12680b341244437c21be50df48df7435901ad00d6c06b8035881b440daa06fc070b0387c0e2a06c8036a0377c0e280d9e037284dd4270685ca0981826392586104608028a5645af22df90baa05d60975a2b9d0a641376044b8411830904f0866f88df822012f48200a295916bc8635450b828780a660536026304d780cb2064949af82df90bac0ae7444b81045088009be426c04cc830d065089760b5e89768b5e8238a295916bc86354487a1b110d8a86c646c72363d0d6406b4035b035b80d7006cd036981be00dac0e17038b01ad40dfc06d2038984ced142e0a1e029c014cc16ae85990324a4bb432cc2d790c6a931505aba16640c92932a25eb061202300237d19be86704331819940d2a0d2f02be0aff852b22d790baa05290cb306344331219990cc60cce035401ab418ae8c1e0c790cdf4338a198c199c066203370411d087c114614ac8b5e429a029b8261292c304c72172817ac2dfa08c213d609d227da08d2237a0802841144df21331088204a809b1040145af217280b92098e441705688238a1bc50de486b2035a01be00d8a1244121f0bde16fd0401496901241105e263a08800490420e056882ea8c4f82e40650852b218d50a788659029086498200a1be10df486b2035b01ac40de20d9e0264a263d25860418082312d5026424b0c0822844020e50401496904b3c208c1005088008370921040142040257d08840463092112c00208a4b0c09908b970328049d8324c10050848042615cf040144ab81100839c1005086a41da08e292b10487a49110df086fa435901ad80d620d9e20f506c4436321ac80d6c06cd035a907a8200a11c514ac863548c2849342488124f082e849a822b806054382a38390d6406b6035881b100db806fc070b0387c0e2a0d9e037501c3824f60b5642d6216500b320534029c0243d0c92865944c7a1168116c09fe0940015710ac415c616bc85da05bf2313d172e18ce08e28635493a82d5d0b28476e189e196608028a56429a014e00992898f420c0138523b6889703a904118200a11c516bc863542580491d0b28059603a9015c515cc842805db8496c0be2181608028b5e4382a1c190d6406b4035881bf01bbe041145bf215202b2c1bc523061bca0df08df64359035b80df80e0f22ff115c24870ce643350d5788ab0a568200a11c50c0a87054383238391c1e86b2035a01ad81adc06d1037881bf01c2c0e1f038a845f90d7c06d406db0377c0e02070906cf01ba80dc80df6022c822d80ea2040a023e122183328d0e852b22d790c6a8ffe08fb016b116ac85340537014e00b320649432881965186e0bb605bf22a380ab88abe42a5010b009840e9e42e6a279c0b12061943a1a189408c00a0f03a2a237d08d20cdf43318343c0d300d37027e216190a4816860b1c47d2149e14f214ac8b5e431aa12e012dc0c4f05bf22a3823cc85aa02cc842890c9285330cb30a56422702d5d0ad08a6e0834a110d0ab404c20573a137026b4100508e28a56431aa46580be2058e0302a1c150e0c8e0e4707a1ac80d6806b606b701b440daa06f1037e038581c3e0715035f01b501bbe0d9e037501b901bec111408c4045f90814047c08d7019250b320b57429a014e020d289be44c7a2adc856429590a5209be432ca133123460b57429c041a5131e8ab721570a5645af216a821448a17029b0313d0bb4057142b10158c0aba84c509b1040145af215040a84116b42b8a46210de886b81b5d0a5644ab8263d224417360bb415c614ac844c029404e1836aa1b590d6406b4038281bf42044181608e28a56436201bf0121e9022024d016680c0a8b574707a35b86fb411c111ce0474023a811d8092205f122a904014238a295916bc854102a103a5c0ae2915b0378a243d0d64049a02cd01be05abc45648114456036241688324c1bf10d6407050c09049a02cd0b578302a1c150e0c8e0e4707a1ac80d6806b606b701ac40d8806d1036a81bc40df80e16070f81c540d7c0ddf038081c241b3c06e406fb04450221804014238a295916bc863547ff844650a2a0516051781d201ebc07b04320026f912de04b80208a2df912ae054802e6a4485143c446e08028a564265214f1105c05aa0ad10a564286861982c711018238a18d50a2c0a2f137d0401452b22d79093c093e049f8263d0a6626fa0802847147ff810e408740877072b241750ae485a802ac85668200a11c516bc8fff087ba15000a840e9703e0a41d0487c4309096004014238a295916bc8fff04b7812e012dc0b7e486b0243d0822843504ab813290a08050d086b81e8d0fa48f2e43ed2149008d40620027e211801a1e846e43318cdf82cd10718200239f81d2c075e474f21d15119c050a02920188009f88d0f43442198c0cca0cdf033202379085a085f101f04014238a29591ffe108543a6a3ab81d6e040a023e01d791d3c88ce028504278131e84c9455b842a90a6805aa04df2133109a815a2089c10a205aba15a10aca844342b8013504dfc18d50b500599082c8649852b218d1142e050d029981d150e8684e14292018800c2404600222011b919be8ce64331819a819de06ac06ab8125118ac85a0065b863c8200a295920f485330270a26f9112e04cc4208a12a0086a13220802898f4264a1060086810460cc6343e0b3415960990882f0921040145af225bc0970041145bf211000a9015a214ac8b5e4227014e00b5404c94265212e016fc84a902e60110c2b44100508e2843a043b8ae6852b214a40a7886594829225b80970313e131e89be426984cc8238a3ffc1cac074d121f05290c9305f103bf03afc820410010ffc0ee707cb880f8810040f42044181a16bc85ec05e78b7e837e21bf90d6406b6037c01b180e2240660800847047ff03b7c0f6a0f8f03f2902682c1a16150ca416860800847047ff81da41ebe07c0047b2203d0ce88cce0ccd0b5e42f410078382a383d0d640d6e03620387c1bec0471431aa16b10b5a859902cd019250b48243e16bc86b146b7a1ac80d70070506ff818190c0885d402f68b7e8200211c10cc40ce70407a1eb00f8823da

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 13936 18031 == neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 13936 18031 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 3, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 7 0 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [27, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 2 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 2 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 0 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 35 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 2 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b32 : f 32 = true) (b42 : f 42 = true) (b76 : f 76 = false) (b87 : f 87 = true) (b100 : f 100 = true) (b106 : f 106 = false) (b107 : f 107 = false) (b118 : f 118 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 65, 85, 152, 175, 201, 212, 214, 236] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 32 ||| neg 42 ||| pos 76 ||| neg 87 ||| neg 100 ||| pos 106 ||| pos 107 ||| pos 118).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 175/2=87 by decide, show 175%2=1 by decide] at ek; simp [b87] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
  · rw [show 214/2=107 by decide, show 214%2=0 by decide] at ek; simp [b107] at ek
  · rw [show 236/2=118 by decide, show 236%2=0 by decide] at ek; simp [b118] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have sz : CertH5.Sinz.SinzModel p w := ⟨ph, CertH5.Sinz.badCols_bound sh5 (by simp [CertH5.ports])⟩
  have extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u0.mp ⟨i, (coord (q i) 55 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u1.mp ⟨i, (coord (q i) 47 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38) := by
    apply CertH5.negOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    exact u2.mp ⟨i, (coord (q i) 37 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
  have extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u3.mpr trivial
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b118 : CertH5.Sinz.extAssign p w 118 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (118 : Nat) = CertH5.slot 53 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (53, false, false) (by decide)).mp ⟨i, (coord (q i) 53 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b32 b42 b76 b87 b100 b106 b107 b118
