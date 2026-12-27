import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 2348851203) (leaf 4496334851))) (.fork (.fork (leaf 4496351235) (leaf 2348900355)) (.fork (leaf 4496384003) (leaf 4496449539)))) (.fork (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 9329221763) (leaf 9866092675))) (.fork (.fork (leaf 10939834499) (leaf 9329238147)) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (leaf 13087563907))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (.fork (leaf 37934560485379) (leaf 37935634227203)) (.fork (leaf 77524764762243) (leaf 81922811273347))) (.fork (.fork (leaf 90718904295555) (leaf 108311090339971)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (leaf 1105927))) (.fork (.fork (leaf 12645390409731) (leaf 21442020302851)) (.fork (leaf 39034206347267) (leaf 39035280089091)))) (.fork (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (.fork (leaf 91818818592899) (leaf 109411004637315)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (leaf 22541129293831))) (.fork (.fork (leaf 40133315338247) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 110512261111943) (leaf 110512261111941))) (.fork (.fork (leaf 118480929112868742923075716) (leaf 118482109704489460334379140)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 15944059559941) (leaf 24740152582149)))) (.fork (.fork (.fork (leaf 24740957921293) (leaf 81000834017453136196747268)) (.fork (leaf 112710479093893) (leaf 112711552835717))) (.fork (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)) (.fork (leaf 1171471) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (leaf 113810124955783))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719893919480815894662)) (.fork (leaf 120295719893927177464438922) (.fork (leaf 1187857) (leaf 82208726765350394861289480))))) (.fork (.fork (.fork (leaf 82209907356971112272592904) (leaf 82209907429036952849072136)) (.fork (leaf 82209907429036952849055752) (leaf 1204243))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 85222285795459) (leaf 98416693764227))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 29139004497941)) (.fork (leaf 46731190542357) (leaf 29138736029701))) (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (leaf 122109329903209914249134212)))) (.fork (.fork (.fork (leaf 122109330011298504530632850) (leaf 1237015)) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (.fork (leaf 30238247673863) (leaf 84023517546408279781031942)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)))))) (.fork (.fork (.fork (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664)) (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568))) (.fork (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)) (.fork (leaf 26) (.fork (leaf 154) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 3959644179)) (.fork (leaf 6107127827) (leaf 3959644171))) (.fork (.fork (leaf 6107127819) (leaf 6107389979)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10537361555) (leaf 12550643867))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698127515) (leaf 10671579283)) (.fork (leaf 10671579275) (leaf 12550660251))) (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186381)))))) (.fork (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (.fork (leaf 17044242358287) (leaf 122608365592731)) (.fork (leaf 125132013540254747425161358) (.fork (leaf 123708011454623) (leaf 123708011454621))))) (.fork (.fork (.fork (leaf 1335331) (leaf 54428308889603)) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (.fork (leaf 29139809902597) (leaf 55528088969221)) (.fork (leaf 55528894341157) (leaf 99517413531813)))) (.fork (.fork (.fork (leaf 125905692598437) (leaf 99517145063557)) (.fork (leaf 125906229469349) (leaf 125905424130181))) (.fork (.fork (leaf 125905692565637) (leaf 126945623549545180858433668)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103)))))) (.fork (.fork (.fork (.fork (leaf 30239724216359) (leaf 25841275035655)) (.fork (leaf 56628003282983) (leaf 56627600613383))) (.fork (.fork (leaf 30239724199943) (leaf 88859811120682653817520134)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))))) (.fork (.fork (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)) (.fork (leaf 1384489) (leaf 89462576903014139050622984))) (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 92919941079177) (leaf 128104447402149)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128104447402121) (leaf 128105521160357)) (.fork (leaf 128152926073696271925018760) (leaf 128154696997159993552978084))) (.fork (.fork (leaf 128154696961127348041973896) (leaf 128154696997159993552978056)) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (.fork (leaf 128759233702949702855835786) (leaf 1417261)) (.fork (leaf 33538124898317) (leaf 33538124849165))) (.fork (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620)) (.fork (leaf 90673421184014633310388236) (.fork (leaf 90673421238059478307651596) (leaf 90673421238059478307602444)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012)) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (.fork (leaf 34637770743823) (leaf 34637770711055)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950))))) (.fork (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 1450033) (leaf 35737416622097))) (.fork (.fork (leaf 35737416605713) (leaf 35737416572945)) (.fork (leaf 132504104607917) (.fork (leaf 132504104607913) (leaf 92487031319405306755432466))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490088539141456018)) (.fork (leaf 1482805) (leaf 93091568025198314593337380))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995749) (leaf 134702322573477)))) (.fork (.fork (.fork (leaf 134702859460773) (leaf 134702322458773)) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156))) (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65424633159703)))))) (.fork (.fork (.fork (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)) (.fork (leaf 135802102669463) (leaf 132384387839312852956790934))) (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 1515577) (leaf 35737953558569))))) (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (leaf 35737953542169))) (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719541)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106115288719529) (leaf 106115288703145)) (.fork (leaf 136902151184565) (leaf 136902151184553))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (leaf 67623924949019)))) (.fork (.fork (.fork (leaf 67623924883483) (leaf 138001394393243)) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221912093) (leaf 68723839311917)))))) (.fork (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (.fork (leaf 139101174472877) (leaf 139101174472861)) (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))))) (.fork (.fork (.fork (leaf 35738356211743) (leaf 69823350956087)) (.fork (leaf 35738356146207) (leaf 69823350956079))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 192))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (leaf 12953559225)))) (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (leaf 17248559289))) (.fork (.fork (leaf 12953460897) (leaf 17248559281)) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507)))))) (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (.fork (leaf 124807791796355) (leaf 124807926014083)) (.fork (leaf 124808194449539) (.fork (leaf 1613893) (leaf 55531042054213))))) (.fork (.fork (.fork (leaf 125907840344261) (leaf 112713432342661)) (.fork (leaf 125907840311429) (leaf 136617030286623793684693124))) (.fork (.fork (leaf 1630279) (leaf 56630151028807)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127007083520135)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127007486173319) (leaf 137221566992414602499211398)) (.fork (leaf 137221566992417901034094726) (leaf 1646665))) (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754491495030974873608)) (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 128107668906183)) (.fork (leaf 119310502125705) (leaf 128107668906181))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137826103662177163849269384)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 120410416455883)))))) (.fork (.fork (.fork (.fork (leaf 113813212455051) (leaf 138430640403999518663131274)) (.fork (leaf 121509793849541) (leaf 130306960629963))) (.fork (.fork (leaf 121509793849485) (leaf 130306960629957)) (.fork (leaf 121509793800333) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708))) (.fork (.fork (leaf 1695823) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 122609439695047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491851) (leaf 131405532717199)) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815582235803828366) (leaf 44535523123217)))) (.fork (.fork (.fork (leaf 101553901350691461298487368) (leaf 123709085573325)) (.fork (leaf 132505178595533) (leaf 123709085556937))) (.fork (.fork (leaf 132505178579145) (leaf 132506252353741)) (.fork (leaf 132506252353737) (.fork (leaf 102158438020456222074355730) (leaf 64327135043605)))))) (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (.fork (leaf 1777753) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 66526426865689) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 136904298930377) (leaf 142662397276985583665217688)) (.fork (leaf 1794139) (leaf 67626341195803))) (.fork (.fork (leaf 67626072694811) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556701)) (.fork (leaf 105181121531399715726917660) (leaf 139103322218701))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (leaf 105785658228184424664186910)))) (.fork (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (leaf 140202699514015))) (.fork (.fork (leaf 123710025212121) (leaf 123710025212065)) (.fork (leaf 123710025179297) (.fork (leaf 123709890961569) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (.fork (leaf 226) (leaf 6913040483)) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 7181492323))))) (.fork (.fork (.fork (leaf 7718363235) (leaf 7181459523)) (.fork (leaf 7181459491) (leaf 7718330403))) (.fork (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)) (.fork (leaf 15772459235) (.fork (leaf 15369789603) (leaf 15772475619))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309346531) (leaf 15504007363)) (.fork (leaf 15504007331) (leaf 15772442787))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)))) (.fork (.fork (.fork (leaf 59930430972003) (leaf 57731139264581)) (.fork (leaf 57731139264549) (leaf 64328209031237))) (.fork (.fork (leaf 64328209031205) (leaf 55531981545509)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))))) (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (.fork (leaf 134705544192165) (leaf 125909316706469)) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163))))) (.fork (.fork (.fork (leaf 65427989127267) (leaf 131407277777123)) (.fork (leaf 135805324288227) (leaf 128108608643271))) (.fork (.fork (leaf 135805726941411) (leaf 131407143526599)) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (leaf 66527500755017))) (.fork (.fork (leaf 66527500754985) (leaf 57731273269289)) (.fork (leaf 66527500738633) (leaf 66527500738601)))) (.fork (.fork (.fork (leaf 57731139051561) (leaf 66527500509225)) (.fork (leaf 108807751488355205487820872) (leaf 108807456308923179341512744))) (.fork (.fork (leaf 136905372803303) (leaf 132506789404873)) (.fork (leaf 132506789404841) (.fork (leaf 128108608430249) (leaf 136905372803301)))))) (.fork (.fork (.fork (.fork (leaf 132506789388489) (leaf 132506789388457)) (.fork (leaf 128108474212521) (leaf 136905372803273))) (.fork (.fork (leaf 136905372803241) (leaf 132506789159081)) (.fork (leaf 147498100627510491568734376) (.fork (leaf 1925227) (leaf 67627280851043))))) (.fork (.fork (.fork (leaf 67627415068771) (leaf 67627146567755)) (.fork (leaf 67627146567723) (leaf 138004616012003))) (.fork (.fork (leaf 138004750229731) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 110016824881924623630630988) (leaf 132507057823949))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139104396091597) (leaf 132507057627309)) (.fork (leaf 139104127590605) (leaf 1957999))) (.fork (.fork (leaf 69826438291503) (leaf 69826438094895)) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783)))) (.fork (.fork (.fork (leaf 132507192058063) (leaf 140203907735759)) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (.fork (leaf 132507057856689) (leaf 149916247450678124873580752)) (.fork (leaf 149915694034844014924660912) (.fork (leaf 149916247450678124873384112) (leaf 149916247450678124604948656)))))) (.fork (.fork (.fork (.fork (leaf 149916247450677025093320880) (leaf 1990771)) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (.fork (leaf 67627683438643) (leaf 138005152948451)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867093))))) (.fork (.fork (.fork (leaf 68727597867061) (leaf 66528306045013)) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (.fork (leaf 139104933028069) (leaf 139104933028021)) (.fork (leaf 136905641205941) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 151125025727869210456654004) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (.fork (leaf 69827109511271) (leaf 66528440279095)) (.fork (leaf 140204444672231) (leaf 140204444672183)))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 140204310323383)) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))) (.fork (.fork (leaf 2039929) (leaf 113643749955258445950943320)) (.fork (leaf 113643749955258445950812216) (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)))))) (.fork (.fork (.fork (.fork (leaf 113643749955257345633878072) (leaf 136905775554777)) (.fork (leaf 136905775456473) (leaf 136905775325369))) (.fork (.fork (leaf 136905641238745) (leaf 136905641107641)) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))) (.fork (.fork (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848)) (.fork (leaf 122) (leaf 250))) (.fork (.fork (leaf 8389615675) (leaf 8523833451)) (.fork (leaf 8523833403) (.fork (leaf 8255332443) (leaf 8255332411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255266907) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))) (.fork (.fork (leaf 16980599003) (leaf 16980598971)) (.fork (leaf 17114816755) (leaf 17114816699)))) (.fork (.fork (.fork (leaf 16846315755) (leaf 16846250203)) (.fork (leaf 16846250171) (leaf 16846119099))) (.fork (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)) (.fork (leaf 70926889607285) (.fork (leaf 70926889607277) (leaf 68727732084845)))))) (.fork (.fork (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245789) (leaf 139105067245757))) (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 70927023825007) (leaf 69827243729007)) (.fork (leaf 69827243728959) (leaf 140204578889967))) (.fork (.fork (leaf 140204578889951) (leaf 140204578824415)) (.fork (leaf 140204578824383) (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70927023808577) (leaf 70926889590849)) (.fork (leaf 141304358772929) (leaf 141304224555201))) (.fork (.fork (leaf 141303956119745) (leaf 141303419248833)) (.fork (leaf 4210947) (leaf 4235779)))) (.fork (.fork (.fork (leaf 4243715) (leaf 4268551)) (.fork (leaf 4276483) (leaf 4301323))) (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4292877) (leaf 4227345)) (.fork (leaf 4260113) (leaf 4292881))) (.fork (.fork (leaf 4260119) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657))))) (.fork (.fork (.fork (leaf 4342041) (leaf 4210971)) (.fork (leaf 4292891) (leaf 4342043))) (.fork (.fork (leaf 4243741) (leaf 4210983)) (.fork (leaf 4260135) (.fork (leaf 4227369) (leaf 4260137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4276521) (leaf 4309289)) (.fork (leaf 4358441) (leaf 4210987))) (.fork (.fork (leaf 4292907) (leaf 4227373)) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4292911) (leaf 4210995))) (.fork (.fork (leaf 4276531) (leaf 4325683)) (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4358453)))))) (.fork (.fork (.fork (.fork (leaf 4210999) (leaf 4260151)) (.fork (leaf 4276535) (leaf 4227393))) (.fork (.fork (leaf 4292929) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4342089))))) (.fork (.fork (.fork (leaf 4211023) (leaf 4260175)) (.fork (leaf 4292943) (leaf 4227409))) (.fork (.fork (leaf 4292945) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4227413) (leaf 4243797))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276565) (leaf 4342101)) (.fork (leaf 4227421) (leaf 4211039))) (.fork (.fork (leaf 4211043) (leaf 4243811)) (.fork (leaf 4276579) (leaf 4309347)))) (.fork (.fork (.fork (leaf 4358499) (leaf 4227433)) (.fork (leaf 4276585) (leaf 4309353))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975)))))) (.fork (.fork (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (leaf 4325753))) (.fork (.fork (leaf 4358521) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4227453) (leaf 4243837)) (.fork (leaf 4407683) (leaf 4432411))) (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4407687) (leaf 4424073))) (.fork (.fork (leaf 4473225) (leaf 4424077)) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (.fork (leaf 4456847) (leaf 4424085)) (.fork (leaf 4440469) (leaf 4407703))) (.fork (.fork (leaf 4456855) (leaf 4407707)) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395)))))) (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4407711) (leaf 4456863))) (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4456871) (leaf 4424105))))) (.fork (.fork (.fork (leaf 4473257) (leaf 4555177)) (.fork (leaf 4407723) (leaf 4489643))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407731) (leaf 4522419)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (leaf 4407735))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (leaf 4440509)))) (.fork (.fork (.fork (leaf 4407743) (leaf 4456895)) (.fork (leaf 4424129) (leaf 4489665))) (.fork (.fork (leaf 4522433) (leaf 4555201)) (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4407751)))))) (.fork (.fork (.fork (.fork (leaf 4456903) (leaf 4473287)) (.fork (leaf 4424137) (leaf 4473289))) (.fork (.fork (leaf 4538825) (leaf 4407755)) (.fork (leaf 4489675) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4506061) (leaf 4407759)) (.fork (leaf 4456911) (leaf 4506063))) (.fork (.fork (leaf 4424153) (leaf 4473305)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (leaf 4440547))) (.fork (.fork (leaf 4473315) (leaf 4506083)) (.fork (leaf 4555235) (leaf 4440549)))) (.fork (.fork (.fork (leaf 4407783) (leaf 4424169)) (.fork (leaf 4473321) (leaf 4407791))) (.fork (.fork (leaf 4456943) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))))) (.fork (.fork (.fork (.fork (leaf 4424181) (leaf 4440565)) (.fork (leaf 4473333) (leaf 4407799))) (.fork (.fork (leaf 4456951) (leaf 4424185)) (.fork (leaf 4473337) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (leaf 4424189))) (.fork (.fork (leaf 4440573) (leaf 4522493)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4522495)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 286731) (leaf 1335307))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (leaf 11275427880)))) (.fork (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (.fork (leaf 483339) (leaf 1531915)) (.fork (leaf 1138747) (.fork (leaf 1532043) (leaf 548875)))))) (.fork (.fork (.fork (.fork (leaf 1597451) (leaf 1138755)) (.fork (leaf 1597579) (leaf 13422362635))) (.fork (.fork (leaf 13422911560) (leaf 13691347020)) (.fork (leaf 13825564750) (.fork (leaf 14362001419) (leaf 14362435670))))) (.fork (.fork (.fork (leaf 1794059) (leaf 1138779)) (.fork (leaf 1794187) (leaf 15033524320))) (.fork (.fork (leaf 876555) (leaf 1138795)) (.fork (leaf 1925259) (.fork (leaf 16107044875) (leaf 16107266160))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (leaf 1990795))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (.fork (leaf 1204259) (leaf 1335443)) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (.fork (leaf 11543085075) (leaf 11543928876)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635)))))) (.fork (.fork (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (leaf 1532051))) (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643))))) (.fork (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13691412556) (leaf 13825064979))) (.fork (.fork (leaf 13825630286) (leaf 14362001427)) (.fork (leaf 14362501206) (.fork (leaf 745491) (leaf 1794067)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204315) (leaf 1794195)) (.fork (leaf 15033171987) (leaf 876563))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (leaf 16107044883)))) (.fork (.fork (.fork (leaf 16107331696) (leaf 942099)) (.fork (leaf 1990675) (leaf 1204339))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11274616867) (leaf 11275624488)))))) (.fork (.fork (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 12080930868) (leaf 12214255651))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067))))) (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13422362659) (leaf 13423108168))) (.fork (.fork (leaf 13690830883) (leaf 13691543628)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14362001443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362632278) (leaf 745507)) (.fork (leaf 1794083) (leaf 1335387))) (.fork (.fork (leaf 1794211) (leaf 15033172003)) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (.fork (leaf 1925283) (leaf 16107044899)) (.fork (leaf 16107462768) (leaf 1990691))) (.fork (.fork (leaf 1335411) (leaf 1990819)) (.fork (leaf 16643981347) (.fork (leaf 16644333688) (leaf 94569274638376)))))) (.fork (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (leaf 12550733864))) (.fork (.fork (leaf 11274838056) (leaf 13087604776)) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 113260972589096))))) (.fork (.fork (.fork (leaf 117659019165736) (leaf 11275034664)) (.fork (leaf 14698217512) (leaf 11275165736))) (.fork (.fork (leaf 15771959336) (leaf 131952670539816)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 98967589650476) (leaf 11543207980)) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (.fork (leaf 13087637548) (leaf 109962706092076)) (.fork (leaf 113261241024556) (leaf 117659287601196)))) (.fork (.fork (.fork (leaf 11543470124) (leaf 14698250284)) (.fork (leaf 11543601196) (leaf 15771992108))) (.fork (.fork (leaf 11543666732) (leaf 136350985551916)) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 113261777895476)) (.fork (leaf 117659824472116) (leaf 12080341044))) (.fork (.fork (leaf 14698315828) (leaf 12080472116)) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (leaf 113261912113206))) (.fork (.fork (leaf 117659958689846) (leaf 12214755382)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597627) (leaf 13422362683)) (.fork (leaf 13423304776) (leaf 13690830907))) (.fork (.fork (leaf 13691740236) (leaf 13825065019)) (.fork (leaf 13825957966) (leaf 14362001467)))) (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 1531995) (leaf 876603))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 16107044923) (leaf 16107659376)))))) (.fork (.fork (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (leaf 1990843))) (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 13690830915))))) (.fork (.fork (.fork (leaf 13691805772) (leaf 13825065027)) (.fork (leaf 13826023502) (leaf 14362001475))) (.fork (.fork (leaf 14362894422) (leaf 745539)) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (leaf 1925315))) (.fork (.fork (leaf 16107044931) (leaf 16107724912)) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (leaf 16644595832))) (.fork (.fork (leaf 112163608428616) (leaf 117661166649416)) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 131954818023496) (leaf 13422714952))) (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 117661435084876) (.fork (leaf 14698512460) (leaf 13691084876))))) (.fork (.fork (.fork (leaf 15772254284) (leaf 131955086458956)) (.fork (leaf 16309125196) (leaf 117661569302606))) (.fork (.fork (leaf 13825171534) (leaf 14698528846)) (.fork (leaf 13825302606) (.fork (leaf 13825368142) (leaf 136353267253326))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362042454) (leaf 14698594390)) (.fork (leaf 123159664394326) (leaf 14362173526))) (.fork (.fork (leaf 15772336214) (leaf 131955757547606)) (.fork (leaf 14362239062) (leaf 16309207126)))) (.fork (.fork (.fork (leaf 136353804124246) (leaf 15033172059)) (.fork (leaf 15034179680) (leaf 876635))) (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747)))))) (.fork (.fork (.fork (.fork (leaf 1794163) (leaf 1990875)) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (.fork (leaf 15772418144) (leaf 131956428636256)) (.fork (leaf 16107044971) (.fork (leaf 16108052592) (leaf 1990763))))) (.fork (.fork (.fork (leaf 16643981419) (leaf 16644923512)) (.fork (leaf 16309420144) (leaf 136355548954736))) (.fork (.fork (leaf 16643981427) (leaf 16644989048)) (.fork (leaf 113) (.fork (leaf 97) (leaf 77))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x237184708297a7ae30efd16b8c34c46ae30d7112b8c354c72e30b5314b8c3c4c62e30c9310b8c37cc7ce31ff31738c5ed418e9367184a6899c62ea223b09d38c2b0c54e30b131938c2a4c44e30f131e38c3a4c58e3084b1a38c5d2c48e317831c38c7df4144528718798826e260e30f290601481c62ee23fb1866d8bec615b637b1876589ec613963bb185ed8aec6175633b19db08322247630eed1ed8c254416692db185d68d6c62f5a176292d8c2ffc1a7d39b184368a6c615da0b2c98d8c9ac4436309c104a04fac618022eb185488dac63f820a489358c3004756308a11558c3a84166932b1860088ac61dc227409e58c36ac596317ab1a58c3b2c49630bcb1c58c7dac51630dcb10604c2c6180220b18bb88fcc63f8a2f3187618dcc62ea2273194f08ecc676c22b3192f08ccc64c8223319a888f4c66f222d318fde8d4c61b7625318bdd8e4c61d96293185e58c4c61e56213186d58f8c61c362e318fcd8d8c614762631873d8e8c62ef62a3185fd8c8c61256223184758f0c61cb62c3185bd8d0c675a224318fc68e0c6189a283185fa8c0c61c1a203185928ff46154a2fd186448df46134627d18ff18ef461a322bd1870c8cf462fa223d18fe88f7461d022dd185c08d7461cf225d186f08e74643a229d184ca8c74614aa0a3490e8c25347da317ed1768c2cb46da30a831368c25b419853ad186008ab462ee232d18fe288b46129a3cd187618b3462ea234d19b2889346109a38d185fa8a3461c1a30d186448834613463f5187408bd461702375184a889d46166a3b519aa88ad46182a33518bf688d4678a23d518ff18b546124a0d189aa8c7f144aa308f51ca8c2f9452a30a9518a8c346442a308051f28c24945ca30a830ff14d946180226518fe28e946154a2a51868c8c9461c32225184e08f14618022c518bb88d1462ea2245195888e1463f2a285186448c1461702205184a88fe461bc22f91854a82cd26f230b9d13c8c25747723288115c8c28ec67230e3b11c8c24ec7b230ecb16c8c272c6b230bcb12c8c36ec732308ab14c8c246c6323097b10c8c5fec7d2317ab1748c23ec6d2317bd1348c20f4752332911548c8a4410993291872a8ac4245230c011e48c5dc459231fc51a48c3b0c49230b251c48c2a9451232b111848c7e5441230c891f88c268c5e2317d11b88c7f444e231fe31d88c39e415052b1186008cc462ea22311851a8f4461a6a2d1186d0825426a230c011288c5dc47223094d1488c3b0c622326e11088c2fd47c231ff51708c305c6c230a351308c34d474230da11508c207464232c111108ccf843f793c11847085e7a58230c011a08c253448230dbb1c08c2eec50230ecb1808c272c40230acb1ff0c28ec5fc31f5b1bf0c25044fc30b2d1df0c7f7457c30ae50faa4cf862ea223e194408f7861c762de184e58d7861156095092f0c336c73c32aa1056d4a78617b631e1841d887861d963ee18be58bb86147636e18fdd8b2824dc317711d70c8d8455c30d5d1970ca20445c30a3b1e70c38ec59c3093b1a70c3b2c49c309cb1c70c2f2c51c30bdb1870c22ac41c3085b1fb0c2b6c5ec317ab1bb0ced844ec32b6106444ed8647821fc495b0c300466c30b811cb048d863f7a3d6186dd8b5861d96356185f38d2824ac31fdd05964e586129a29618ba88c58612a22161859a8f986103a0c149730c2d4c6cc30d391330c324c2f653a6184a68a98678c2326185968898616060cf49e30c7f1458c30ea91a30c386448c32ac105b64e186129a2861869a8c186146a206187288fe862fda0c1497d0c25346f431fdd13d0c395477430b2d15d0c5fb4146933a185ed88e861b763da184268b6862f7a35a18fde896861caa39a185ce8a686510231a1871d8868613963ea1842d8ba8615b636a1869a89a86146a3aa187288305255430ecb1950c272c45430dbb1e50c38ec594328810fde4d2862ee224a18fe28e2861b5628a1851d8c286191220a194408fc863e922f2184868dc863f7a272184268ec863f762b218be5820ea66430de1050c48c861e263d21862987d425a430bdb04264d4861802252184a68e4861d86292184c68c486111a212184d18f886107a2e218bde8d8861b76262187658e88614762a2194408c88612ca222185b287d52784333c1051a4b0861d86342186d5890861756382184358a0861d96302184e58808610563fc186dd8bf0615b637c1857d89f062f7a3bc1851a8af06107a33c184468268a47831f491ee0c243410992dc186008d7062ee225c184208e706142229c184888c7061b0221c194408fb061c762ec184e58db0610b626c1856d8eb06182a09349560c3814718132c1860088b063f8a3cc1858c8b3062f4a34c18560893062f1a0ed49c60c7f1451830c0504014c30618260a229060c30047e830e1917a0c34646e8309c113a0c2b8412813b418621833d256830f1304394cd0613fa0cf491a0c30047a83094d16a0c5d446a830dc912a0c2f247283098114a0c5e0462830de1048c485061c1a09a29f20c22a45c830d6d1b20c36441da9264186008e9062ee22a4185088c90612220d349120c5dc478831fff1620c351c68830ae70644491062ee2384185978a106168e304184f383222408327811fc0c35dc5f031f971bc0c860416ed278184a68ee061aba2b81862e8ce061dae23818bb782cb27b030e3d16c0c22f46b030cef12c0c3cd417a9398190408a6066d0231819440821f24303094d1f40c21745d030d9d05964da0614762681849d8ea061d962a8185e58ca0617b622818bd58f20611f633009640c2fc4690308811240c2b4c71030e9305494a206129a308185ce8f00241030dbb1f80c7eec5e030ecb1b80c5f2c4e030dab1d80c5dec5603083b1980c5dc446030ec31e80c31345a030a4d1a80c38344a03090d1c80c268c52030a8d06444c406129a210185658f8063f962e0187658d8061056260186dd8e80616762a01843e8c8062f7a220186768f00618ba0b2c9600c200468030b711200c2c4c70030cd31400c220460030bcf1000c37bc17e1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x23b98fcb8f6e62fb2234096dcc5dc46b731f6b12dcc23ac73730ecb14dcc2f2c63730dab10dcc7f6c67613eb9871482fa25d73174b1b5cc288c4d730c13119c4eae6102630c0955cc5e44497132b9879a88ae63f220cd09e5cc393459730b0b1a5cc292c7a7124b985ff8e2e6126628b985598c2e63f1637d8905cc20047e730e4d179cc2a4c6e730833139cc2c2c76730881159cc2fa466730d2904e648ce63efa08429e9cc94e42f052d39874982c2a6a731f6504e6494e619fa09cc9c9cc2c4c52733a71189cc3c4c427308131f1cc212c3f052e3995a085f4a6c730833131cc3a4c1ca53a3987068a8e6147a32398426888e63eaa3c3996f885f6a58730c9d06f44d0e617fe24398be98e0e61066283987898c0e61d26203987198ff6611662fd985c58df6674b227d9878c8ef6616b22bd98fac8cf661d8a0b3c91ecc3b0c7bb3177b16ecc2fec5f3135d9876582f6a4bb30db905a24e766100229d985b88c7661c9a21d985618fb6678b22ed99d2c8db6612e226d986b88eb661d262ad985908cb66146222d98bb98f36616162cd985258d36617e224d984e68e3661da628d9870e8c3662f2620d9858a8fd663e962f598fda8dd662f06275984218ed66120630c095acc200466b3088111acc2c4c7ab3089316acc3c4c6ab30c9312acc354c72b3095314acc36c412e131598765885662ef609a29f2cc31345cb308c31b2cc7f6c4cb30bcb05bd4e96616e22a5987298c96615a62058912cc224417e13c5985b88b1661aa634598ba9891661e26385987498a16619a6305987298816617e23f99844887d425f331fe304d14de661362097093ccc30047733177115ccc7f146733094d11ccc3b0c7b330bff16cccf7c46b33090512ccc321473330a8514ccc3a146333098510ccc5e1c7d330c67174cc399c6d330b57134cc7f3c75330aaf154cc36bc65331faf114cc29bc79331ff1164cc348c69330f23124cca784713325e1144cc9d246133080d104cc9da47e331779178cc30146e330e05138cc2a9476331f8f158cc35bc66330c4d118cc34c47a330efd168cc5dd46a3328e9128ccc7a472332019148cc7ef462333be9108cc36ec7c330bbb170ccc3c46c330ecb130cc272c74330acb150cc3cac64330a3b110cc3cec78330c7b160cc250468332f71120cc2cb470330803140cc7f7460330ae505b6480661aba3fe994408bfa6147637e9876589fa613b60cf49df4c7ef457d30dbb19f4c5eec47d30ecb1ef4c2f2c5bd30acb1af4c23ac4bd30ddb1cf4c246453d332b1067a4c7a6105221e9860c8fba61a722ee98fde8dba6170a26e986dd8eba617762ae985078cba61d9622e984e58f3a6187a2ce987958d3a617d624e9852c8e3a612aa2b109474c2ecc61d31fb31074c3c4c7ed3179317b4c37cc6ed30c0b173849da670d23b6990b48ada640523369860088da63f7a3d6986dd8b5a62f7635698765895a61796396985658a5a611d6316998d88346242d30c011f34c25345cd330f11b34c7fa44cd31fbd1d34c36ec54d30ecb1934c2b2c44d30f2b1e34c28ec58d309411a34cbdc448d30ea905964e1a6180228698fe28c1a66052206998788fea644522fa98fde8dea61b7627a985dd8eea62f762ba98fdd8cea61d9623a984e58f6a617962da98be58d6a6159625a987958e6a61cf629a985f58c6a6183621a9879d8faa618f62ea984758daa616f626a984cd8eaa612822aa997b88caa6163222a98bd28f2a64b922ca986308d2a6656224a985608e2a61d8228a986e08c2a62f1a20a98fee8fca6145e2f29852c8dca61572272985b68eca616ea2b2985078cca63f1e232985be8f4a610062d29877c8d4a6170a252986988e4a61186292986b88c4a61aa6212985a98f8a61e262e2986498d8a61d6626298bd98e8a612722a29841c8c8a62f720e829114c300478530c5d1614ca204685326c91214c2cec705309411414c20ac3f95302991e4880a651023fc9851d8bf261c7637c9876589f2613963bc986dd8af26115633c9994885ef247931fbd1ee4c38645b9317bb1ae4c2f2c11d525c984a68e7264d9229c98fde8c7261b7621c987658fb261e562ec9851d8db265ee20b2c9364c2574759328811564c206465930a3b1164c3b2c79930c2b1664c32ac6993081b1264c36ec7193087b1464c5ef461931ffd1064c35547e93175517a4c3ae46e9308b1051049d263f8a3b4984268ad263f1a3349855288d2612ea3d499f848b526143a354986ae8952612ba3949862e8a526510231498517885261ade3e49851d8b92611c236498bfc899261d963a4986558a92612d63249840d889261b763c49843d8b1262f7a3449861e89126141e384995448a1261c9a30498ffe881261d723f898fc78be26170a3789877e89e261a623b8986b88ae261aa6338985a988e2611a63d8987898b626192635898bc9896261d66398984858a6262f66318984a58862612723e89869c8ba262f063689841c89a2616523a89868182732551308291944cb224451317a91e44c7ff450e12c8986548d2263f1e248985c28e2261dfa288986988c2265cc20d709044c998416a53f0986008bc26129a37098fde89c261b763b0985dd8ac262f7633098fdd88c261d963d0984e58b426179635098be5894261596390987958a426147631098595884263eb63e0984958b82611d6360984cd8982670123a0985968a8266812320984a0888265ee23c09868c8b02613820e189a04c7da4481326b1068c4e026129a28098ba88c0263fba200997f88ffc61d523e4097f8c5d446fe30e1913f8c2c6477e330f115f8ccac467e30de111f8c2b9465813df19858896c25be309cb0fad4d7c63f8a25f187618e7c61b5629f184358c7c61d9621f184158fbc617b62ef1877d8dbc615f626f184268ebc613462af184528cdc265e317711178c28ec79e3093b1678c3b2c69e30bcb1278c2f6c71e317ab19d84a3c618da0cc29878c300441e31fa11fb8c268416692f7184a68ddc62ea22771840e8f6c276e30a5506ca4adc61dca0ed499b8cb6c41299) (ReplayFast.packedGroup 6 0x94d1d1ac3b0c546b2c95191acda04446b2dd51e1ac3734586b1fdd1a1ac36f4486b33d51c1ac268c506b177b181ac7dec406b3fe51feac3b2c5fab09cb1beac2f6c4fab09bb1deac313457ab0c8d055e4cf561d8623d586f18f7561dc63e5896eac25346bab0ec312eac2cb473ab32d514eac3b2c63ab0dab10eac5dec7dab3301176ac268c6dab1fdb136ac2c0c75ab0bcb156ac2dec118532d5843d88b561af622949e6ac2f1447b12cd586008d356129a24d587068e356107a28d5843e8c3561b7620d585dd8fd561d962f5584e58dd561476275585958ed563eb62b5584fd8cd5672aa235585968f5563ed22d5584a08d55617822555861083b5272ab1fc514aac253462ab175110aac3aa47cab096d172ac35b46cab08a9132ac5d8c74ab0ed5152ac35141b21325585e5889562f963c558fdd8b15610fa34558fde891563fba36949c2ac313450ab0a4d182ac323440ab088d1fcac38345f2b3fe504d14de56116a2795842883342772b0bff15cac5ffc672b1fff11cac314c7b2b0ef316cac22d415a1359585e5896562f5639958fed8f202532b0c930fe94c65613fa21959b4a836f27d2b1fdb174ac81941499369584a689a5612763a9585bd8aa56165a329584f68230a452b0a0306614f2565a2a1fc4964ac5eec692b2081124ac2f2c712b0b7b1e0a4a256180230958bb8882563f8a3f1585ff8bc5618223715870889c563f8e3b1586438ac5617b23315861e88c5610fa3d159e32829625a2b0bd91a8ac30f410f925158bb88e4563f8a291587618c45617fe211585fa8f856177e2e1586478d856149a261585ec8e856187a2a15841d8c85610fa22158be587eea782b094d160ac3b0c682b0d7d120ac330c1bfd381584a68a0561d863015876e8805613ba0dbc9ff2c5dc45fcb177b1bf2c2bec4fcb0ecb1df2c20ac57cb0bdb19f2c21ac62c923e58486832227bcb0e6104404b7961a9235e58bf189796448239e586868268a53cb177118f2c3b0c43cb0b631f72c31245dcb09a31b72c2a34448126e585b88eb96185234649572c253465cb1f571172c2ebc79cb0e6f1672cebe469cb0a9b1272c3a6c71cb099b1472c366c61cb0ecb1072c2f2c7ecb17cb17b2c20ac6ecb0a3b13b2c396c76cb1fbb15b2c30ec66cb087d11b2c7ef47acb0a4d16b2c7f746acb0d5512b2c2cb472cb0ded04ca4a596158a0bf098b2c322442cb090d05264f9962ef62e658765836ea6ccb08291332c30a474cb0c871532c30f464cb0c591132c21f478cb0beb1632c272c177534658fcc89196158a22589c32c2bdc50cb0c9d0bcf4c19613960d6a9032c7f6c7f4b31a506264be96129a37a5876189e96149a3ba585ed8ae962fb633a594f088e961d963da584e58b696147635a58bbd896963eb639a584d18a696470a0ad498d2c3b0c434b17bb1f52c23ec46492ea586f187ef26d4b0ec31352c2b2c754b0dcb1552cc404654b0ecb1152c2f2c794b0bdb1652c36ec694b08fb1252c3134714b3d2505264a2961d8630a58fb58829611d63f2587658bc96179637258bbd89c963fb63b258bdd8ac96189a3325852688c9610fa3d25989287ef25a4b1f971a92c38dc4a4b38c51c92c9894524b2d390ba54c49612c63e249092c2f2c1cb53e2586f18268a5c4b1791066c4d89612d208809312c3934744b091d1512c3c74139932259a22821f2444b090b1e12c3c2c584b0f131a12c364c484b0bb31c12c36cc504b0839071c4c0961c9a2025870e8ff16163a09cc97e2c20046f8b0b7113e2c2b0c778b0ac515e2c2094678b0ec511e2ce9647b8b0bf116e2c288c6b8b179112e2c2564738b0c0d14e2c2244638b088110e2c26647d8b0f4105c44bb1616e236c5856189b16144a3ac58bc28ab163f0a32c585f888b1614463cc584288b31619c634c58fa889316153208d89c62ceae4158528c5876585dea618b3d8504d14831610023f4587268bd161c3a3745858e89d1612c23b458bb08ad16139a3345844088d1611163d458bc982e4a5a8b224504a64d51611d6254586758e5161796294584158c5163fb621458bdd8f91612b63a449722c296c6c8b0bdb1322c36ec748b17951522c2934648b0d55043e4891641023c459cc08b1166d0234458fde891163fba384585f682cb2508b094d1822c7dac408b08eb1fc2c9c145f0b0ecb1bc2c2f2c4f0b0a3b1dc2c5eec570b087d19c2c7ef4470b1fdd1ec2c3cf416592d85843e8d6163f7a2585841e8e616197a09a294c2c5eec630b0cf510c2c2f2c1bb53e85845e82cb25d0b09a31b42c2cb44d0b08fb1d42c2f2c12752a8587728ca161b2208d49142c3004790b094d1642c3b0c690b0dc91242c2f24710b1f571442c22dc610b0db71042cc1e47e0b23c91782c378c4e093705842887d424e0b0ec31d82c7dac560b08eb1982c3b2c460b0bcb1e82c5dec5a0b17bb1a82c268c4a0b083d043e4e4162ee2290587618c4161b5621058bbd8f81619122e0584d18d816121a2605841e8e81610fa2a05947c87d52640b094d1102c3b0c780b0acb1602c372c680b1fcb1202cc404700b0ecb1402c2f2c600b082b1002c7f747ff3083d1e3c4bfe6100237f985b889fe61e6a3bf9995c8afe619a233f9856888fe618a23df984408b7e616220bf09afccdde4180125f986008e7e6129a29f986e48c7e6194e21f996dc8c1e27df30801177cc2dc46df317e1137cc7f843ea13af98bb88abe63f8a32f9876188be6190a3cf9854285e9259f3083d1a7cc383449f3087d1c7cc2b5451f32df105dd4c3e63f8a20f986e28fde619062f79879e87f8a6ef30b1913bcc346476f30ca91ddc4ade6180233799ebc88de6195209409ebcc3b0c5af30acb1abccc4044af331791cbcc3b2c52f3096316904c5e6129a217987618f9e615962e7986e58d9e63f96267998808e9e61d962a7985e58c9e61056227985368f1e61b762c79847d8d1e61676247985968e1e63f7a2879879e8268a60f30c01103cc7f147f73094d17dcc2f246f731f9713dcc5f641c313bb985b482502577317fd0bb14cee63f8a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x279c95aec253466bb177b11aec23ec7abb0ecb16aec2f2c6abb0dbb12aec24ec72bb38450fde4a5763eca089498aec3b8c1185215d98128fa727cbb0c01172ecc4046cbb2845132ec21f474bb0e19152ec2c6464bb0dbb112ec2eec78bb0aa1162ec3b2c68bb09cb122ec250470bb0d5b142ec7d6c60bb0ac1102ec37047f3b0c55066a4be76136a379d988089e76508a3b9d995882c62573b0e0d19cec20f4473b2a1505264f67616aa0c5896cec5ffc147d359d9bf68c0924b3b0a511ccec3344533b1f5918cec314c433b0f1304594fa761c9a2e9d8bfc8da763eea269d924e8ea764dda2a9d9d8e8ca76112a229d87568f4b2793b379904404b2761186349d84418bd32493b0e4d1c4ec7dd4513b37ed184ec2734413b0de51f8ec3c545e3b0d731b8ecb0b42ee5271d84818288a763b0d4b158ec5d2c663b1f4b118ec3c4c7a3b0e93168ec5e4c6a3b0c53128ec2a4c723b0ed317fc4a4762f0a0bf0988ec394c423b0ad317fc4f87610022e1d87268d8761526261d84198e8762ee62a1d86f48c87617d2221d9c0e8f076139a2c1d905c8d0761b5a241d879083452703b0801140ec3794603b0e69100ec34547fdb0cc104404bfb65f9a0e4c9bf6c242c4fdb0b0b1df6c222c57db0f1319f6c3a4c47db17931ef6c314c5bdb0ad31af6c2e4c5ff125ed86f48e7b617d229ed84008c7b61c9a21ed85348fbb618d22eed84e68dbb61a5208809376c212c75db2c2d05254abb63f4617989976c9db4162522ed86a98f3b6699a1f529676ce3143f0534ed8726893b6109638ed87258a3b61e2630ed86c9883b612163f6d86198f8325edb09a31bb6cdfa42ef5276d87898edb618a60cd095b6c393466db0ac311b6c5f4c7adb0c3316b6c3c4c6adb0d9312b6c242c72db0d4b14b6c392c62db09cd10b6ce3147cdb0a231736c5df41085366d8749899b610863a6d8ba58e31254db3fcd04a64c9b6129a226d8fce8f1b6133a0b2c9636c7f1468db28811236c5f6470db0a3b1436c24ec60db0ecb1036c2f2c7f5b0a9b17d6c2f6c6f5b17ab13d6c23ec775b28ad15d6c3134675b0a4d11d6ca7947b5b24ad0bd24b6b6129a35ad8bde896b63fc639ad85d68a6b615da32ac98d6c3b2c1b5521ad8bee87e627d5b094d1756c33b46d5b0eed051a49ab6445a2a2c9d56c2c4c11012aad844c82162655b094d1156c2d74795b0b2d1656c32ec695b0ecb051d492b62ee238ad96f283b0a515b1fc51856c5d24415b1f4911204fcb61d962f2d85ed829326e5b0d531396c234c765b0f131596c5e4c665b0d4b1196c252c7a5b38c504214b4b61802352d84a6894b66562392d8bca8a4b6172a312d840e884b63fca3e2d848c8b8b6184209409b16c7f941281262d92c68e8b6405a378c9516c2dd4645b0d3106b8488b61aa63c2d8ba98b0b61e26342d8749890b61626382d86698a0b61ca62ff89816c2384133d202d931c8cf327f9b28f11b4a4bf361a3a37cd844e827324f9b17d31de6c2204579b0f1305894cf3616e223cd879a8f73619a22dcd85688d73618a2225892e6c2004739b090b14e6c2c2c639b088b10e6c3c4c7d9b0e931766c5e4c6d9b0d531366c2e4c759b09711566c2204659b09211166c2ac474b13ccd84258b3361c9634cd8789893361b2638cd84858a33618662c4c9866c99642f7520cd8789823ca7e9b1fff05af4bd36129a374d876189d3611863b4d86618ad361e06334d86fe88d3617fa2e849ea6c2ff416592d4d84a68d5362fda254d84f68e536132a294d86aa836f2629b1fc510a6cd4d47c9b0c871726c2f646c9b3c951326c30f4749b304d1526c2eec649b0ba91126c272c789b0beb062c4b1361c9a344d85f4891361bd2384d87148a13614d209cc9826c7f74409b08e51fc6c21f45f1b28f9066a4de361002278d85498ee3610662b8d85858ce36721a238d93128f63617d22d8d86f48d6361452228c92c6c2004731b0cd314c6c2b4c631b2e0d10c6c88347d1b0f131746c3a4c6d1b091d1346c28a4751b17d31546c2a4c651b0de91146c39a411013c8d9a468b2361d26208c9a46c20cc491b0b0b1c46ce434511b26251846c29a41bd1208d87298fc3615a62f0d84f98dc36601a270d84288ec361ca62b0d85598cc3612e6230d84f98f4362e962d0d9d2c8d436718a250d85628b2d2721b0e4d1486c20cc621b0b0b1086c98947c1b3eb904e64b8361c9a360d856989836441a3a0d87498a8361c52320d858582732441b0cd31e06c2b4c581b0f131a06c3a4c481b17d31c06c2c2c501b262505f44c03616e2200d85ff8ffd62ffe2ff58fff8dfd674b227f585f88efd614a22bf584488b65267eb09b311fac29cc7beb1fd9043c4b7d61d8635f59f4a897d610fa39f58fde8a7d6179631f5841e887d667aa3ef5862d8bbd61cb636f584d189bd674ea3af59aec85dea55eb0a1b197ac29ec45eb1ffd075c4f3d61d862cf59f4a8d3d610fa24f58fde8e3d6179628f5841e8c3d61c7a20f5868d8fdd618b62f75872d8ddd674ea277585ed8edd61d962b758bbd8cdd61346237587718f5d6197a2d7585f18d5d612f225758beb8e5d612ae297585288c5d63e8a217584348f9d619b22e7586f48d9d611662675878985f4a74eb0a4d153ac96d464eb0d55113ac285413293c7593128b1d65a4a34758485891d61a16387585858a1d6111630758789881d619263fb587498bed62f2637b5862989ed61ce63bb587798aed6196633b5856988ed62e963db585c98b6d67c6a35b59d5a82dc24b6b385507614e6d6197a29b584d18c6d62ef621b59ff28fad61d962eb586468dad617b60c4c935ac368416913ab5965a8aad6158a32b585f888ad674b23cb584488a4d2596b0b711a5ac2b0c496b0bff1c5ac5ffc516b1fff185ac2894416b1f851f9ac5e145e6b0a231b9ac2fc44e6b08511d9ac7d44566b0cd1199ac2a64466b08b51e9ac34f411b12d3587248e9626a6b1fc5129ac321c726b0845144a4a4d614a23b94989ac89642f31213584c8829627c6b0801171ac2d847bc9363585f185e924c6b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0e93c9cf2547727337d06874ae4e180233938fe288e4e1d863d938ba88b64e107a359384a28964e16c6399386a28a64e10fa319386dd8864e17763e938fdd8ba4e1d96369384e589a4e2f963a9386d58aa4e1ab63293859588a4e3eb63c93841d8b24e4e863493862a8924e59f238938faa8a24e2f820d909849c844c412708f71f89cc8145e270d9f1b89c30044e27094d1d89c9d74562720c11989ccac446271f691e89c2fb45a27081d1a89c25044a271fbd1c89c3084522717bb1889c84941b29211384008f84e1c9a2e13870a8d84e5026261384328e84e18ca2a1384bb8c84e6346221386778f04e1e6a2c1385288d04e122a24138bb98e04e4c720cd09409c200460270b711009c39347fc73ce317f1c2b246fc70ec913f1c281c77c70b2715f1c355c67c7179711f1cc68c7bc70bd716f1c3cd46bc70a5112f1c334473c70c5314f1c394c63c70f1310f1c3a4c7dc70cd31771c22cc6dc717531371c2d6475c70c251571c2b1465c70d711171c28c417e13ce387978b38e180234e395518938e13aa38e3847b8a38e640a30e393b18838e107a3f639f2e8bd8e59aa3763993e8928a4ec70c011db1c253456c70ec319b1cd18c46c70f3d1eb1c27b45ac70bed1ab1c268c4ac70e191cb1c346452c7177b18b1c270442c70ecb1f31c25ac5cc70dbb1b31cf2544cc717a91d31c22e454c70f431931c5d1c44c70de71e31c2cfc58c720dd045f4d18e1d8624638fde8e18e1b76286385dd8c18e2f76206387658fe8e13962fa385e58de8e1b5627a38bbd8ee8e17f62ba3863d8ce8e1bb623a384d18f68e2ee22da38fe28d68e19ea25a385818e68e1e8629a391e187f8a634708bd10d1c7ef47d4729e11751c36ec6d4717bb1351c3b2c75470bcb19514aa8e694637229951c36ac4547177b1e51c376c594727431ae14d28e117a0ede9251c7f147147083d1451c251461470a451051c21f47e4717a91791cc19417753723860089c8e3f8a3b238ba88ac8e3f7a332386dd88c8e17763d238bdd8b48e3f76352387658948e1396392385e58a48e2f96312386d58848e1ab63e238bbd8b88e16563623863d8988e1bb63a23841d8a88e40463223841e8888e128a3c2386a28b08e4e863423862a8908e3eee3823967c8a08e7cba302385e08364240470ec31fe1c268c5f8717711be1c7f144f870cf51de1c2c0c57870f4319e1c8f6447870a031ee1c2a345b870c4506444d70e6a860cf492e1c3cd4738717ff14e1c294463870cd110e1c314c7d870f131761c22cc6d8708f31361c382c758708d91561c5f5465870ac5078648b0e2eb23cc386cc8b30e116634c38789834ca498708011c61c2dc451870a511861c7d6441871f511fa1c23645e870c691ba1c2b147bf127438bb88ed0e3f8a2b4387618cd0e16c6234386a28f50e109a2d438646832226a870ec312a1c268c7287088d14a1c2c0c47b1314396ce8850e107e3e43871f8b90e180236438bb88990e1c9a3a438fff8a90e5106324385f08890e18223c4387088b10e1222344386038910e120e384385c38a10e188e304386a38810e144e3f8385408be0e1b6a3783963e89e0e573a3b839f4a8ae0e41063383869388e0e17963d8385a38b60e16d635839a418960e15d2398386ec8a60e17f231838fb08860e79063e83879a8ba0e193a36839bf689a0e7afa3a8384e68aa0e6cca3283871488a0e6a6a0a869e41c251c59073c8d18a64d20e537a0f069241c236471070e9305594a20e5ffa308385f38d40a41070ec31f81c22f45e071fbd1b81c36ec4e071fbb1d81c3b2c560717cb1981c5dec4607083b1e81c268c5a07088d06264d40e7e9a250384a68e40e1d86290386da8c40e75fa210392ca8f80e41022e03963e8d80e573a2603845e8e80e1e7a2a0386f68c80e17962203843e8f00e13462c03872d8d00e1db224038bbd8e00e1d96280385ed8c00e149a200386aa8fff6132a383c97fec25346ffb0c6113fec2f9c77fb36fd15fec2fb467fb1f6111fec7ffc7bfb26fd16fec36d46bfb259512feca11473fb0bcb14fec346463fb0dcb10fec396c7dfb317d177ec238416ed36fd9d7e8fd324dfb233d0bbb4ebf61b6a2afd904087ef265fb0c01117ec253479fb0ab5167ec3a3469fb23d9127ec5fb471fb0b35147ec394461fb0899107ec25047efb0e91062c4bdf61bf2377d9f0e89df61d263b7d87298adf615a633cc99bec2fe47919237d847d8268a7afb0bf916becf8746afb0be912bec3a4c72fb17d314becaf346239317d84da8d9f242fb1fc51f3ec2ea45cfb084506d44d9f61802267d8bca8e9f6172a2a7d86728d8b264fb09c1068c489f619b23c7d98ce8334258fb094d1a3ec3b0c48fb2fbd1c3ec330c50fb08c3183ec398c40fb09ed1fdec2c0c61792fbd87618def61af627bd85bd8eef61d962bbd85e58cef62ef623bd8bdd8f6f610fa2dbd8fde8d6f61ac6287892deccac4737b3add10604a6f617ce31bd8fa388cf2437b0d75115e4faf61d862ebd845e8daf63f7a26bd92f08eaf61a6a2abd86dd8caf6111a3158915ec3934797b37ed165ecbc74697b0f35125ec2734717b302514ae4a2f61db220dc985ec268c417b3e650fde4fcf6129a2f3d84548dcf614da273d85548ecf6168a2b3d843e8ccf658ca0f1a919ecfd347a7b094d169ec36d46a7b0f3f129ece604727b2595149ec8204627b3681109eca2947c7b36a5171ecb5146c7b1fdd131ec2f2c747b1fbd151ec3464647b20c1111ec2cb4787b3695161ec3184687b08bd121ec3b64707b0de7141ec7f5c607b1747101ec20fc7fbb0eef17eec367c6fbb0f2f13eec2cfc77bb0e3f15eec22fc67bb20dd076f48f765c8a3ddd87658b776159635dd86d5897761d7639dd9aa28a7761a3231dd9d6e887761cb63edd85e58bb763fb636dd8bdd89b7659ba1fbc9d6ec300455bb0b95196ec5e5445bb1fa11e6ec339412812cdd8bb88d376189a24dd85268e376189228dd95ea8322261bb0d790674483761e6a3f5d978e8bd766fda215c9baec238412bd275d84da8ed76640a) (ReplayFast.packedGroup 6 0x389b983c8a26e1bb2309b8fb08c86a413724ab1f8dce0545e370dbb1b8dc5eec4e370ecb1d8dc2f2c56370acb198dc23ac46370e5b1e8dc3b645a37321b1a8dc23844a371f611c8dc317c523725bd04fb4c46e3ffe211b8bae8f86e1b8e2e1b868b8d86e1e6e261b850f8e86e3efe2a1b90d587d7a64370c01110dc253478371fff160dc93ac68370e41120dc372470370bc9140dc7f2460370d07100dc329c7fd7175717f5c375c6fd70e3713f5c22dc77d709b715f5c36dc67d7178111f5cebf47bd70db516f5cae746bd728a512f5cbaac73d7208114f5cc1e463d70e1910f5c5f5c7dd73c951775c315c6dd732eb1375c3cd475d737ed1575cbfb45ef932eb876b88bae5bea3ceb8bdb8b3ae17f234eb9e3a8f3d249d70c011c75c5dc451d7094d1875c3b0c41d71fff1fb5cf6ac5ed70a411bb5c299c4ed70ae71db5c205c56d70b1719b5c3a5c46d709971eb5c2e045ad717f11ab5c30244ad70db51cb5cae7452d73e9518b5c2f2c42d70c5b1f35c396c5cd7093b1b35c2dec4cd70b2d1d35c7f7454d7087d1935c36ec44d71fbb1e35c3b2c58d717cb1a35c36ac48d7177b1c35c20ec50d709a31835c313440d709e31fd5c22345f5708c31bd5c28544f5724411dd5c2e5c575720dd19d5c239c475708e504ca4f6ae3e8e3eaa96d5c36d47e9935ab8fff896ae2f9e39ab87178a6ae135e31ab8637886ae1b6a24aa9f55c27bc6d552eab9cda83b0a6d573f4d1355c36d47557093f1555c3cfc495532ab85fc898b245570e931e55ce9b43f052cab879a882726957233d0bfb492ae129a38ab90408a2ae6d02262a9855c5dc44157094d1f95c3b0c5e5717ff1b95c7ffc4e570bf51d95c5fd4565709371995c7fbc46570abf1e95c36fc5a570c7f1a95c5d7c4a570db51c95c213452570bdb1895c20ec42570ecb1f15c5f2c5c570a3b1b15c7eec4c570b2d1d15c7f7410f92a2b84a68c8ae3f9a222b84168f0ae185a2c2b85168d0ae2eda242b86e68e0ae187e282b98a18c0ae12ea202b9de58b6727f97302517e5ce3146f970afd13e5c27e410853bcb8fa38a72a57970ec319e5c22f447971fbd1ee5c36ec5b970ecb1ae5c336c4b97177b1ce5ccf044c8129cb85f38c72e107e21cb9fa68fb2e1b6a2ecb94228db2e5f7a26cb871f8eb2e57262acb90658cb2e669622cb85748f32e6e262ccb94658d32e1a3224cb86308e32e1db230929465c253461970bed1a314832e1d863f4b85658bd2e1b96374b876589d2e17963b4b86dd8ad2e11f6387899a5c3004469717711ea5c25345a970ec31aa5cb22c4a9708bd1ca5c7ef452970dbb18a5c2eec429717bb1f25c7eec5c970ecb1b25c272c4c970bcb1d25c5f2c54970dab1925c2bac449717eb1e25c336c58970a3b1a25c5dec48970bfb1c25cd50c50970beb1825c306c40970f1b1fc5c31ec5f170e5b1bc5c376c4f17083b1dc5c268c5717088d19c5c7f8c4717084d1ec5ced845b1730f91ac5c5fb44b172fa11cc5c322453170c3918c5c28d443170b351f45c7ff45d170a551b45c39444d1709411d45c33d455170d951945c270445170ec11e45ccbf44bb12c8b92458d82a69171f6104bb4922e3ec208f69c45c2004511708811845c2c4c41170a931f85c2e4c5e170f131b85c3a4c4e1717931d85c39cc5617084b1985c5d2c4617088b1e85c39345a170ac31a85c98944a1738c51c85c2734521708431885c7e0c42170a251f05c5df45c170ae305114d82e68e6260b876c8e82e61262a0b87978c82e1002220b85b88f02e1c9a2c0b8fff8d02e4de6240b84328e02e18ca280b87328c02e3f0e200b84b38ffce1c022ff386778dfce1e6a27f3848a8efce1ae62bf385b98cfce2ee623f387898f7ce19262df387498d7ce19a625f38fc98e7ce3fe629f387298c7ce679a21f385688fbce19222ef387448dbce131208749379c379c75e7174713b94abce14a238129979c200445e70e4d1e79c332459e70ac91a79c2f5c49e708571c79c3ba451e717d31879c20cc41e70f131fb9c3a4c5ee70cd31bb9c394c6799277384008edce1c9a2b7398b98cdce1992237385648f5ce17ae2d73879a8d5ce14a2257386fc8e5ce19a229739b1c83ba262e70b3f10b9ce9cc1dbd3e7386a98b9ce45da36738789899ce12162fec9d39c393454e70f351939cdfb444e72f1d1e39c273458e72fed14ae4d1ce1db2247385b88e1ce3f8a287385618c1ce6126207386cf8fece11ea2fb396998dece160a27b387828eece110a2bb384c38cece10ce23b386ab8f6ce179e2db384378d6ce3ee225b384788e6ce12de29b386978c6ce17f221b391598face181e2eb384228dace2f1e26b3877e8eace1a622ab386b88cace411209389159c20047967390d1659c3a4c69670e531259c2acc71670a511459c2d6461671f511059c31a47e670f111799c22046e672c011399c2e4c76670f131599c5e4c666717d31199c222c7a67262516264b4ce1dde3e329a99c3bf44a670d311c99c29d452670d711899c7fcc42670c9305a94f8ce6c662e3386f38ef4a6c6708011319c393474670d011519c209c646709271119c37e478673ef91619c314c68670e531219c3c4c70670e931419c242c60670d4b1019c292c7fa709cd17e9c98946fa738c513e9c33f410853bd38feb8af4e167e33d39ee988f4e792a20d29ee9c3b0c5ba70dbb1ae9c2eec4ba717bb1ce9c7eec53a70ecb18e9c272c43a70bcb1f69c5f2c5da70f2b1b69c3aac4da70dab1d69c29ac55a70aeb1969c5dec45a70bfb1e69c35ac59a70beb1a69c396c49a7083b1c69c268c51a70f3d1869cbd4c41a73793045f4fd4e18d2088097a9c30046ea7177113a9c7f1476a7094d15a9c391466a70c3d11a9c32247aa70a8d16a9c7f8c6aa7084d12a9cc3e472a717ed14a9c226462a7265310a9c2d247ca71fb11729c32046ca70ca11e294994e18023a538ba88a94e1aa2325386408894e11423c5390be8b14e7b3a0d949a29c354c48a708d31c29c3c4c50a717931829c242c40a70d4b1fc9c252c5f27262516764de4e66fa)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x843130bc23b4742f0e9d150bc32b4642f0aad110bc39d4782f0d39160bc218c682f0d8905064905e11ca3817845482db2502f0a25180bc2b0c402f3be71ff3c7df45fcf0efd1bf3c288c4fcf0cc505c74ef9e16e22be787268cf9e158623e785ff8f79e17062de784218d79e11da25e785718e79e1d3a29e785118c79e155a21e786318fb9e700e2ee785128db9e118a26e7841c8eb9e1c720b8e9573c2dc465cf0ac31173ce19c79cf0d051673c2c1469cf08851273c2e1c71cf17571473c5f3c61cf28451073cbd9c7ecf1f61053b4bd9e640a3767858c89d9e1a323b6784148ad9e3f523367966a88d9e72ce3d6786dd8b59e4cce356787658959e1b5628069cb3c7ef452cf087d18b3cf25442cf0e3d1f33c2f745ccf0c0f1b33c2764458526678fe28e99e129a2a6786dd8c99e1776226792838f19e1d962c6784e58d19e1c4a246795158d21a70cf3fa714934a19e1822306784888b3e240cf0cb905d44fe9e3f8a2fa786638de9e1c6e27a78bf78ee9e508a2ba78fb08ce9e19ee23a7858c8f69e1a322da799028d69e59aa25a790d38e69e114a29a794038c69e53f62ffa90d3c7f147d4f094d1753c3b0c6d4f0d191353cc814754f08e11553c2e7c654f257b1153cdc4c794f2b5d1653c2cb4694f3e7b1253c268c714f0a3b1453c38ec614f0e251053c3b2c7e4f09cb1793c296c6e4f0bdb1393c36ec764f0e6b1593c216c664f1fbd1193c21f47a4f0de31693c32f46a4f32f11293c2134724f0d5512ed4a49e1802312784a68849e1d863e279d638b89e450e362786e48989e17923a2786838a89e145a32279f638889e3ec23c27983c8b09e3f2e34278fb58909e11d6382786758a09e4e0a302791428809e47923fc787658bf1e179637c7841589f1e197a3bc785f18af1e4bf233c7853588f1e3f363dc78fed8b71e2f7635c784ad8971e109a39c7843e8a71e1aaa31c792ed8871e11c20ed69f63c7f145d8f17491b63c2e344d8f1f6112fc4eb1e18022ac784a68cb1e12ca22c786b28f31e16ca2cc785238d31e113e24c795438e31e5d0e28c78fde8c31e10fa20c785ee8fd1e468e2f4794038dd1e1b56274784708ed1e1d962b478bb78cd1e14b60d9491a3c991c7a8f0d8516a3cea1c6a8f1fc512a3c3b0c728f0a5b14a3c396c628f0ecb10a3c2f2c7c8f177b1723c3a6c6c8f363504d14991e10023a4785618a91e1d86324784708891e1ac23c4785308b11e2ede344784408911e11ea384786ca8a11e1626304785498811e1d3e3f87852d8be1e1cb63787878989e1e1d263b8787658ae1e17963387846588e1e2e963d878bbd8b61e3fb635879c628961e134639878fb18a61e1bc6318785118861e109a3e878fbe8b21a5d0f17bb1b43c2f2c4d0f0e5b1d43c365465352a87841e8ca1e1c1a3a049143ca114790f08e118434b21e101a0c629a43c28ec490f1f5b1c43c2cb4510f1fdd106d4c21e70f6208784a68fc1e780e2f0784a38dc1e53f6270797fd8ec1e500e2b07986d8cc1e640a2307868c8f41e16322d07966a8d41e644a25078fe28e41e1d86290786dd8c41e3f76210787658f81e2f962e078bbd8d81e1336260784d18e81e2f4a2a0785e28c81e17c622078bf18d282780f30fb12454b01e3eaa340784268901e3faa0c549c03c303417e128078bb88c01e3f8a20078ba48ffee3e920c8897fdc25346ff70ec313fdc36ac77f7086b15fdc3b2c67f7082b11fdc36ec7bf70afb16fdc7ef46bf7087d12fdc7f7473f7083d18624a7ee3f8a31fb8761887ee14763efb849d8bbee1d9636fb85e589bee15363afb86dd8abee11f632fb8fde88bee10fa3cfb841e8b3ee134634fb85f1893ee1bc638fb8bd28a3ee2e9232f0987dc7f1441f7094d1fbdcc8145ef70d191bbdc2c644ef71f471dbdcb35456f7371319bdc95ec46f70b2d1ebdcf9ec5af717491abdc2e3465e1257b8fee8e5ee5ab6297b84728c5ee5226087c90bdc84942f753e7b8fe28b9ee129a367b8761899ee56ba3a7b85968a9ee1346327b851d889ee1d963c7b854d8b1ee1b76347b8bd2891ee17c61fbc9c3dc300450f71771183dc7f1440f7094d1fddc3b0c5f770d851bddc22944f770e251dddca8ac5777333b19ddc3044477709111eddc2a045b770d811addc28244b7709471cddcb3e45377304d18ddc2cb443770a3b1f5dc38ec5d77093b1b5dc7d844d770ecb1d5dc272c55770bcb195dc3c1c4577096b1e5dc36ec597709ab1a5dc5dac4977091b1c5dc23ec51770d19185dc2c6441771fbd1f9dcf2545e770bb11b9dc268c4e7717a91d9dc3b8c56770b39186e4ccee5726233b86008f4ee129a2d3b87618d4ee43b6253b8fde8e4ee10fa293b9e4a8c4ee3fba213b85968f8ee14762e3b871d8d8ee1276263b87658e8ee13962a3b85e58c8ee1636223b852d8f0ee17b62c3b87358d0ee10b6243b847d8e0ee1346283b865e8c0ee1bc6203b99788ff6e76c22fdb84268df6e168a27db86aa8ef6e4bb62bdb986d8cf6e1a3223db858c8f76e56f22ddb84d08d76e17420b4892edc300473b70d9514edc285463b717a1135a4876e129a3edb86dd8bb6e177636db8bdd89b6e1d963adb84e58ab6e179632db856588b6e14763cdb8fad8b36e1cb634db85968936e3fba38db99ad8a36e41b630db8fb082dda41b717711fadc25345eb70b191badcfcf44eb70d6d1dadc312456b71f89076a4cd6e11ca235b86ca8f56e49162d5b86008d56e4182255b97ce8e56e1d52295b8fd08250262b70ecb10adc2f2c7cb70a3b172dc5eec4c55365b87618996e7e7a3a5b85b18e55254b7311b192dc2f9c44b70c011e2dca16c58b71f811a2dc210448b70bc71c2dca26c6905285b84a68c16e1d86205b9dcd8fe6e125a2f9b86968de6e1146279b944d8d2aa77370c0115cdc253467372dab11cdcfd347b37229b16cdc826c6b37096512cdc359473370e1f14cdc820463373e9510cdcf2547d370bcb174dc243c6d370e5b134dc276475370995154dcc86c653708e10bb748a6e18023c9b84a68b26e1b92349b845b8926e514a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x29ef9f9685dea63df0c0110f7c5dc47ddf0c111777c38446ddf09111377c2e1c75df0c471577c331c65df0a271177c2a0479df0f071677c349c69df2b6f18a6493be3f8a38ef84528a3be6eae30ef85c3883be188e3f6f86638bdbe144e376f878389dbe1a4e3b6f944a8adbe1bb2337c99b7c3b0c46df2aaf1eb7c268c5adf177b1ab7c2bec4adf0ecb1cb7c20ac52df0a9b18b7c2f6c42df0dbb1f37c21ac5cdf1fbd1b37cf2544cdf08bd1d37c3b6454df23af1937cfebc44df0a671e37c2d9c58df08171a37c3a5c48df0ea71c37c2e5c50df08e71837c369c40df32ab04f34febe2ee22faf8fe28debe7d5e27af9ff28eebe189a2baf86a48cebe510617a491d7c2e1c7b5f0c4716d7c331c6b5f0a2712d7c3c1c735f0d2714d7c251c635f0c8710d7ccaac168d3eaf8fe28babe2e9236af8fa489abe6eae3aaf902789102555f1fc51957c3cf4455f1fbd1e57c36ec595f0ecb1a57c36ac495f0be71c57ce4bc515f17491857c7d24415f08a51f97cdd5c5e5f28951b97c2e1c4e5f0c471d97c331c565f0a271997c3c1c465f0d271e97caf2c5a5f09471a97c27644a5f32ab12204e4be3e8e20809497c2534625f0ec31097cae3c7c5f2b4f1717c2f2c6c5f093b1317c2dec745f2ffb1517c2cb4645f1fdd1117c21f4785f0dbb1617c2eec685f0ecb1217c272c705f0cdb1417c5dec605f1f5b1017c268c7f9f35cf17e7ca73c6f9f0cc313e7c39b4779f33cf15e7c2f9c6ead33cf860088f3e2ee23dcf86088b73e12220cd49ae7ca96c4b9f0c471ce7c2d9c410129cf86008c73e2ee221cf8fe28fb3e2e922ecf8fa48db3e114a26cf85f38eb3e6eae2acf86088cb3e122222cf85c38f33e188e2ccf86638d33e144e24cf87838e33e1a4e28cf944a8c33e128e20cf856a8fd3e1bb22f4f99558dd3e1b1a274f92208ed3e197a264095a7c7f14669f094d11a7c3b0c7a9f17ab16a7c5eec6a9f08fb12a7cfa54729f1fbd14a7c21f4629f09a310a7c5d247c9f1f491727c32f46c9f1fdd1327c9104749f0ed91527c2cb4649f3e0f1127c813c789f28071627c299c689f0b671227c205c709f0e971427c2e5c609f20dd04734813e170e3f8f86238be3e198e378f851389e3e1a4e3b8f906e8251a571f0c0119c7c2534471f0ec31ec7c5d445b1f308f1ac7c2f2c4b1f17ab1cc7c7f6c531f17bb18c7c23ec431f3e951f47c7ef45d1f087d1b47c268c4d1f0de31d47c7f74551f1f8d1947c2cb4451f0d551e47c28ec591f0ecb1a47c296c491f09951c47c5e54511f0ea112874c23e1802208f84a68fc3e2ea22f0f862d8dc3e1cb6270f849d8ec3e5ff62b0f85968cc3e11ca230f91d58f43e2f2a2d0f87508d43e641e250f84f08e43e1502290f87408a01a621f0ae91087c2f9c53ed3e0f87618b83e1476360f849d8983e1d963a0f85e58a83e44ae237c9907cafdc1429220f87618f03e401e2c0f84d18d03e2ef6240f847d8e03e1d96280f85e58c03e1b762c549007c3cf47fef0b0317fbc7ef46fef30cd046149fde197a3bf784468c2c257ef094d19fbc3b0c47ef3e951efbc2f2c5bef093b1afbc2cb44bef1fdd1cfbcdc0c10f929f786008c7de2ee221f78fe28fbde7d6e2ef78bbc8dbde154a26f787028ebde180a2af794528cbde573a22f79f4a8f3de17962cf786e58d3de1cb624f79ebb8e3de3f0228f784208c3de182220f784888fdde188e2f7786638ddde144e277786938edde150e2b7797d28cdde101a23778bba8f5c27aef3afd16bbc82046aef0e3d12bbcbaac72ef3c9514bbcdedc62ef080110bbc39347cef0837173bc92ac6cef3077133bcb4b474ef0c65153bc299464ef0b6f113bc33bc78ef0ed9163bc3cd468ef0a51123bc334470ef0bd5143bc833418a530779255881de5a5a3fb7876c8bede107e2fdc9bdbc30044f6f094d1ddbc7e94576f096519dbc3594476f17cf1edbc5fbc5b6f089f1adbc3a7c4b6f0aef1cdbc243c536f099518dbc2764436f20dd0bb74fade7a6e2eb784f78a4da6d6f0ec3135bc36ac756f086b155bc3b2c656f082b115bc36ec796f0afb165bc7ef4696f3c95125bc268c716f0cbd145bc243c616f2257105bc2bbc7e6f09d9179bc83741d3d3737852d89cde1cb63b3787658acde1796333786d588cde500e3e949e9bc30045a6f094d1a9bc37244a6f0d071c9bcfd5c60f1293794228c4de640a2137941b8f8de573a2e379f4a8d8de17962637872d8e8de16f62a378fa38c8de75fa223792558f0de5a5a2c379cc08d0de5d56243795368e0de1db2203c941bc7d1c6ead303784a6880de1d863fd787158bf5e125637d7876589f5e17963bd7851d8af5e2ef633d78bdd88f5e570a09a29eebc389454552dd786308d75e1dde31d692ebc7f1473af094d14ebcca9c1d8531d785f38ab5a43af1f6107534fb5e129a2ed7840e8db5e17da26d785ca8eb5e42f61fbc956bce65c65af3cd7116bc23844ead3cd78fa38b35e11c234d79fab8935e61ae38d79bab8a35e5cae0d9e986bc915c41af1f610fcb4fd5e3ed62f579ab38a2926eaf21570fe249d5e18023b5784a68ad5e12ca3357852388d5e2ede3d578bca8b55e14b63557872d8955e1d96395785e58a55e1b56315794038965242af08a51f2bc2a94534d2e5795ce8d95e7d2a265792558e95e17962a5790658c95e1cb6367c912bc3b0c78af0dbb162bc35ec68af315d0fde4915e1802385784a68a15e1b92305785e48246240af20c51fcbce3145f2f39391bcbc210c4f2f0e4d1dcbc2b0c572f1f7d19cbc33f44b2d239787268f65e15862d979fe58d65e11fa2597938e82732732f1fc514cbc25d4632f2ae710cbc5de47d2f248b174bc2ba46d2f0c05134bc3814752f083f154bc2384652f0f2f114bc293c792f0b3f164bc22fc692f0efd124bc2004712f0b71144bc3934612f0ac3104bc2ffc7e2f17ff178bc7ffc6e2f0d61138bc2984762f0d31158bc2204662f0b13118bc2a4c7a2f0f13168bc3a4c6a2f0bb3128bc5fcc722f0a0b148bc322c622f084b108bc5d2c7c2f38c5170bc2e0c6c2f) (ReplayFast.packedGroup 6 0x76c1a46095b061d0266c185c091b062fe27ac1860496b06e5826ac186c292b061c4a282ab960c7f14a58317513160c5d8c858317a53e60c3b94b9830ed53660c3644998344c13a60c33d4a9830dfd3260c2ea4555944c18ba89e3061bc258c1868c9a3062ed217c4a460c3004e18317712860c7f14c1832b932060c5d8cfe8317a52fa0c3524de830c8927a0dad04ee8309412ba0c3b94ce832a8723a0c3154f68308352da0ced04c6816b41860092d0615227341876a94d0610420a48b1a0c205486830c1d3ea0c23a42f895d4186009b506129a4d4184b29d50616ca2a86aaa0c2534ca83494122a0c2d9cf2830cd72ca0ca01cd2836181059652506129a7141af209450614ce61418bab90506500e7e41a8c082cb2bc830c013720c5dc49c83094d3b20c5d44ac8379813320c37248c8317c93d20c7f24b4830ca73520c38dc948309b73920c2604a48317cd3120c3b5c848333b93e20ca01cb8830dd93620c213498832b933a20c5d8ca88308593220c2df488830ee53c20c315cb0832a873420c3b5490830c553820c3644a0830c8d3020c5e24808367813fc0c5de4bf030d4337c0c5edc9f030c9d3bc0cd234af033ccd1b3659e063f8a47818bd29ee0615725b818be29ae0614ae4b818bdc9ce0615f25381861498e06170a438191129f6065fda5d8196269b6062fa64d818fe99d6061e2655818649996061d6645818bd98a092f303094d2cc0c2cb4d303518124c0ca01ce3030e973f405460617ce618195c99060666821762bf40c3004bd031fc53740c25349d0317513b40c2294ad030aa53340ca01c8d0317633d40c205cb5030e813540c2e04950308e73940c2df4a50317fd3140c25b4850309fd3e40c3784b90317a73640c2e5c99030b193a40c3be4a9030ea73240ca8b489030c9d1b965e2062ee258818fe29a206621e4881bd809c206107a508195ce9820610fa40818ba49fc063e925f0186dd9bc061d964f0186d59dc06ce02570185f383222ce030c012380ca19c2ee17b018fe296c067ebe6b018bbc92c06154a7301879294c067d2a630185e590c0612567d0185b59740618b66d01872d9340612767501853d9540616f665019fbf914061c2a7901937f964069402690186ec924068c027101af0094406571e6101866b904061c6e7e0184db98002bc0356013700da0049c030cc73b00c289c8401560186239980616ce4800a300c2e1cf4030a672d00c5d5cd40348011ad5528061d4e72018783948063f2e6201a400892aa84030c013e00c2534b80317513600c3764980360013a00c28b4a8030dcd3200da00488030a813c00c3604b00324ff18f75a00617ce48019d7e9c00641025001917f821f2c0030c012000c25347fff0ec317ffcae3c6fff0d0713ffc329c77ff178115ffc5f3467ff3afd11ffc82047bff087d16ffcf2546bff3a7512ffc315c73ff0bdb14ffc3b2c63ff177b10ffc268c7dff0ee3177fccdf46dff30ff0bdb49bfe18023aff84a68abfe12ca32ff86b28265245ff094d1e7fc3b0c59ff0ded1a7fc3cf46bdd24ff987f8e3fe13c228ff8bf682e5261ff1fc5107fc281469bd3f7f86008bdfe2ee2377f8fe289dfe78fe3b7f99df8adfe1882337f852088dfe14ce3d7f85b38b5fe102e357f874b895fe2fe2397f86048a5fe1d4e317f8473885fe5ff63e7f86ec8b9fe777e367f9220899fe41ba3a7f91168a9fe172e327f8502889fe545a17a69e3fc300458ff1f811a3fc210448ff0b871c3fc311c50ff0cc7183fc289c40ff0f071fdfc251c5f7f28951bdfc37644f7f2bbf1ddfc820c57ed2bbf937582d1a677f3afd11dfc82047b7f2eab16dfc38f46b7f087d12dfcf254737f1fdd14dfc2cfc637f36bf10dfc2dbc7d7f0c2f175fc2e7c7fbd36bf85b889afe15863abf9f9f8aafe1dea32bf86fa88afe1bde3cbf867b8b2fe13be34bf86ec892fe1e6a38bf85288a2fe2faa30bf8679882fe707e0af29f9fc20045e7f0e4d1b9fc84fc4e7f1fa51d9fc3194567f0a65199fc335c467f0cef1e9fc25dc5a7f24ab1a9fc3cd44a7f0dd91c9fc2944527f3d81189fc9db411e5213f85b88f8fe15862e3f9fef8d8fe160a263f84428e8fe14ee2a3f86978c8fe1bb2223f879a8f0fe14a22c3f846c8d0fe1966243f85598e0fe1926283f87498c0fe1a16203f97f68f8727fbf1fc517efc937c6fbf25df13efc3b5c77bf0d0f15efc2ddc67bf24ab11efc27647bbf279316efc357c6bbf0a051e6f4977e5dbe39df876c8a77e11ee31df845f8877e1dbe3edf995583c3a5dbf1fc51b6fc28144dbf3cdf1d6fc92ac55bf1f97196fc5f5c45bf20df062b4f37e129a2cdf84f68d37e14060b42926fc35dc71bf176f146fc2bbc61bf090f106fc37644dd53f5f86008bd7e129a375f9e2f89d7e3f4a3b5f84b28ad7e1aca335f852388d7e2ece3d5f8be78b57e2fde355f844f8957e1aee395f9b9b8a57e1bb2315f84ca8857e2ede3e5f9b2f8b97e6d6e28069b2fcebf44cbf20811d2fcbaac54bf3c95192fc2bbc44bf26eb04874f17e18022c5f84a68d17e443e245f85e48e17e3f92285f86838c17e194e205f8bab8fe7e19ae2f9f871b8de7e136e279f84c08ee7e2f022b9f85168ce7e3f2e239f9b9b8f67e1bb22d9f9f8f8d67e1dae259f9b4f8e67e75fa299f90408c67e5d56219f9e4a8fa7e2fae2e9f93758315a6d3f0ec3134fca01c753f0dab154fc21ac653f0ecb114fc20ac793f0dbb164fc2bec693f1fbd124fc268c713f0cbd144fc895c613f17d7104fc83742f6d3f1f87618bc7e2ea2371f870a89c7e743e3b1f94038ac7e1b56331f843588c7e1d963d1f84158b47e1c56351f85ed8947e1b76391f857d8a47e13c2311f8fde8847e10fa3e1f84d18b87e2f2a361f86aa8987e1bc61f8c9d0fc8204543f32eb190fcf25418ad221f84a68f07e1d862c1f981b8d07e525e241f91078e07e66de281f870a8c07e17ce201f92778ffbe7d2a2fef85e58dfbe16d627ef872d8efbe63de2bef9d7e8cfbe410223ef86f68f7be1e7a2def843e8d7be132a25ef84d18e7be1aaa))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcd73868c2f3ca1a30def3068c2c7c81a30e013fa8c2dbcbea37a2137a8cdd5c9ea357113ba8c268caea31f6333a8c3b64b6a14751854f9ed466a66084eada8c2dc4d6a31fff25a8cbfcce6a3094d29a8c32f4c6a3088d21a8dd784faa31fbd2ea8df884daa30dbb26a8c2eeceaa31fbb2aa8c3b2ccaa309cb22a8c5f2cf2a31f9b2ca8c336cd2a30a3b24a8c2fece2a30b2b28a8c7d6cc2a30f3b20a8c27ecfca3099b2f28c20ecdca338612728c2cb4eca3084d2b28c3954cca30cf52328c390cc4c17a5184f79a142b4a30cd33528c2b4c94a30ed33928c3c4ca4a30e933128c5e4c84a3084b3e28c2c2cb8a31f4b3628cc0947a594c518528889f2e8a30cbd2a28c2234c8a31fbd2228c28d4f0a30dbb2c28c3b2c19b56851879792146180270518fe294146129a60518761901469bc27f91a94897e464e0a6f9184d193e462ef677918fbd95e46f4426791876591e4613967b9185e496e463f926b91871b92e46136e7391876b94e462f6e6391871590e461b767d91848d9764667726d91843e93646792a759186ec9564617f26591864e9164617ba7991862b966464b1a69919bc6926461d2671919e66946461ca6619187999064615667e9184b997a462e966e919c6293a463f067691870195a465d8a66918ba291a46104a7a918fa296a464dca6a9184ab92a4614ae72918ffc825e2a5236c913148c32f4fc214291864e9f24610d25c919a1c837a2d9235e112648d9244e92317d73c485524613220c88b248d344489230ed73c48d5c4419e958918bb89a246131a489185469c24615aa509186449824613223b92a048cde34fe230e931d2c57c461d866f1185ed93c461b767711975282132ae23094d3388c276c8e23315b06ed5ec4616e25b1185619ac461a624b119eb89cc461ae2531186a998c461e26431186699f4461a965d1185f89b446181a0a22a688c3b6478c5751184009544616e265118498914461462791185f89644619a669118569924461e26711187499444618a6611185499044665720880bf08ca6143f795e1185b89b8463f8a4e1185619d8461dea561184fa998461bea461186639e8461c6e5a118bdf9a846173e4a11853f9c84613be52119bab988461e6a42118bfc9f04614a25c11a3f09b04619a24c1184689d04613b2541186ec990461a22441184479e04619ee5811861e9a046792a4811a9709c0461b76501185dd98046180a401187659ff8613965fe187279bf861ab64fe18fad9df866a6657e1862a99f862eca0cd4a3f0c3934f7c30c532df0c394cd7c30f1325f0c3a4ce7c308f329f0c242cc7c3177321f0c3754fbc330252ef0c2254dbc30de51a9c53786107e79e0baf0c7f14abc3088d32f0dab848bc30bc53f105e786d3c20d9eacf0cf354191169e18fe2927861d8671e1b97094786124a61e18702907861c867ee1a77097b8613466ee1841b9e8829dc36ae13b70c23dcadc30dd93370c2cfc8dc30edf3d70ce9ccb5c30d1d16555ab86197a4ae1844690882e5c30b3f347054b86129a62e1843e90b861b767ce185dd973861d966ce184e5933861ab674e1851d95386165664e18fad9138613f678e1862a963869ac20b2cb470c3b0c91c356a13870c7ef4a1c30dbb3070c2eec81c31fbb3fb0c3b2cbec309cb37b0c5f2c9ec30dab3bb0c7e6caec30d5b33b0c336c8ec30a3b3db0c5decb6c30bfb35b0c2cac96c31f5b39b0c3ceca6c309fb31b0c266c86c3083b3eb0c268cbac31f6336b0c3b64b2c14d6184a69d5864a0e55619f2e995866cb6456186b69e586121a1f54acb0c3934d2c3094d24b0c20dce2c31f4728b0c2cb4c2c3280720b0c3cb4fcc31fdd2f30d8984dcc30c552730c3b7cecc30f352b30cdfb4ccc32f1d2330c2734f4c30de52d30cb2acd4c309152530cbfb4e4c317652930d268411ed62618fe290986111a7c619db097186109a6c61bf10931861c92746185e2951863fc664618bd2911861c0678618621961861e0668619c30921861b0a706184e79418614aa6061847c9018616da7fa1841497e866cb66fa1847b93e8616e277a1856195e863e8a67a1843491e861dd27ba18be996e863fa66ba1841992e861e2673a1864994e861d2663a1866990e861d667da18439976861a966da18bd99368612e675a185f89568610f265a1851191686144a79a18fec96686174669a18598834e293431f5538d0c941ca3433e5d30d0c24346cb541a186009fa862ee25ea185089ba8612224ea186c09da8675820b46ab50c20dccd430ec32350de884f54309a32d50c32f4d5430ee32550c378ce5430ed92950c7d1cc543094d2150cdd5cf9437e212e50c3924d9436d212650c2cb4e9430a3b2a50c3b2cc9430bdb2250c36ecf1430d7b2c50c2134d1433c952450c3d0ce143080d2850c2df49e4160a18400902861aa67f219e2c97c861e266f218bc88eab29e430b713b90c3b7cae430f0f3390c3cd48e430a513d90ce964b6430cd13590c3a4c96430c533990c2fcca643080b3190c3c4c864317b53e90c334cba4322e3063a5b486129a4d218fee9d48610fa55218bdd994861796452185bd9e4861e86592184b69a48617fa49219f2e9c4861dbe512185279848611ee412186fc89ab2fc4317712f10c2534dc4332f12710cbfecec430b2d2b10c3224cc431fdd2310ca85476c17a2184a6968862ef66a21847d928861d96722185e5948861b766221849d898aa84431fbd3e10cb99447b15c2184a69b0861d864c2187119d086107a5421870699086ce02442193829e08610fa582186dd9a086177648218bdd9c0863f7650218765980861396402185e59ff062f965fc185659bf061b564fc185759df06113657c186ad99f06147647c1845d9ef0616565bc186359af061ad64bc185f59cf06183653c18bcd98f063eb643c184fd9f70612565dc186ed9b70613364dc1841d9d706ba8255c1aaa099706145a45c18bb69e7061b9a59c1a4e09a70617ce2806a4e0c7f14e383084d28e0d7b04c3830f2520e0c5d8cfd830d43067a57b0618026ec18bb893b063f8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcb136a4c7e3c9a934e493aa4c272caa93091b32a4c2eec8a933c953ca4c283cb293258d34a4c973492930bf138a4c9894a2930eb130a4c2ac482930ccf3f24c2204bc930d793724c380c72714e4984a69d92618365649863d999261572464984dc9e92612da1ffcad24c3b0cd4930ca32524c2a8ce49338152924ca01cc49331ad06dd50926127e7c49861f97126115e3756b624c7f74989308e51d025d126170a54498bba991261a624449877e9e1261ae2584986a99a12616a648498ba99c1263ea650498469981261e26404986499fe261d265f8986c99be262f264f8986699de261d66578986a599e262f66478986659ee2612e65b8987459ae2612964b899c629ce2677ce0a24a9c4c36acc71317ab21c4c3b2cfb130bcb2ec4c7dacdb130a5b26c4c372c4b79758985ed956263fb665898765916261796798985659662611d66989872d896f2931309a51bab5c6262eda6a08a8c4c2634c313088d20c4c31543ea97e898fe297a26148a6e8987068aee29d13083d18ca5da2611ca0b2cab44cf2341a1d6689bc4091a2643027a89849d96a266d026a8985e592a262f562806b944d13c4f1015289879798a26117e4289859f9f2261dde5c8984009b22616e24c89a3849d226139e5489847b99226a112448984b89e2261ae2588984d89a2261d62488985189c22612622c80a844c354cc11308d32044cd14cfe130f132f84c5e4cde13090b2784c352cee13094b2b84c9894ce1338c51bcb51c2611ee7b09b70496c2666fa6b0986b892c261e1e7309869894c26187a63099e4a90c26149e7d0986dd9742617766d098fdd934261d96750984e5954262f96650986d59142615d6790985f59642613366909844c924262ee271098fe2944263ff261098422904262f4a7e09852c97826138a5490b704c354c9c131f533b04c3c4cac130d933304c2c4c8c13090b3d04c30ccb413262512f65a8263f8a4a0999029c8266e2652098bbc98826180a4209841f9f026cfe25c0987979b026167e4c09845f9d0261c9a54098527990261dfa440986989e0261ae2580986a99a02611a6480987899c0262f26500986f9980261216400986a59ffc612965ff18bda9bfc6139a4ff19c629dfc6108657f186568d4cacfe3080123f8c3934f7e308652df8c39948ea16bf1844692fc617ca73f1ba2894fc676e2084cb1f8c22fc87e3208d3ef8c3a4cbbe3175336f8c25c49be309cf3af8c293cabe30eb13d88597c64bb60c88a2f8c5dc4f3e3094d2cf8c20f4d3e30e0d24f8c21f4e3e30dbb28f8c2eecc3e317bb20f8c7eecfde30ecb2f78c272cdde30bcb2778c5f2cede30acb2b78c36accde30d5b2378c28ecf5e31f5b2d78c396cd5e3083b2578c2cb4e5e3084d2978c2394c5e30ed52178c7d54f9e32c072e78c3154d9e30d952678c3234e9e332b12a78c3224c9e309910fdb513c6129a78f1ae10963c617ce68f1b668923c6185a70f18516943c62eda60f186e6903c641967f71942297dc69c626f71b19893dc61b3e7771879795dc61db267718fa391dc66eae7b71841f96dc6167e4d70b5b8c25c496e30d7139b8c2004a6e30b7131b8dd44486e309313eb8c2524bae30ab136b8ccbb411014d7186009d5c6129a55718761995c6e76245718bbc9e5c6af62597184d19a5c62ef649718fbd9c5c656ba51718765985c61396417184b59f9c61b765e71843d9b9c61af64e71848d9d9c63f7a56719e4a999c613da4671b2389e9c641ba5a7193b99a9c611ee4a71868c9c9c61c32527184e0989c6128242718bd49f1c619425c71845f9b1c61e864c71847c9d1c61e72547185bc8273ac8e317f92238c3004f0e31fdf2c38c9dccd0e30f432438c7ddce0e30a032838c3464c0e30e192038c23e4ff6309c12fd8c3ce4df630ecf27d8c2504ef630ca105bc55ec61e7a67b18fde91ec62f767bb185e596ec616f66bb1a4d892ec61bf208f6b9d8d7cc4a76341b131d8c3cf487630b033ed8c7ef4bb6317bb36d8c2f2c9b630b7b3ad8de6c4ab6349b132d8c3b7c8b633a73047b5e6c63f8a59b184929a6c61c0a4ee0a4d8c7f14e3630ae928d8c941cc3630e251e71506c6129a7eb1876197ac613466eb18bbd93ac63ef676b195ae95ac61d9666b184e591ac615367ab186dd96ac61af66ab1848d92ac6193672b18fde94ac613da62b190b990ac61dbe7cb18fe2972c6445a6cb1847b932c6545a74b18702952c61ae264b184b8912c6149e78b1870c962c61e8668b1ba88922c6196270b1845c942c61e7260b18724902c62f4a7f3185bc85f12be630ec33798d6cc45ed94f3184009dcc61102573195ac99cc616264731842888c82f66337970fc156cc61e7a7e10b598c37a496630be93998c31a4a6630a29044058cc62ee243318fe29f4c61d865d3195e59b4c6117a4d318fde9d4c61b7655318bdd994c63f76453187659e4c6179659318be59a4c61b5649318bbd9c4c61bb65131841d984c61346413184469f8c676c25e3186449b8c6178a35c2a718c2004ec630c012b18c5dc4cc631fc52318c3934f463094d2d18c3b0cd46308652518c3194e4630e652918c311cc4630bcf2118c37bcf8630e012e18c2dbcd86337572618dbb44e86309d52a18c22f4c8631fbd2218c36ecf0630bbb2c18c5eecd0631fbb2418c3b2ce06309cb2818c2f2cc06317cb2018c36acffa31f9b2fe8c336cdfa30a3b27e8c5decefa30bfb2be8c3ceccfa30c7b23e8c376cf7a3083b2de8c268cd7a3088d25e8c2134e7a33b6129e8cc3e4c7a30c8921e8c2b3cfba30e492ee8c2f14dba3354326e8dab84eba30a9f2ae8c5fb4cba31fed22e8ce184f3a32fa12ce8c33e4d3a30b3524e8c2954e3a30b9128e8c3944c3a3094120e8c3b64fda33a612f68d0a4412ed6ed185b893b463ffe76d1867795b461e6a66d1848a91b461ae67ad185b996b462ee66ad1878992b46192672d1874994b4619a662d18fc990b463fe67cd18729973461db231f2b668c200499a30e4d3a68c3b0ca9a37a513268c7e9489a308653c68c3194b1a30e653468c311c91a3) (ReplayFast.packedGroup 6 0x6a598538929661ad2725985189496652ca0cd8b12cc300484b3094d3e2cd0164b8b30d19362cc7dac98b308eb3a2cc33aca8b30ecb322cc2f2c88b3082b3c2cc2b2cb0b317bb342cc256c90b30941382cc7ef4a0b30ce5302cc37b41b29405986009fe66129a5f9985f69be66103a4f998fde9de661b7657998bdd99e661d96479985e59ee6615965b99872d9ae6612824b99867283652e73359e9073f54e66180263998fe290e662ffe7d99906597666508a6d999b8993666d8327599b10c956662e8a6599859291666b4327999870c966661a326999ae0c926661052719986309466612826199871090666da327e99ab4c97a6699326e998bf393a66197e7699875f90f22ad330801334cc39348d3317ff3d4cc2b24b5330d37354cc2b5c95330857394cc941ca53309d9314cc7ef485330e3d3e4cc22f4b9330bd7364cc3cd498a14c998bff9d266f13254998fb3992663f3e4499842f90f22f13308012c4cc2dc4d13317ff244cdc464e13309d1284cc3744c1330a17204cc269cfe3325072f8cc2764de331fbd278cc38f4ee3308bd2b8cc3b9cce330f35238cc2944f6334c512d8cc3344d6330c53258cc394ce6330f13298cc3a4cc6330dd3218cc5d4cfa330d692e8cc23e410e16d1984009346616e275198bf0954661022651984439146613b279199f7c964661732691985299246619260b32b88ccb674a2330e4d308cc2b0c823343c93f0cc941cbc3308dd370cc33749c330add3b0cc370cac331fbd330cc3b648c3308bd3d0cc970c17bd5a1984a69a8662ffe4a1985f69c8663f7a52199283828fac4331fc5210cc5e94f833375716ce5706678120c00b60cc3b0c98330a9b3a0cc266ca8330ecb320cc5f2c8833177b3c0cc7eec70f15819903382922d0330b0d35a052066193a7019843494066587260198be99006618667fe995b697fa61e266fe986c993fa61a0677e986a595fa61c962cecb3f4c25048fd326b13df4c5f941b295be985b89afa6b3d24be986f89cfa6120a53e98bab98fa62f9e43e986579f7a6135e5de99bab9b7a687924de9bc409d7a61c2a55e9a764997a612ea45e9876c9e7a62ff25288acf4c2cfcd3d3094d24f4c3b0ce3d34bc928f4c3854c3d36ae920f4c328cfdd30aa32f74c307cddd31fcd2774ce054edd35a492b74c5eeccdd30bcb2374c376cb5d17ae986468da82b5d30cf5142d5aba62ee24ae987619cba6bcd252e9864298ba6150a42e98fab9f3a63f9e5ce984179b3a6155e4ce9876c913a2e9d3094d2a74c2a6cc9d3212b04cd513a6f8927d68bc74c3004b1d367693474c7f7491d30aa93874c21f4a1d30bbb3074c5eec81d309cb3fb4c2f2cbed30aab37b4d39249ed308eb3bb4c3cc4aed30ec1058c59da6129a476985969eda614765b6987659ada619564b69840d9cda610f653698ffe98da679124369865483ae2fad31fc52eb4c2534dad317a526b4c2a6cead3099b2ab4c3b2ccad317cb22b4c28ecf2d31fbb2cb4c21f4d2d31fbd24b4c7f74e2d30b2d28b4c5db4c2d308bd20b4c35d4fcd322bd0597579a687926e698ff7939a61db276698bfc999a2acd308bd1588599a61002466985b89e9a62ee25a698fe29a9a6129a4a6987619c9a63eea5269b944989a615ea426985fa9f1a62fea5c698ffa9b1a6126e4c6985f79d1a6101254698484991a612464469906e9e1a61bbe5869b6149a1a6191e4869b4949c1a615ee50699858981a6117a406998559fea6114a5fa9a5949bea610fa4fa98fee9dea6165a57a9851d99ea61c7647a9859d9eea61d965ba984e59aea610564ba986959cea63ed653a9840d98ea6173643a98bad9f6a610f65da984559b6a615b64da98fe59d6a6f55255a984a7996a6170a45a9b6549e6a6718a59a986a59a6a62e9649a98fa59c6a61e2651a98749986a62f2641a986a99faa615265ea987699baa61ae24ea984b89daa61c6256a9861899aa6110246a9855882fc2f5530c012d54c5d44d55372a92554c3204550972a9860094aa6128262a9865490aa616327ca98ffe972a61d820bb8b654c300499530b713a54c5d44a9536b293254c320489530d413c54c2544b15325cd3454c38d4915330253854c2794a15377293054c3a4c81530ad33f94c25ccbe530a253794c2b149e5360a119715dca62ea657298bb999ca61496472986b89eca6162a5b298fda8210ad6531751154252ca61802732984a694ca62ea2632986dd90ca617767d299608974a61d966d2984e5934a619027529851d954a6165665298fad914a61b2279298596964a63fba0ad4b494c32749253258d3894cde34a2530e933094c394c82530f333f14c2accbc5309733714c5d2c9c5338c53b14c2dc4ac530ac33314cf3348c531f833d14c210cb4532ec53514c209494530ac53914c3b14a4530bf13114ce96484530a233e14c2244b853095915765b0a63f8a4c2984a69d0a6187a54299e4a990a61b76442985dd9e0a63f76582987659a0a6139648298be59c0a61e5650298575980a619b64029851d9ff2617d65fc98fad9bf2610764fc98faa9df26109a57c9845299f26113247c995889ef2610b25bc9845e9af261ada0b2ca5e4d7724e793179f29e4c317cc7930a2f21e4dca24fb9309753c4057726107e6dc9876c937262ff275c9841b9572613de65c9b56491726115e5ec8bce4c28ecb3930b3b34e4c3b2c9393082b38e4c7daca3930a5b30e4c7f2c4b7941c986dd9fb26cb1217baaf64c24fcdd930c3f2764cdd5ced9328452b64c9d74cd9332052364c8304f5932cd52d64c5fa44bad6ac9a12492b26c19272c9aa6494b26859262c9849f97d22859317713e64c3b0cb9930bf53664c5fd499930af73a64d3d24109954c98bb8993261d8644c986429e326150a58c987429a3261a4648c995729c3261cee50c984ba9ed22c1931fcf2064c2fbcfe930c1f2fa4de204de930975214453d26107677498be595d263f7667499e4a91d26791a0c8ebda4c2004b6930b7135a4d422496930d7139a4c25c4a693083131a4c24c486930a313ea4c34c4ba93))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4d8523c2d2f24f70b50f92dc2d93e4d70b0d7125c2c25c4e70b0de929c2c34c4c70b43f921c2c293cfb0b39392ec2c7fe4db0b1fb904e7536161d7a758590c0956161d2a6585851d9161612767985876596616179669858bad9261616b67185862a9461619aa618586889061610027e85a87c97a16c9f26e8586f493a161ae2768584b895a1612626685869091a1610d24f30bd42d101418015a858bba9aa161d864a85b1829ca16187a52858fee98a16107a428584d19f2163ec65c85a4429b216b10a4c8594229d2163f7a54859bab992161b76448587659e216147651f8ac42c3574d10b3793047b52216879270858687942168e0a608594409021614767f05849d97c161d966f0585e593c1613b677058bd595c16500e6705867a8da028e0b0ac33d82c2ddcb60b32ad3582cde34960b176d3982c3a4ca60b34ed175c58c161802430584a69f4161d865d058bde9b4161b764d0585dd9d4162f7655058fdd994161d96450584e59e416179659058be59a4161596490586d59c41614d651058fcd984161ab64105851d9f8161cf65e0585fd9b8162f364e058fad9d81611d65605872d998161076460594039e81618aa5a0599809a816ebf24a05a1e49c81651025205a87c98816c9f2420585bb9f0161bd25c05bffc9b016655a4c0585769d016d00a540584d1990161c1a44058faa9e01615aa58058be083b92d00b17712402c7f14e00b0ec32802c388cc00b58912002ced84b3c17ff98bb897fe63f8a6ff984a693fe61d8677f98fd695fe63eaa67f9870691fe6121a7bf984c696fe613466bf9864492fe6178a73f98ff194fe61c0663f99c9c90fe610027df986b8977e612e26df98498937e61a420880bafcc7f14abf30ec332fcc86048bf34bc93cfcc2494b3f351f934fcc239493f37ef938fccaa1c134551f984a6987e6165a41f9b8c490a22fdf30c012f7cc2534ddf30dcd277cc2394edf3304d2b7cd4624cdf37e21237cc7f8cf5f325db2d7cc2a0cd5f30ac1257cc29e4e5f30941297cc2284169162f98be990be618667cf98789973e61b266cf98485933e61a9674f98725953e6718a5978b27cc5f4c89f30c333c7cc3c4cb1f30d93347cc242c91f30d4b387cc392caef150f986a9983e611a640f987899fde62f265f7984859bde61a964f7984a595de2eef30c3d2c9c55de6718a7b30b3bcc25348ef30a5b3dbcc396cb6f30ecb35bcc2f2c96f30a3b39bcc5eeca6f3087d31bcc7f7486f3083d3ebcd776416595d7985129b5e61ce64d7984b99d5e61e2655798749995e61216457986a59e5e61496597984219a5e6472e1f82a4bccd7e418717179a0dc945e66f1a617992c6905e62fa67e798749979e61e266e798729939e61e66767984b9959e61b1666798ba5919e612167a798726969e615866a79b4dc929e6139a7279b63c949e614d262798412909e63f0a7c79b5dc971e6127a0a22b63cc200498f341b93a3ccde34a8f3258d323cc5f4c88f30e933c3cc3c4cb0f30e53343cc3ccc90f30973383cc362ca0f3174b303cda6e480f30b133fdcce314bf73088137dcc28949f7317913bdcc2b14812157b9847088372cf73080123dcc5d84f7730961044056ee6187a4908b5dcc200497730b1339dcc22cca7732e25044058ee6100243b985b89f6e674b25db985f89b6e62f224db984489d6e6110255b9851487e62cb730945042c516e61e6a79b99116966e616ea6b70b4dcc2dc493730ac338dcc2ffca3731fff2f5c586e65b0a0ec2a0dcdd2e4fd730a2905f457ae614526eb9878893ae63ea276b9842895ae617e266b98bc291ae63f327ab984cc96ae62fba6ab98bd192ae612b20a24b95cc252417e152b98718835c2c5730bff215cc5f4cf9730c8b2e5cc3ba4d9730de9265cc38a4153974b98400952e6589a64b986f4912e6111678b9863493f62b1730c01345cc5dc49173094d385cc3b0ca1731751305cde8848173087d3f9cc268cbe730dbb379cc2eec9e730ecb3b9cc272cae730d5b339cc28ec8e730b2b3d9cc3cecb6730c55359cc2cb49673304d399cdb124a67308e5319cc212486730a633e9cc3644ba730bc105b65b4e62ef64d39847d9d4e61d96553985e5994e61b764539849d9e4e643020bbcac9cc7f14d2730e45249cc26441cb17139851d944e6127661398765904e617967e3986f5978e61dd62aacb71cc39349c730ad33b1cc8834ac735a51331cc3a4c8c7309ad19065e8e611025a3985619a8e617fe4a3986349c8e6557252398bc8988e6158a42398fa89f0e619b25c3985ac9b0e615324c39859e9d0e611c60a24aa1cc35c4c8730971221cc2004f0730b712c1cc3934d0730931241cc28c4e07325cd281cc2fc4c07309cd201ccbfb4ffb30ab12fecc38a4dfb327cd05f453f667a8a0880bbecc334cafb30ad333ecc3c4c8fb30e933decc5f4cb7b30b0b35eccbfb458994bd98fe29cf661b0a53d9879298f66114a3dd6a1eccbfb41bd17dd9861e884d2bbb30ec336ecc296c9bb30e5b3aecc3b2cabb30bcb32ecc5dec8bb317bb1c3c5e7663ec20b06acecc7d841ded69d984ba9276611ea71d986cb947661bf261d9a844831c283b326eb06ef5fb66117a5ed98fde9bb661b764ed987659db661e5656d9866d8ac42cdb3094d236cc5d44f5b30c612d6cc2384d5b30a2f256cd8964e5b31f69296cc7f94c5b30d19216cc7dacf9b308eb2e6cc3b2cd9b30bcb266cc28ace9b30f2b2a6cc3aacc9b30e1b226cc5eecf1b31fbd2c6cc22f4d1b309ed246cc2d44e1b30979286cc5ec410c160d984009036616e27f598ba897d66c4b26f59871093d663ed277598ff295d661a3267598fb591d6611d67b59876596d6617966b59851592d661e567359875594d663fb663598bdd90d663f1a7d598fde9756612ea6d59847a935661c7a7559845e955661cfe655986ef9156616a279598bfc965661ac2695985289256610c27159844094566196261598bd89056616267e5984499796615266e598bdc939661e2676598649959661d26665986a99196617a67a5986599696615a6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4195a34a9fa561d965e9586d59ba563f364e95866d9da561912569585e299a5670c223d8a34ac7f14f52b094d2d4ac32ecd52b0dbb254ac2d74e52b0a2d294acfab4c52b0edb214ac81c4f92b17cb2e4ac2f14d92b1ffb16d6532562ee2749586d5952563f366495866d91256191278959f569eba2b12b1fc5344ac5f64912b7ce5384ad0254a12b082f304ac7fbce6c940958bb89fc563f8a5f1587619bc568a2a4f1585fa9dc562fea57158ffa99c561d46471585639ec56182e5b15849b9ac5612124b1598589cc56117a5315a68a98c56154a431598559f456109a5d1594409b456695a0bdaa68ad6fa4ea2b0c5d2a8aca204ca2b0ebd27b251456a3ca7915841b9d052b22b0801348ac2dc4922b17f9388ad8914a22b50f9308ac25c4822b0d713f0ac24c4bc2b0a31370ac22049c2b0bf13b0ac2484ac2b39d9330ac33f4b4a14615b2dc87f12f42b0dbb2d0ac7eecd42b0ecb250ac5f2ce42b0dab290ac20ec982962158bb890856121a7c15872a9705619126c15b12485ef2982b280704265d056115e54158fe29905689e24415862e9e05651025815851d9a0561276481587659c05617965015869598056173640158bad9ff9617b65fe5843d9bf961df64fe58bd59df9611f657e5adf299f966a4247e593cc9ef962e9233a0adf2c3004d7cb1fc525f2c3b0ce7cb175129f2c3af4c7cb0cbd21f2c268cfbcb0e0d2ef2dea14dbcb083526f2c2134ebcb3b612af2c2294cbcb280722f2c5d8cf3cb0e812cf2c3b94d3cb0ed524f2c3644e3cb3071389c54796180261e58bb8907961d867ee58fc097b961e126ee5850493b9689e276e593fb95b96173a66e596e091b9651027ae5875e96b9614766ae5849d92b961d9672e585e594b962eb662e5847d90b9642827e64be72c5dc4b9cb0ec33672d2d9499cb73653a72c2fd4a9cb17f53272c7fd489cb0ac73c72c305cb1cb09373472c7fbc91cb0ddf3872c8374a1cb09d93072c323c81cb0c3d3fb2d1d94becb0c5d37b2ca2049ecb0a3b3bb2c3b2caecb0b9b33b2c5d6cf50947658fe29ed96d3d25b65843e9ad96154a2720a5b2ca2f4165d7365a27894d96143a6365840090d9616e27d658bfc97596c48a6d65a87c9359612e2756586b89559612626565851891596110279658590965961562696585f89259619a67165ad28945961e2661658fda905961ae60b14bf32c3004bccb17713732c30449ccb0911056a5d9963f8a56658bec9999651024665849d9e99617965a65847d9a9962ff25a44a532c7f14e4cb0ec32932c23dcc4cb17d92132cc814f8cb28452e32d9de4d8cb37572632da7a4e8cb72892a32c5de4c8cb09252232c3854f0cb32b12c32c3b64d0cb71892432de884e0cb53a52832c3b2cc0cb0dbb2032c21f4ff4b1fbd2fd2c7f74df4b083d27d2d47e4ef4b09a32bd2c38eccf4b0de323d2d7c44f74b09cb2dd2df884d74b0d5525d2c39ace74b085b12ed54e962ee263a586d590e9614d67da58fcd976961ab66da5851d9369618aa75a5a8fc95696d89265a5847291696121a79a584c6997c2b34b1fc534d2c2534934b7a8938d2df914a34b532530d2c5dec834b1f7b3f52c2becbd4b0ecb3752c272c9d4b082b3b52c2f6cad4b09bb3352c21ac8d4b28073d52cff94b54b25b53552c3134954b0a8d3952d6294a54b0c3d3152c7f74854b08373e52c2cb4b94b176d3652df494994b6bc53a52ca204a94b59453252c8604894b09d93c52c86f416ed58a58fe29a296129a48a5bf929c296145a50a58fcb982962fb240a5855e85ef2fe4b5b252f92c36f4de4b17bd2792c2874ee4b21812b92daf14ce4b28812392c2b64f64b7e2505bb56c96157a6b258fe292c96129a732586769f492a64b1fc53192c3b64864b6d253e92de204ba4b17d9047b5b4961d864d25850e9d496e78a5525861e99496107a452584de9e4961d7a5925aca29a49613464925aa129c4964b2a512585e59849612564125847597892fc4b0d7522a2578969e8a6e25860093896129a762586e4958961792662584c0918962f027a258516968963f2e6a259020928961aba72258400948963f8a62258ba8908961bc27c258bfc970963eea6c25850c93096180a7425840295312a84b1fc53212ca01c884b17493c12c36acb04b0bab3412c3b2c904b09cb3812c2f6ca04b08ab3012c2b6c804b6fc53fe2c2234bf8b32910fc65bf16129a4fc5b5e29df168f8a57c5851699f16af722040a3e2c8604f78b28812de2de51416ed6bc58fbb92f162fae2880b9e2c3004a78b1fc531e2c2534878b17513ee2d3d14bb8b0dc936e2c2f249b8b09813ae2c5e04ab8b0a2d32e2c7e5c8b8b20413ce2c5f64b38b0d5d34e2dbd14938b17f938e2d3b14a38b0aa530e2ca01c838b0dab3f62c3b2cbd8b0e2b3762c7dac66414ec584009db163f8a56c58ba899b164b2a46c592da9eb1617965ac58bed9ab1612564ac584759cb16139652c585f598b161bc242c58fba9f31614325cc587929b316180a4cc584029d316928a54c5852b9931612ae44c585c29e3163e8a58c5aebc9a316718a48c586a59c3162e9650c58789983161d2640c586a99fd1615265f45a95c8f272de8b57b90beb53d16510208f6bba2c2004ae8b0bff33a2d75e48e8b38c53da2c204cb68b0d4b35a2c2d2c968b174b39a2c3c4ca68b0c9331a2c3a4c868b0c533ea2c32ccba8b178b36a2c2a4c9a8b1f513aa2c2cf4aa8b0f1132a2cd89419b145459655886f2f28b57b90fbb565163f6e6945862b8a202928b0c0138a2c2534a28b0dc930a2c5f24828b0859062b5f9161b765e459ab388202dc8b175b2722c7d6cec8b0ecb2b22c272ccc8b0dab2322c5f6cf48b280719805691613de4444b522d43e4948b64f93922c37a4a48b43f93122c2c4c848b0a933e22c2e4cb88b0f133622c3a4c988b17933a22c212ca88b174b3222c222caef14445876c9e116b50a58458bba9a1161b3e4845b3449c116af0a50458fe298116a1f24045847b9fe161aba5f85a7649be16180a4f8586b89de161a620a4eabc2c7f14cf0b) (ReplayFast.packedGroup 6 0x488d85d59c23610d6508d84e5982361056408d8bfd9fc3615f65f0d96d68268ade1b0bdb2786c36ecbaa9770d857595c3613d6670d876591c362f967b0d85ed96c361b766b0d8fd59ad52961b0c8d3efa5cc36c61a530d841b8c9b2c61b1fc52186d44341d857d0d85f097436180e6d0d8693934361e0e750d84ae991d2aa1b09273286c365cc8e9450d8fe29e4361d86590db1069a4363fee490d8fcb9c43664da510d851d984361c76410d849d9f836f5125e0d87659b83613964e0d85e59d8361486560d86dd998362ff6460d847d9e8362f7a5a0d841e9a83613464a0d84469c83665e2520d85e287f8ac41b094d2106c2574f81b0b9d2e06c3174d81b17b72606c2cb4e81b7fb5312a550362e8e640d86f3991d2881b0e4d3c06c2ab4b01b08ad368c5a0361306480da5da9c036191a500d844698036b8ea400da8ba9ffd6a7ea5ff5a3fa9bfd6143a4ff5864e9dfd6ab6a57f5855399fd6160e20c4a3fac2384f7eb0de72dfac5d1c97e96bf5873685d8a97eb647539fadfd548de953f5876198fd6197643f5bc3a82aeafbeb17712efac7f14dbeb094d26fac30f4ebeb17bd2afac36eccbeb0bbb22fadf914f3eb0ecb2cfac272cd3eb0b8d24fac2634e3eb0dab28fac31acc3eb0beb20fac5e6cfdeb1f5b2f7ac3224ddeb7779277ac2644edeb0e452b7ac21b4cdeb3eb115b851bd61d867af5a67a96bd613466af58bbd92bd615f672f5876594bd6105662f584ed90bd617b67cf58435973d6500e6cf5867a896d299eb0c013a7ac2dc4a9eb1771327ac253489eb083d3c7ac3834b1eb17bd347ac36ec91eb0bbb387ac7eeca1eb7e45307ac3b2c81eb09cb3fbac5f2cbeeb0b8d37bac2b2c9eeb0dab3bbac28ecaeeb0c6b33bac5e6c8eeb1f5b3dbac27ecb6eb083b35bac322496eb274339bac2a24a6eb681931baccdc486eb09413ebac2cb4baeb2b7136bac38849aeb176d3abac3444aaeb0ed932bac23dc8aeb0bf93cbac82e4b2eb6e3934bac3a4c92eb0bf138bac394c6e0951758600985d62ee2417587619f9d617c25e7585089b9d612224e7586039d9d6c8ea5675b93a999d6139646758fad9e9d63ef65a7584d19a9d6107a4a7587069f992e4eb094d293ac216cc4eb0adb213ad0684f8eb0eed049a571d688ea6c7585f0931d6180e7475b23a951d6173a7554b23acb75ce51144758470981d2f0eb0ecb2c3ac2f2cd0eb177b243ac5eece0eb09a3283ac20f42f796075be2a901d6f76a7fb5944097ed614766fb5849d93ed6f51277b5876595ed6179667b58bad91ed611f63520bddac7ef4b76b17bb35dacc614fc894bb5a2da9ced63f7a53b586dd98ed62f7643b587659f6d617965db5866d9b6d61bb64db593209d6d619ea7e44aadac2a9ccb6b0b0721e4516d63f8a79b584a6966d61d8669b5850e926d69aaa71b5842a946d698aa61b5a5aa906d69eaa7eb5bfaa97ad6996a6eb5876593ad617b676b586dd95ad62f7a66b58fee91ad61caa7ab585ae96ad6109a6ab5857692ad6164a72b5940394ad6175662b5843590ad613967cb58415972d62ff66cb5857d8be62996b08013a5ac2b0ca96b0ec3325ac3cac896b0dab3c5ac2bacb16b17eb345ac336c916b177b385ac2feca16b2807305ac268c816b1f633f9ada4d4be6b1761379ac25849e6b0ce13b9ac2a9cae6b0b07339ac22048e6b0b133d9ac2a4cb66b0b93359ac3c4c966b0e93399ac5e4ca66b084b319ac5d2c866b088b3e9ace314ba6b0a23369ac815c9a6b1fc53a9ac33e4aa6b0c77329ac37148a6b1fe33c9ac380cb26b1f7d06c15a4d6180249358bb89c4d63f8a513584a6984d693aa41358bb69f8d61b9a5e3587769b8d615da4e35987c9d8d6166a563591ec998d61872463585c89e8d62e8a5a3587129a8d6124a4a3585e29c8d6c42a52358644988d66ce24235bd0a9f0d6109a5c3585449b0d61c424c3586409d0d62f7a54358bed990d63fb64435861e9e0d61396583585e59a0d61db2483586b59c0d61b525035bcea980d6bfaa403585839ff56d3aa0e86afeadef54dfab1fb727eac31dcefab0cf92beacabd4cfab087723eac2e14ee897bd5840096f563ffe6bd585fc92f56417273d595b694f561d2663d585f490f5610a67dd587299775612e66dd58ba5937563ea275d59c6295756168265d58648917561d320a24bceac2a9cb3ab1fa734eac2fe4903149d58fe29c756129a51d585ae987563fba41d584369fb562f7a5ed585dd9bb56f42a4ed584e59db5612aa56d5b10a99b5617d646d585e29eb563fc65ad587019ab56a9aa4ad5b1b29cb56154e52d586ec98b5617f242d5b27c9f35658725cd5844c9b35618b24cd585349d356c1aa09a6aa6ac2c1cc9ab0dd9226ac2fe4f1ab64f92c6acb0e4d1ab0899246ac3164e1ab0a69286ac221cc1ab34ed206ac8aac79717f5584a697d562f9a6f55851682d729eab0cbb3baac2aecaeab0ecb33aac2f2c8eab0dab3daac7f6cb6ab17bb35aaca01cbaa94b55b1aa9cd561d965355beaa9b152c6ab0a3b21aaca204faab08e13e2a57556109a6d55872a85ef29aab08e132aa5d556180255558fc08b702caab0c0122aac5dc4f2ab7a552caac7e04d2ab0be124aac301ce2ab0a0928aac9904c2ab30b120aac336cfcab0f072f2ac3b2cdcab0dd9272ac2fe4ecab0dbb2b2ac5ef4ccab0c3d232ada4a4190d7a5584a696956c8aa6a5585ce9295618ba7255be2a94956165a6255851d909561d966c54be2ac381cb8ab0f2725ca5b1568fca1fc4a62ac20f4e8ab0e0d2a2ade8542f796455876191156b72a7855b02a961562f7a685586dd92156f42a70558765941561c1a2158b02ac3b0c80ab1fdd3fcac20f4bf2b09a337cac5dec9f2b1f7b3bcac3b2caf2b09cb33cac32ec8f2b0adb3dcacfab416b95b9587619ae561c465394a5cac2ba4e72b58952cd254e56eb2a63958fee90e562f7a7d9586dd97656f42a6d95876593656121a4c94bacad1a54ab2b519532cac3b2c8b2b3b613ccac336cb32b1fdb34cacfab4932b0bcb38cac2aec16b951958bb8986563f8a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x731d8be994c761e66631d855990c761b167d1d8789974762eb26d1d8bee934761626751d84859547653da0d98b28ec20048a3b0b713c8ed0474b23b09d1348ec3744923b0af1388ec365ca23b0bf9308ed42241ce1411d841f9f876d05a5e1db1b29b8761b1e4e1d86fc9d87616e2561d85619987617fe461d8fff9e876efb25a1da0dc9a87617e24a1d8be99c8763fa6521d8419988762f0a421d87899f07619265c1d87499b07616264c1d86a59d07613a6541d8599990761316441d84b99e0765f8a581db1dc9a076144a481d8bd185f72e03b0c01280ec5dc4c03b1fc5200eddde4ffdb0c592ff6c2164dfdb0e9127f6c3224efdb0e252bf6c2504cfdb0c8d23f6c3944f7db084d2df6c2d24d7db095525f6c5e841c6973ed840094fb61c9a63ed856190fb61d9a7ded853e977b61cfa6ded8be1937b63f8675ed8413957b6192e65ed84ff917b617f279ed8bc1967b6109669ed8625927b6149671ed8725947b61e2661ed8649907b61d267eed86c997bb616266eed866993bb6166676ed84c595bb61ca666ed84b991bb618667aed85f496bb61bd26aed843492bb618d272ed86e794bb6110262edb4dc90bb612527ced84c7973b6b7720b4eb676dd9b499db08e110205d3b6129a54ed86d1993b6107a44ed87069e3b6b89a58edb0369a3b6143a48eda9669c3b6500e50edb596983b6dc9a40ed84269fdb617b65f6d8bed9bdb61d964f6d84e59ddb615d6576d851d99db617d6476d8fad9edb613f65b6d844c9adb6165a4b6d94409cdb63f5a536d843698db666e2436dbf449f5b61daa5d6da30a9b5b61b0a4d6d86889d5b61db2556da456995b6acda456dbcec9e5b6b3b2596d9fb39a5b66916496dbb369c5b62f2e516d867b985b6154e416d8ffb9f9b610ee5e6d90209b9b6cf724e6d84fc98912ecdb0ce1186d559b61002666d8726919b6b8da7a6da3d6969b619926a6d8564929b61d92726d8bcb949b610ae626d84cc909b613d27c6d94ca82ccab8db0e4d3636c2b0c98db1f5d3a36c2b74a8db0a8f3236c3bdc88db08ff3c36c353cb0db17993436c30a490db0bf93836c2ccca0db299505f4581b6129a406db0dc9feb6df1a5fad86dd9beb6f42a4fad87659deb6106a57ad851d99eb6d8920b2ca3d6c2dc4f75b094d2dd6c2874d75b52cd25d6ca01ce75b6b2d29d6db934c75b084d21d6c2f6cfb5b17db2ed6c3b2cdb5b09cb26d6c2baceb5b0a3b2ad6c2faccb5b09fb22d6c2264f35b0b2d2cd6ca204d35b086d24d6ccdc4e35b7e8928d6d1854c35b0d8520d6c3b64fd5b48ad2f56d2ab4dd5b68ad2756c33c4ed5b0af12b56c7d9ccd5b0d972356c2a9cf55b09a72d56c2e9cd55b0bf93fc652ab6100272ad872694ab610ca62ad863290ab612ee7cad8707972b6153e6cad85b7932b6109e74ad858a952b6185264ad85fc912b63ee678ad85f4962b62f260a32b456c5d1cda5948ad87269c2b6158650ad853e982b61cfa40ad84be9fcb613fe5f2d85fb9bcb6169e4f2d84c79dcb617f2572d861499cb61c72472d8bc19ecb62f665b2d86498312ad65b21812596c3a54e65b0a3b2996c3b2cc65b175b2196c2f6cfa5b1f552e96c20d410996d2d8bb8934b63f8a752d84a6954b62ea2652db726914b61db2792d8426964b617b6692d8bed924b61d96712d84e5944b615d6612d851d904b616567e2d85f5978b63eb66e2d84fd938b61132762d8596958b65102662d8796918b63f5a7a2d8436968b666e26a2dbf44928b61daa722da30a948b61b0a622d86a2908b61a227c2d86c8970b619126c2d86a0930b61c92742da3e6950b6f05a642d867b910b69b9a2040bc16dc0b4b05b4dcd3416c343c905b337d06af5c0b617fe502d8fff980b6111e402d853f9ff361c9e5fcd86149bf3617f24fcd9bc69df361d2657cd879999f361b1621aca3e6c2dc4f79b0ac32de6c2214d79b0a7725e6c303ce79b0df929e6c25bcc79b178f21e6c30a4fb9b378d2ee6c2664db9b0e93079953736f19a75cda2e69573615f265cd85fc87d3a8b9b0bff3ce6c7ffcb39b46cd34e6c363c939b77d938e6dd2e4a39b17d330e6c7f4c839b08333f66c3c4cbd9b0c933766c3a4c9d9b0b133b66c2cccad9b098b3366c5f74c77146cdb63c9eb36101e5acdb17c9ab361bd24acd85349cb3618d2388aa966c2534c59b0dab2166c5eacf99b0ecb2e66c2f2cd99b175b2666c24ece99b0b2d2a66c7eb4c99b35f12266c20d43ea978cd8bb8963363f8a68cd84a6923362ea270cd940394336dc9a60cd84269033617b67f4d8bed97d361d966f4d84e593d3614d6774d857595d361476674d859591d3617d67b4d8fad96d3613f66b4d844c92d36165a734d944094d36fd12634d8fd690d3610da7d4d99b89753674726d4d8ffb9353610ee754d876a955368c2a654d8712915361a8a794d861a9653613f2694d86c892536b28a714d8644945361a82614d87249053616927e4d865897936c1420970b726c5dc49c9b1fc53b26c2534ac9b0c8d3326c20d48c9b0c893d26c3514b49b4a4d3526d3d9416594a4d84a69c9363f5a524d99b8989363eaa424d86fd9f1362f9608daae26c2534d89b177b2626c23ece89b0afb2a26de884c89b0ecb2226c2f2cf09b082b2c26c2f6cd09b0efb2426c24ece09b086b2826c2cb4c09b28072026c9d0c66e17f8d861497e36c5f20be8b7c6c25349f1b61b93bc6cdd5caf1b2b9333c6c36ec8f1b0bbb3dc6de854b71b0ecb35c6c272c971b0c8d39c6c20d4a71b179b31c6c7d6c871b09fb3ec6ce414bb1b6bf53d425b63611f64d8dbd109d6361796558d849d8c9b2cb1b0ec322c6c28ecf31b093b2cc6dea24d31b0ecb24c6c2f2ce31b094328c6c2f6cc31b0efb20c6c5eacfd1b08fb2f46ca01cdd1b09a32746c3834ed1b27430bb155a361802668d8bb891a36d01a7a8da64696a363f026a8d85f092a361422728d848894a36180e628d869390a36c8ea7c8d9936972361c766c8d84e59c9d2991b540d3a46dcc34117d548d8fe2992361d86448d86dd9e236de1a588d85929a236500e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4103b5708268afc0708012f01c7f14dc070e4d2701c2194ec070e652b01c25dccc070a9f2301d280cf4070d5d2d01d3b24d4070c053da85280ec8ea7203bfda9480ec4aa2880b101c2ba484070eef3e01d300cb807174728015b00ead1a0e46a601c2004e8070b712a01c2744c8070dd12201c33c4f0070af12c01c385cd0070c972401da764e007568d0fb35400ed7fa6003850e9000e6eae7ffdb7fe97ff61c7e73fcb7fed9ff49ffb64753bfec23fcaffb0c9d042f59ff61c2a47fd841f9eff61c7e5bfd86fc94a22d7fb0e3f25fed0ff4e7fb08f529fed91d4c7fb630d193650ff6fcfa7dfd841f977f68dfa6dfd870a937f6b3fa75fd86fc957f61e5e65fd859f917f61e1e79fd9e46822fab3fb0c3d34fec5ef493fb6d3938fec36eca3fb0bbb30fede85483fb0ecb3f7ec272cbdfb0b8d377ec36ac9dfb0c6b3b7ec35acadfb0beb337ec27ec9fb946fdb23a9ebf61bf25afdb97e9abf6187a4afda58695152e5fb0801297ec2dc4c5fb0e4d217ec2b0cf9fb0bff2e7ededf4d9fb0d05267ec2c14e9fb08852a7ec21bcc9fb08f1227ec2f0cf1fb0c0f2c7ed06e4d1fb4fbd247ed4974e1fb17d3287ec3534c1fb0e29207ec3a4cfefb0f132fbec3cccdefb1f8b27bec2c4ceefb09992bbec2cf4cefb0f1123becfd4cd7717b7d840096df61c9a6b7d856192df6837a737d853e94df61cfa637d8ba690df6119a7d7d84ff975f6131e6d7d8bc1935f6a4ba757d8425955f61d26657d8789915f61ca6797d8569965f61e66697d8559925f612e6717d86c5945f63f16617d8589905f6d3727a38bf3ec7f14bcfb094d373ec3b0c9cfb0e0d3b3ec2634acfb178d333ed67748cfb0e493d3ede4f4b4fb083f353ed7af494fb6475393ed9154a4fb770d313ec395484fb6f0d3e3ec2264b8fb17bd363ec3b2c98fb0bbb3a3ec7eeca8fb0dab323ec5dec88fb09cb3c3ec5f2cb0fb09a3343ec2fac90fb099b383ec2f14a0fb23d9303ec2bb480fb32ad3fdec3cb4bf7b73ed37dec37e49f7b0b713bdec2b0caf7b0bff33dec7ffc8f7b41bd3ddec3414b77b0b0535dec2214977b1f7139dec270ca77b0c0f31ded4974877b41b93edec3a4cbb7b17d336dec3ccc9b7b0ab33adec362cab7b0f1332dec5f748b7b0b133cdec242cb37b179934dec3664937b0f1138deca7b4a37b2c0130dec5e4416b141bdab469faf6ad120d5eaf5ec3b0cdd7b0e15275ed9cf4ed7b1fbd2b5ec37e4cd7b0dbb235ec2eecf57b453d2d5ec3b2cd57b09cb255edd3a4e57b7a21295ec36acc57b0aeb215ec28ecf97b0e7b2e5ec2facd97b09a3265ec2264e97b75e12a5ec2dc4c97b1fc5225ec2534f17b0ac32c5ec37e4d17b453d245ec2cb4e17b0a83285ec3cb4c17b73ed205ed8cf4fe7b0d052f9ec3c14de7b096f279ec9accee7b5be92b9ec7fe42f1d673d90c091cf6192a7b3d851d96cf61c766b3d876592cf61396733db78694cf615b60a34b19ec2534867b1fbd3e9ec36ecba7b0ecb369ec28ec9a7b0b2d3a9ec3cb4aa7b08bf329edc5e41e1d453d86ce94a22f27b0c012c9ec7f14d27b094d249ec3b0ce27b1751289ec30f4c27b17bd209ec36ecfc7b0bbb2f1ec5eecdc7b1fbb271ec3b2cec7b09cb2b1ec2f2ccc7b17cb231ec2b2cf47b0dab2d1ec29acd47b0aeb251ec336ce47b0a3b291ec5decc47b0beb211ec24acf87b0e5b2e1ec20ecd87b0899261ec268ce87b701d2a1ec2f14c87b23d9221edbf74f07b43c92c1ed80f4d07b0b2d241edafc4e07b09c1281ec9ac413c1603d8600900f6129a7fdd84d497f761ada67e8b7eece6c412994fdd8bb89df763f8a57dd84a699f761d8647ddbd0a9ef76191a5bdd84469af7619124bdd84d19cf76eef253dd872298f76132243dd8bb19f77612da5ddd9f5896062dbbb65dd26eed5774ebbb0e93292e5577694ba0b70b2eed49748bbb0ac53ceec2144490559dd8bb89a776121a49dd84c69c776c42a51dd86449877665e241dd90389fb76146a5edd97fd9bb76192a6454a76ec3b0cedbb0e3d2b6ec32f4cdbb08bd236ed8b74f5bb6d8d2d6ec268cd5bb083d256ec3834e5bb606d296ed963464d962dd85b890b762ee27cdd872697376129a6cdd8561933761d8674ddba7695376134664dd8bbd913763ef678dd847d9637619f668dd857d92376f44270dd876594376139660dd85e5903762f967f5d841597d76143a6f5d875e93d761bd6775d854d95d762eb6675d85ed91d761cd67b5d856d96d761b966b5d849d92d7613d6735d843594d764302635d859690d7651027d5d844c97576500e6d5d8796935763f5a755d843695576d9da655db80e915761db2795dbe9696576121a695d8644925761c92715da62e94576199a615d8566905763eba7e5d856e9797610466e5d861193976138e765d870b95976151e665d877b9197611fe7a5d85fc96976a4ba6a5d87499297615a6725d948e9f172a4bb0801312ec2a4c84bb083335985f17616e25c5d85699b1761e663134a62ed8174e8bb17972a2ec25dcc8bb0cf7222ec2fdcf0bb0a772c2ec2a9cd0bb0b07242ec7fdce0bb2041282ed6454b289605d8400901761c9a7f9dbf4e97e76833a6f9d843293e7618ca779d8fc395e7612ce679d85e791e761bde7b9d858f96e761c026b9d848092e761c1e739d854f94e7616de639d858a90e7617f27d9d86b9976762ee66d9d8fb9936761e26759d8749956762f26659d86a5916765802799d84b9966761466699d9c62926762f0a719d86f49467674b2619d86ac82892833b73ed2a4e5fa7610025e9d85b89ba761c9a4e9d86649da761592569d876499a76140e469d85939ea761aae5a9d861b9aa7610ae4a9d84f49ca762fa6529d8fe998a761e26429d86499f27619a65c9d85999b27617e24c9d84489d2762f0a0998aa4edc274c93b0927224ec221cf13b0bf92c4ecd234d13b0e93244ec394c7df1709d85b8942761586609d85ff902763ffe7f1db28e97c761a0a6f1d858293c76110a771d843395c761386671d860791c761bf27b1d84b796c766f1a6b1da0dc92c761d26) (ReplayFast.packedGroup 6 0x681384659204e15a670138ba59404e1b666013843e9004e792a7fe39c6297f8e17ba6fe3850793f8e170a77e38bba8a05aafc7177133f1c7f148fc7094d3df1c3b0cb7c70bf535f1c24dc97c71fef39f1c36fca7c70c7f31f1c2bdc87c70a4d3ef1c5f64bbc70d5d36f1c7f6c9bc729e13af1cc2acabc70bcb32f1c37b48bc70e5b05ca5e78e129a59e3bc319a78efdc649e3870f9c78e193e51e386169878e4eae41e3bd4488102fdc717712f71c7f14ddc7094d2771c3b0cedc77b632b71d298ccdc70d2d2371c31f4f5c70c272d71c7efcd5c7082d2571c2c8ce5c717f72971c5f64c5c70d5d2171cd514f9c72e452e71c3b2cd9c70acb2671c36ace9c77f632a71c96f4c9c775892271c8f74f1c70e5b2c71c3134d1c70a4d2471c2f2ce1c7090d2871c3a6cc1c70c892071c35242f497f638fe297d8e2ef26f63870293d8e180a776386ff95d8e2e9e6763877e91d8e2eea2496bdb1c7f14b6c7094d35b1c3b0c96c70e2d39b1c3b74a6c70ddd31b1c2f3486c709f73eb1c5f64bac70d5d36b1d3f0c9ac735453ab1cb914aac70bbb32b1c5eec8ac71fbb3cb1d0724b2c70ecb34b1c272c92c70bcb38b1c5f2ca2c70f2530b1c301482c70acb3f31c35acbcc70beb3731c396c9cc7083b3b31ceb74acc717953331c29348cc709193d31c3394b4c70b553531c29642f514a638fe29c98e129a5263b8319898ef512426392ca9f18e194a5c6385e59b18e1b964c63872d9d18ef746546387039918e145a446390208c75af0c71fc52c31c2f84d0c70f072431c5f64e845706386009418e129a6063bd449018e4b2a7fa385e597e8e1b966fa3847593e8e1cb677a3bdd195e8e1b9267a3851691e8e40823078bdd1c2534b747218139e15ae8e2ee24ba38fe29ce8e17fe53a38fff98e8e174a43a385929f68e154a5da384d29b68e2e924da3a8d19d68e1a1255a385849968e100e45a385739e68e162e59a3844b9a68e132e49a387539c68e1aba31d6a8d1c2534c3470bff20d1c7ffcfd4754a32f51c5d7cdd4708df2751c337ced470adf2b51c351ccd470dd72351c24bcf54708ef2d51c5ddcd54728ad2551cb1b4e54717ab2951cf2c4c54737372151cfd5cf9470bcb2e51cfb5cd94717952651c2c64e947093b35e45528e17fe64a3b0519128e105e78a38ff79628e1c3e68a3868f9228e193e70a386bb9428e1aba2756b051c2ffc81476d233f91d3c8cbe4717c73791c2efcbc454f238bb89dc8e8e46572385f099c8e11127422a391c5dc4f6470ec32d91df48cd6470bf52591c5fd4e64709372991c2bdcc6471f8d2191c3574eb117d23b1119748e1c0e7822b691c5dc49a47094d3a91c3b0caa470bff3291c3a148a4717873c91c7d5cb2470baf3491c7ebc92470e6f3891c39dca2470d5d3091d0724824779c93f11d9b644c555e2384a69b88e17fe4e23b1119d88e15fe56238fe39988e156e46238bbf9e88e1bee5a2394039a88ef5124a23a9c49c88e14ba52238bce82cb2c44774232111de08cf84708b72e11c36dcd8471f972611c35747a6d742385e39508e1c4e642387839108e1aba2ad6bc11ca01cb0470dab3411c5eac90470ecb3811c2f2ca0470dbb3011c24ec80474fc33fe1d1f0cbf8717f737e1c3574a7114fc384a69df0e1d8657c3876e99f0e13ba17bca3e1c86046ead7bc38fe296f0e17fe6bc3848992f0e1a260efeb9e1c5e54a787367d3b4458f0e1cb643c384d28d652fb870bff2ee1c7ffcdb870bb526e1c3ad419bd75c38fe29570e848665c3856c9170e2fb279c385ec9670ec18669c3847a9270e3fae71c384009470e16e261c3bd619070e1e027ec384e897b0e1ba26ec3867893b0e15e276c3870b95b0e192e66c3855391b0ed70669d8bd61c3bbcd5855ac3857d8268ad587248b2561c23dce5870b712961c20fcc58778c32161c3bc4f98709c72e61c209cd98709272661cd8cce9870df92a61c2474c9870a692261d93e41bd178c387979630e1c7e68c386fc9230e1e1e70c3859f9430ec48608beb061da10c81870e3f3fa1c7f5cbe870f2f37a1c2cfc9e8708013ba1c2dc4ae87534333a1c3c048e8709d13da1c2a9cb6871f6735a1c269c96870df939a1cf9cc1ae15343841f98d0ee286434384009f50e16025d4385839b50e1c8e4d4384439d50e1bf255439f7c9950e18a6454387299e50e1e26594387499a50e1216494384199af62e2870f0f28a1c3bbcc2870d9f20a1c2004fc870e4d2f21c23dcdc870df92721cf9ccec8777d92b21d50e4cc8709712321c35c4f4870d4d2d21c3474d48709312521dd874e48774b92921c2ac44f996243b4948cdf284874edd3e21d960cb88773833621de764988759d93a21cfd9ca8874b833221d210c88877e833c21dd9b4b0870cf73a415a10e11c230daa421c3b0ce0876b832821cb75cc08721812021c28ecff07093b2fc1c3b2cdf070bcb27c1c36ecef0717ab2bc1c23eccf0717bd23c1ca01cf707083d2dc1ccf04ce796b838fb082a9a97071f610bcb5ce0ebb065383bec198e0ef3064383847082b5afb0708e1042f5760e1aba6d838feb9360e1bce7583871f9560e2e8e2dd6b2c1c7f5c8b070ed923415e60e1002598385b89a60efd064983a5019c60e1602518387789860e13e2418384139b00afd0708012f41c2dc4dd070f012741c33c4ed070af12b41c325ce005668384018905a8d0762033d41c38fcb50717473541c379c950773fd3941d0a0ca5070cf73141c29dcf9054283bf819280af90778832e41dd20cd9077f032641c5fe43fed7483b23a9520e94066483a2869120e12ee5082bc41df80cb10740833441d91d491074a033841d1434a1070bf73041da03416ed4083847b9fc0e3f8a5f0384a69bc0e1d864f0394f09dc0e1aba5703a76499c0e3f7a47039bab9ec0ecef25b0394229ac0e640a4b0384929cc0e100a530386dd98c0e17764303b8c49f40e65625d0387659b40e13964d03bd109d40e1ab65503851d9940e1cf645038fad9e40e165a590385419a40e3fba490384729c40e1b2a510396039840e1c1a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbd22f9d6e54f3e70ecb2a46567ce129a69f392da927ce17b671f38765947ce8b6661f3b6d9907ce187a7ef384369e3cabde70c8d3779c22349de756f33b79cf2548b6556f3850e99bce430246f3adb99ebced5e65af3b1b2963cad5e71fc52579c2534e5e70ec32979c2294c5e728072179c36acf9e7086b2e79c3b2cd9e7082b2679c3bece9e70afb2a79c268cc9e7083d2279da2ccf1e73e850bde563ce2ee268f38fe2923ce1d8670f3b859943ce4b6a60f39ff2903ce17b67f7384d197dcec4866f73876593dce1a1e777386d595dce15d6677384a291dce19127b73844c9f762b6e71fc535b9c2f648b654b738fe29cdce17fe53738bff98dce2efe437384bf9f5ce1a265d73bcb99b5ce9f864d73856c9d5ce2fb2557385ec995ce13ee4573b12183a3af2e717712cb9c36ecd2e71fbb24b9d39cce2e70ecb28b9c5f2cc2e70c8d20b9c36acfce7083b2f39c3224dce7280710b2539ce1b7676738fdd959ce1d9666738be5919ce1b567a73841d969ce500e0c4cb539c242c94e70b0b3939c222ca4e70f133139c3a4c84e717933e39c354cb8e70ad33639c2e4c98e70d713a39c25c4a8e708013239c2dc488e70a313c39c24c4cd51587386e59a1ce1cb6487399589ec4ae0e70b712839c2ffcc0e717ff2039c7ffcff67090b2fd9c2c2cdf670f1327d9c3a4cef670c532bd9c354ccf670ef323d9c2b4cf76708b52dd9c3344d7670ad125d9c35c4e767097129d9c3a24e57163b3863090ecedc662d9cbed9c5d6cbb6728c537225b6ce1b564db385759d6ce500e55b3844c996cee1667cb2a2d9d890c1e1d79b38fff966ce1b7e69b38baf926ce1b6a71b3acf4946ce2ee261b38761906ce972a7eb3ac4a97ace17ea6eb38bfa93ace126e76b3ae8a87e32ad6709d53ae159ace2ee246b386bd9eace16f65ab387659aace17964ab386d59cace3fb652b3862698ace149a42b3864688f92f9671fc52e59c2f64d9670c3d2659d1854916574b384a6952ce198664b3a744912ce5d5678b3931a962ce6a863d4cb459c383466e148b3975585ef2e1670deb2859c2facc1670ecb2059c272cfe670dab2f99c5decde6717db198053cce59563a72bb99c3b0cae6725b53399c2f6c8e6717db3d99c3b2cb66709cb3599c336c9667177b3999c7d6ca6674fd33199cbaac784143338fe29f4ce17fe5d338fff9b4ce18c24d33b7199d4ce2eba553386d7994ce137e453385bf9e4ce3efe59338faf9a4ce1a26493386da9c4ce3f8a5133bec1984ce3ec24133877b9f8ce2fb25e3386ae9d60adc671fc52719c7d84ec6751d32b19dc74ccc6764332319cf044f46754332d19cdd74d4674c332519da10ce4677c332919c344cc46747d32119d574cb8657c3385ff88dc2b8671fc53619c5f64e8654c338fff8c0b2e8670db518eb550ce11c20e46b219c2874886768433c19c2ffcb06723713419c7f1490671fff3819c344ca0670b9d3019c31748067095d3fe9dbf4cbfa70db518165bf4e653657d2a7e9c20f4efa70e0d0faa55f4e8fa667d39bae9ef4a8fa708e1062f5ef4ed7a65bd384708251ad7a71fff25e9cc0b4e7a721c729e9c2534c7a70b2d21e9cf044fba755d32ee9dea24dba7097526e9c2384eba70e4732e95574e11c20a2eb2e9c20048ba708e13ce9c397cb3a70b9f34e9d754c1abd49d3bae187f7ae3a708e104735474e2ee261d38fe29074e17fe7ed38fff97b4e1c2a6ed3bee193b4eeb2676d384ba95b4e11ea66d3b66991b4e1a127ad3858496b4e100e6ad3857392b4e162e72d3844b94b4e132e62d390eb90b4e1a267cd3b5a99734e2fb231d6b669c7ffc99a70b5f3a69c7f14a9a725b13269c344c89a76b533c69d9d4cb1a717d93469d7d4c91a777533869c211ca1a7082f3069c7fbc81a70e1f3fa9c327c63ad5f538bb89bd4e1e124f5384449e18aeea7093f2ba9c3cfcaaa567538bfb91d4e13ee7b5386bb96d4e1e0e5552b5a9c200496a70a1d39a9c3574a6a70cf731a9c2fdc86a70b073ea9c7fdcbaa70d6136a9c29849aa717f93aa9d891411015553847b9954e3f8a45538bec9e54ee2a6595387039a54e3eae4953849b8c75ae2a7177128a9c7f14c2a7094d20a9c3b0cfca76f932f29d560cdca70af52729c2fd4eca717f52b29c7fd4cca708c72329c21fcf4a708092d29c2424d4a709232529c39fce4a76c492929c5fe4c4a734972129c253cf8a70c052e29d014cd8a708a52629dfe4ce8a70b2d2a29de3a4c8a70a3b2229c34ecf0a70b3b2c29c3b2cd0a717cb2429c20ace0a71f6b2829c7facc0a71fcb24bc5014e61567f938bb697e4e1db260d8b7c9c5dc49f271fc53bc9c3b0caf270c8533c9c2a148f270e853dc9c361cb7270aaf35c9c29bc97271ff139c9c3824a7270d2331c9c35bc872717f93ec9cd25cbb271f8f36c9c30149b2766d93c745d64e3f8a559384a69964e1d86459385ff9e64e3ffe5993b5d19a64ee926499387529c64e1b4a519386899864e1c26419385099fa4e15fe5e938fe39ba4e112e4e93855b9da4e3f5e5693868f99a4e177e46938bbf9ea4e19be5a9386fb9aa4e13464a938bbd9ca4e11f65293876598a4e179642938fb59f24e14b65c9386e59b24e12764c93b911896f2e927094d2a49c2ffcc9271fff2249c2f9cf1275b132c49c2bfcd1271fc72449c2adce1271faf2849c347cc1270bbf2049c5dfcfe270cdf2f89c37dcde277a892789c9654ee270bcb2b89c372cce270e5b2389dc88cf62773c304a656c4eafc66b139fa692c4e100273138bb894c4e3f8a6313876190c4ef3c67d1385429744e1b0e6d138bc39344e3eae751384179544e155e651385d79144e14de791387379644e1c126913873b9244e2fb2711386ae9444e1db26113b6919044e5c8a7e138bbc9784e1c0a6e1386029384e100a761387659584e1ade66138fc79184e15967a13851d9684e1ac26a1385309284ef746721384409484e1cb6621385899084e15267c1384c99704e17966c1387899304e1d26741386c99504e2f76641385d99104e1ce6781386459604e1096) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x326d3275c34bc89d772893c75c2694b1d70ca53475c294491d725953875c2f2ca1d70b7b3075c330c81d708c33fb5d3a24bed70e0337b5c98d49ed72c9d3bb5c233caed71f7933b5c21a48ed708793db5c2d64b6d7388305395adae3f8a4b6b87269cdae1586536bb21598daec2d6436b846e9f5ae19ba5d6b856e9b5ae1b8e4d6b868b9d5ae1b5e556b850f995ae137e456b86e19e5aefc8a596bbd449a5ae64da496b92e19c5ae8b96516bb53582f7ac2d770ab20b5c7d1cfcd757ab2f35c22bcdcd7746b2735c2f9cecd71fc52b35d90acccd77e452335dea24f4d7326d2d35dca24d4d709a52535c3494e4d70ca52935c9654c4d725b52135d9accf8d70bcb2e35c2f6cd8d70ecb2635c5dece965746b8600951ae3f8a646b84a6911ae1d86786b84b2961ae1aca686b85b2921ae2ece706bbb99941aefb66606b84d2901ae500e7faba7e997eae10d66fab961093eae105677ab865e96b0aaf575bab33d5d86ac8f57089f3dd5deb8415dd5bab84009aeae16e24bab8fff9ceae14de53ab859798eae4dd643ab86fc9f6ae5e3a5dab9bf69b6ae1e6a4dab91169d6ae5fda55ab901f996ae1ae245ab844a9e6ae1d2659ab84609a6ae10a649ab87299c6ae15a251ab874483242c3576c2b20d5ddaacfd570a1d2f55cc9b4dd577a892755d3ccc13cd76ab8fe295aaee51266ab84d291aae194a7aab85ec96aae129a6aab86fc92aaeb15672ab84f394aae161e62abbd4490aae4b2a7cab9f39972aeefb26cab85e5932ae545a74abaa1c952ae16f664ab8627912ae2eda78ab9ea68330ab15737ed3455c3cd491572af3101f5c2ae2ee250ab84a6982ae1d8640ab85fa9fcae2fea5f2b8ffa9bcae158e4f2b8ff79dcae10fe572b840499cae1212472ba2659ecae17b65b2b8bed9acae10764b2b87659ccae1396532b8be598cae1e56432b866d9f4ae14765d2b85959b4ae3eb64d2b8fdd9d4ae64da552b9e4a994ae191e452bb4959e4ae165a592bab3490762d25717512495c7f74e2571f552895c2b54c2570ae506c8504ae12ea7e2b861f978ae1bce6e2b871f938ae3e8e762b84f7958ae11ee662b85f3918ae2e8e7a2bb115968aee4566a2b847a928aec85608beb915d90aca457542b06af588ae1e5e422b87779f0aee8565c2ba3709b0ae2fbe4c2b86fc916e2e85708af3765550ae11ea0d9eb215c260c8857083f3c15c7f5ceb95582b8fe29a0ae134a482b8bec9c0ae4b2a502b8bcb980ae1796402b86709ff2e1b965fcb872d9bf2ef7460ad6a7e5cdd5cef9767792be5c21f4cf971fbd23e5cae74f79724ab2de5c8bfcd7972eab25e5c2b5ce7970bd729e5c3cd4c7971fbd21e5c38f44b397dcb84a69772e1c1a6dcb841e9372e572655cabae5c38fcfd9555cba7659972ed7ea4fd2a2e5cdd5cf39767792ce5c21f4d3971fbd24e5cae74e39724ab28e5c8bfcc3972eab20e5de86410bd7ecb859f97b2e1e5e56cab765c25d4ad654ecb87069ea12ed975c331fb355b2e1dde6acab365c23848d971f613d65c2dbcb597774b04bb5ab2e1bce64caa565dea24e5977e452965ca204c59737572165c21f4f9973c952e65cae74d99724ab2665c2f74e997176d2a65d2f64a73164cb8bfc9232a899717713c65c3b0cb1970bf53465c5fd43f1948cb8bba9c32e2e8e50cbb1d99832e8b1640cb96ce9fd2e3f8a5f4ba7a59bd2e1a2625b0a7a5d1d2c4b61774bbee195d2ef512674bbdf995fca8e973f4d3da5c7f14b6970db535a5dd92c96974e4b39a5c2ba4a69717d931a5c24fc86970f3f3ea5c2f9cba97654b36a5dd52c9a9763650bcf5d52e1c2a554b86ae9d12aca97514b22a5c3574f29708af2ca5de204d297083724a5c7d1ce29709ef25325452ec6ca614b84a39052e145e7e4b876b9792e2ede6e4bbb32991d29c975f0b047b5d92e143a564b879f9992e3f8a464baac59e92e15d25a4b8bec9a92e127e4a4bbbc59c92e1c2a524bba259892e115e424b98879f12e13de5c4b8fa39b12e17ce4c4b841b92992e89717712a25c7f14c8970ec32225c2fd4f09717f52c25c2b1cd0970c172425dce64e09747652825c3014c09708052025c2f74ff170c3d2fc5c253cdf170c8f27c5c2764e891778b8fe295e2edb16678bb94491e2e158e7b8b860b96e2e3fde6b8b86ef92e2e2f3e738bbcd994e2e604a638bbe7290e2e154a7d8b9bf69762e13b22514b6c5c2cbc9b170a2f3ac5c3b646b39558b847b9962ed4e62624a2c5c3004f31717712cc5c7f14d3170bff24c5c5ffce3171fff28c5c2754c317508b20c5c7e04fd1708412f45c2844dd1709112745c3c24ed1708892b45c351ccd170ec72345c2f1cf5171fc72d45c389cd5170a092545d902ce5170d132945db22cc5170f072145c3764f9176a452e45c3274d8156c8b8fe29322e2fb2748b93fb9522eb116648b850e9122e1aba788bb1b28251ab1170ec33445d9c04911709a33845cfaf4f441508b8fff9822e16be408bb2059fc2e17ce6f0aaf85c3764d4896f0b84f793c2e106e770b96ce95c2e4b62670b8bb891c2e3f8a7b0b876196c2e1a266b0bae0592c2e17ea730b8bfa94c2e3fea630b875190c2e1b7e7d0b863f9742e12126d0ba3059342e1db2750bb8859542e191e650bb1219142e15ee790b8bec9642e1aba690bb9cc9242efdb27c0ab885c7f14a2170bd93085c30f482176c293f05c8604bc170a3b3705c3b2c9c17175b3b05c2f6cac171f553305c3a543f19460b8bcf9e82ec6ca5a0b8fe29a82e143a4a0b9c329c82e2fb2520b98589882ee732420b845e9f02e154a30aaae05c22bc98156c0bb8398989298170f3f3a05da02ca817093f3ae15902e17fe440b8bff9e02e196a580b855a835fad0171fc52405c2ffce0174b732805dffccc0172d9d2005c344c1a7d7ff396ce97fce17fe6ff3bcb993fcef51277f3adf9834faafe7587333f9c2f2c8fe717ab18ab5efcee446094cadf9c3b0cd7e759a525f9c2ba4e7e70dd929f9d7bccc7e75b7321f9de204fbe766892ef9d67ccdbe7280726f9dabccebe70dab2af9c388ccbe7) (ReplayFast.packedGroup 6 0x477b8fa29edee1dd25b7b971c821e2d6f72d9d25bdd8dec4b61737b86bd94dee4aae0b7ab1bdc7f1486f74fdb3ebdc2ba4baf717d936bdcb6ac9af717713abdc7ffcaaf7642b32bdd8aec8af76e7b3cbdd89ecb2f70be134bdc3c2492f7088938bdc301ca2f70d4730bdc371c82f70bc73f3dc389cbcf749bb06935b9ee2ee24e7b8fff9d9eec856567b8768999ee1a12467b85849e9ee100e5a7b85739a9ee1a2e4a7b858b9c9ee132e527ba4dd82e5ac4f71fff213dd90acf8f7687b2e3dd9eecd8f70847263dc359ce8f7082f2a3dc23bcc8f71fef223dc287cf0f70c9f2c3dd26ec1d3d687b84a6921ee1d86707bb215941ee1c5a607b876e901ee13ba7fbb865197eee15466fbb8fe693eee19fe77bba3ed95eee12ba3eaab3ddcfd348f7708af3dddc3cfcb7771fc535ddd90ac97777dbb39ddd96eca7770f2731ddc7f9c877755bb06cb5f6ee3f8a5dbbb2159b6ee1c0e4dbb84639d6ee124e55bb870292b2acb77642b22dddc6ecf37709372cddc3cdcd37717b724ddc2574621d71bbb215946eebd7661bb84ae906ee51027ebb873f9ea22bd771fc5375dd90ac9d775abb3b5dc39fcad7744cb335dc38148d771fdb3d5dcc95410755abb8fe29aaeec8564abb94fb9caee959652bb8702823fac5770975215dcfd34f9770c3f2e5dc5dc4d977642b265dda2ece9770f092a5dc371cc9770bc7225dc389cf1770d272c5dc23d4fa1968bb849f922ee115e70bbb215942eeae7660bb8768902ee100e7f3b868b97cee132e6f3b85cb93cee12ba773b847a90f22ae770de7339dc3b648e7717473d9dc7f14b6770ec3359dd90ac96770e3f399ddff6ca6770a9f319dc25bc86770a7f3e9dc3a7cba770dff369dc27fc9a7717b73a9dd274caa776ecb329dd90ec8a770e153c9dc3574b2774ec9349dcdd5c92772845389dc5de4a2770805309dc3014827771893f1dde884bc777a3b371dc32649c77663b3b1dc20f4ac77463b04d1598eeb172463b8fb198fc2f477094d2d1dd90acd4770d8f251dd17c4e4770c3d291dcf254c4770dbb211dc2eecf8770ecb2e1dc272cd8770a3b261dc3cece8770c7b2a1dd9a0c1659643b8726910eec856783b86af960eeaa1a683b879a920ee5e3a703b9bf6940ee143a603b9655900ee6a720894bfedc2574bfb708f537edc3cfcc8e94fdb841f9df6ecfb657db86ec823dacfb7093f35ed51f6e3f8a7bdb84d296f6ed82a2806b5edc20dc97b70f3f39edcfd34a7b7080131edc2dc487b7094d3eedd90acbbb70db536edd04ac9bb75b5b3aedc3c04abb70ed132edc37448bb70bd13cedc301cb3b70c6734edc359c93b71fe738edc385ca3b70c9730edc365c83b70aa73f6ddea24bdb77e45376dcc9b49db73c953b6dc269cadb77f5b336dc96548db70bcb3d6dc29ecb5b70b7b356dd7d6c95b708c3396dc330ca5b70e03316dd3a2485b726353e6dc2ff4b9b72c9d366dc2cb499b71fa73a6dc5db4a9b71f45326dc7de489b708693c6dc31e4b1b70873346dc31cc91b70f13386dc324ca1b717d3306dd8ae481b70d0b21ec5fd6e93121fc4afadc7f14deb7094d27adc3294eeb70a052badc92acceb73afd23adcae74f6b70dcd1e6f56d6e3f8a6b5b84a692d6e1d86735bb21594d6eb0b6635b8fd290d6e3f0e7d5b86239756e16ce6d5b85e79356e3f9e755b85f79556e103e655b858f9156e153e795b84bb9656ef512695bbf229256ef836715b99369456e19de615bbc409056e792a7e5b84d29796e194a6e5b87079396e4b2a765b85289596e1796665b85bd9196e11867a5b86619696e1c066a5ba7449296e4c6a725b851c9496e17fa625b964e9096e165a7c5b85679716e16066c5b8fa29316e3ef2745b84349516e1346645b99fa9116e7fca785b87498b4d2b0b708f7342dd28ac90b71fc5382dd486ca0b77b9b302dc211c80b70a473fcdc5d9cbf37082f37cdc7fbc9f370a1f3bcdc5dbcaf370e5d33cdc9bfc8f3763c33c405ee6e10025b9b85b89ae6e1c9a4b9b85ff9ce6ec856539bb54d98e6e17c2439b8ff09f66e10225d9b84039b66e1b0e4d9b84639d66e138e559b84139966e7df2459b87239e66efc8a599b86299a66e1ca6499b86fc9c66e1cba519b9e4a9866e1e26419b87499fa6e110e5e9b84599ba6e12164e9b84199da6e1516569b962699a6e881a469b854e9ea6e3eda5a9b853487d62d5370e4d254dc2b0ce5370bff294dc5ffcc5371fff214dd90acf937631b2e4dc7d74d93708dd264dc2b74e9370c232a4dc371cc9370d17224dc36bcf13709bf2c4dc2d34d1371f4d244dc217ce1377e45284dc37e4c1370e5d204dcf254fe370a8f2f8ddb774de370a9d278dc322cee370a8b2b8dc3c4cce370e93238dc2c4cf6370cd32d8dc22ccd6370e53258dc27cce637300d298dc930c6f29631b845790c6e187e7d1b85f39746e3e8e6d1b8fe29346e129a751b87619546ec856651bbd449146efc8a791b99369646ef102691b84d29246e194a711b92ca9446e1796611b872d9046e16f67e1b86619786e11866e1ba7449386e4c6a761b85fe9586e165a661b85819186e13467a1b8bbd9686e1d966a1b85ed9286e149a721b96a68367aa4370e15310ddf7ac84370b753b755f06e3f8a5c1bb2159b06e88364c1bbf229d06ef512541b99369906ed4d67880a20dc5dc4f037094d2c0dc3b0cd0370bf5240dc5fd4e0371ff5280dc2024c0370909200dd132cffd70bdb2ff5c5f6cdfd7083b27f5c3b2cefd709cb2bf5c5f2ccfd70f2b23f5c336cf7d70a3b2df5c2cacd7d71f5b25f5c7eece7d7326d29f5cf254c7d7692b21f5d59a416597deb85f0977ae100e6deb86c3937ae108e75eb8463957ae138e65eb8413917ae7df279ebbf22967aef51269eb8629927ae1ca671eb86fc947ae64da61eb8789907ae1d267eeb9e4a97bae12166eeb841993baed7b20886bb75c2dc4add71fc53375c2b0c8dd7642b3d75dadacb5d709053575c2c1495d70f053975c2214a5d70b873175c299c85d717cf3e75c32bcb9d70eaf3675df91499d77a893a75dd9aca9d7))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x754784ae9551e2fb26547bca39151e1db263cabca3c7f14b28f094d34a3c36ec928f0bbb38a3c3b2ca28f09cb30a3c356c828f0a3b3f23c5e6cbc8f1f5b3723c27ec9c8f0c553b23df72cac8f25073323c36148c8f0e253d23ca8acb48f256129705a91e1bb25c46a523c7f14e48f09a52923c5d24c48f37572123c2e34f88f32f119365711e3ffe6c4786fc9311e1dd2744799799511e3fa6644784199111e18667847864c9611e1926684787499211e1b2670478fc99411e1ca660478fa99011e15a27f8786b897e1e14620c90b7c3d90ac9f0f0c613bc3dc21caf0f468733c3dd21c8f0f09753dc3d0e1cb70f738735c3c2edc970f08f521c15ce1e17fe5387b70398e1e1b6a4d86a1c3d90acfb0f0d972ec3c23d4db0f08e10fb35361ed10e7587b2159561ea30e6587a1999161e120a798784c39661e1d5e698784b79261e7ece718784ae9db2aa30f1fc530c3d90ac830f1f873f43c7f3cbd0f081f3743c2a7c9d0f348b3b43c23d4ad0f095d3343c5f64c8e946878fff9ea1e3ebe5a8786739aa1e13ae4a8787179ca1e3ede6e32a943c2ffcc50f0a972143c3adcf90f0c6f2e43c3c7cd90f0aff2643d0cccc6f57487af839521e18c26487b8439121ec20e78878ff39621e146e688786579221e17de4332b843c5d74a10f09173043c2cdc810f09af3f83c307cdc655f0785ff9bc1eae0e4f07859b9dc1ec6f6177eab83c2004ce0f1fc52383c3934f60f0bff2d83d90acd60f4b7b2583c2324e60f0ac92983c3b24c60f09072183c229cfa0f0b572e83c235cda0f0a372683c32dcea0f0bb72a83dfbecca0f0db52283dea24f20f7e452c83dcdecd20f326d2483c330ce20f0ca52883c3b649f95610785ff9041eec0e7e07878b9781e196e6e078bd79381e123e4332bb03c36d4ac0f63fb3303d001c8c0f70073d03dd01cb40f62073503d701c940f09053903c319ca40f1fcf21995881e1da2420785339f01e16ce4332ae03dea24d80f7e452603dcdec880d74078fd29501e1ace64078be790cca880f642b3c03d9b2cb00f6ffb3403c365c900f096f21995c01e180e500785c39801e188e4332a003c3c9cfff717572ffdc335c86656ffb8fe293fee64da77fbbfad95fee4b2a67fb85e591fee1b967bfb872d96fee14f66bfbbdd192feebeb673fb962a94fee2fb26842b1fdd90ac87f708c93efdc241cbbf708a736fdc2d5c9bf708d73afdc2edcabf77a8932fddcdec8bf7326d3cfdd60acb3f77f5b34fdcae7493f724ab38fdcfa54a3f7220f30fdc2f2c83f70a7b2fad5fbee10025efb8fe29bbee1c9a4efb85ff9dbee2ffe56fbb21599beed6f646fb84649ebee19925afb85649abee1d924afb84e49cbee120e52fb845398bee16ae42fb846b9f3ee1a6e5cfb865b9b3ee176e4cfb86da9d3eee6f654fbbd44993eefc8a44fb99369e3eefeb658fb876c9a3ee4b2a48fba7e59c3ee179650fb8652983ee2fb240fb84619fdee9d125f7b8bcb9bdee1c064f7b931a9ddee593a577b872b99dee3ef2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x74c787269531e17fe64c78fff9131ec85678c784649631e199268c785649231e1d9270c785039431e120e60c785939031e114e7f4786ab97d1e16ae6f47846b93d1e13ae7747861b95d1e146e6747859b91d1e196e7b47850096d1e176e6b4786da92d1e11ea7347b76594d1e15ae634785eb90d1e1e6a7d47a5239751ed48e6d478bcb9351e1c0a) (ReplayFast.packedGroup 1 0x2363d90acf58f6ac72d63def0c5b396ac796ce92b1ea50e72c7b7c394b1e96f662c78fff90b1e13ae7cc7af839731e12ea6cc784009331e3f8a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (neg 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [17, 27, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [27, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 36 1 [37, 38, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 36 1 [37, 38, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 45, 53] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 37] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), (sz.lift (by decide) (m.bitC 26 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 2 (by decide))), (sz.lift (by decide) (m.bitC 39 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 39 0 2 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 51 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 51 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 62 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 19 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 55 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 21 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 37 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 55 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 42 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 55 0 59 0 (by decide)))⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩, ⟨extraU0, ⟨extraU1, extraU2⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107)) (b8 : f 8 = true) (b12 : f 12 = true) (b16 : f 16 = false) (b23 : f 23 = true) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = false) (b76 : f 76 = false) (b87 : f 87 = false) (b106 : f 106 = false) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 25, 32, 47, 65, 85, 86, 152, 174, 212, 214] := by
    by_contra hno
    have : (neg 8 ||| neg 12 ||| pos 16 ||| neg 23 ||| neg 32 ||| neg 42 ||| pos 43 ||| pos 76 ||| pos 87 ||| pos 106 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 25 ||| 2 ^ 32 ||| 2 ^ 47 ||| 2 ^ 65 ||| 2 ^ 85 ||| 2 ^ 86 ||| 2 ^ 152 ||| 2 ^ 174 ||| 2 ^ 212 ||| 2 ^ 214).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h25 : (2 ^ 25 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h32 : (2 ^ 32 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h152 : (2 ^ 152 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h174 : (2 ^ 174 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h212 : (2 ^ 212 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h25, h32, h47, h65, h85, h86, h152, h174, h212, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 25/2=12 by decide, show 25%2=1 by decide] at ek; simp [b12] at ek
  · rw [show 32/2=16 by decide, show 32%2=0 by decide] at ek; simp [b16] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 152/2=76 by decide, show 152%2=0 by decide] at ek; simp [b76] at ek
  · rw [show 174/2=87 by decide, show 174%2=0 by decide] at ek; simp [b87] at ek
  · rw [show 212/2=106 by decide, show 212%2=0 by decide] at ek; simp [b106] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b12 : CertH5.Sinz.extAssign p w 12 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (12 : Nat) = CertH5.slot 11 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b16 : CertH5.Sinz.extAssign p w 16 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (16 : Nat) = CertH5.slot 15 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (15, true, false) (by decide)).mp ⟨i, (coord (q i) 15 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b76 : CertH5.Sinz.extAssign p w 76 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (11, false, false) (by decide)).mp ⟨i, (coord (q i) 11 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b87 : CertH5.Sinz.extAssign p w 87 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (87 : Nat) = CertH5.slot 22 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (22, false, false) (by decide)).mp ⟨i, (coord (q i) 22 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b12 b16 b23 b32 b42 b43 b76 b87 b106 b107
